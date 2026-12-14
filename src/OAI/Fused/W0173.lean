-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0136
import OAI.Fused.W0157
import OAI.Fused.W0159
import OAI.Fused.W0093
import OAI.Fused.W0151
import OAI.Fused.W0067a
import OAI.Fused.W0142
import OAI.Fused.W0161
import OAI.Fused.W0139
import OAI.Fused.W0158
import OAI.Fused.W0105
import OAI.Fused.W0116

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBundleWordReadback
section
/-! # Reading all original bundle words from the installed signed output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

local notation3 (prettyPrint := false) "bankWords" => (BundleSort.headerBanks banks F b old desc gap shape valid).subst src
local notation3 (prettyPrint := false) "both" => Retained.appendWords first bankWords
local notation3 (prettyPrint := false) "input" => Retained.branch hist ord fit x word
local notation3 (prettyPrint := false) "prepared" => BundleSort.source banks.cells b
  (BundleSort.geometryHeaders F old desc (BundleSort.bankConfig banks gap valid) shape)

/-- The original-bundle payload and inverse ranks are read solely from
the actual words at the destination. Either sorted bank can be inspected
without any assumption on the execution that produced those words. -/
theorem headerBanks_of_returned_words (ram : ℕ → ℕ) (dest payload : ℕ) (start : payload=dest+o)
    (written : ∀ i, ram (dest+i.val)=emittedWords hist ord fit both x word i) :
    ∀ i : Fin (2^b+2^b), ram (payload+i.val)=value (fun t =>
      (CellPacketGeometry.geometry prepared).eval (src.eval input) (.inl (i,t))) := by
  intro i
  rw [start]
  simpa only [emittedWords,Fin.val_natAdd,Retained.appendWords_second,Frame.subst_eval,BundleSort.headerBanks,
    Frame.select_eval,Retained.branch,Nat.add_assoc] using written (Fin.natAdd o i)

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

local notation3 (prettyPrint := false) "first" => frozenPacketEmitter (reserve := reserve) S G order position σ actual count
  cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit
  sw pad dest hdr
local notation3 (prettyPrint := false) "o₁" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles)
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields bundleBits old₁
  desc gap shapes valid

omit [Fintype Edge] in
/-- At the absolute published directory of the frozen chronological emitter,
the two original-bundle arrays equal the true sorted source at every index.
The assertion only asks for wordwise readback at that emitter's destination. -/
theorem frozen_bundle_words_at {Y : Type} [Fintype Y] {active : ℕ}
    (hist : Frame (σ ⊕ Y) ((epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active≤reserve) (x : σ → Bool) (word : Fin reserve → Bool)
    (fixed : control=37) (ram : ℕ → ℕ)
    (written : ∀ i, ram (dest+i.val)=emittedWords hist ord fit
      (frozenPacketWithBundles (reserve:=reserve) S G order position σ actual count cellNumber vf cf hg short extend
        dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
        bankLayout bundleBits shapes) x word i) :
    let dirs := frozenPacketDirectories tpl₁ dest ((sh).edges+4*(R+1)*tiles) J ((R+1)*tiles) bundleBits
    let read := Retained.branch hist ord fit x word
    let source := BottomReports.BundleSort.source cells bundleBits (BottomReports.BundleSort.geometryHeaders
      signedFields old₁ desc (BottomReports.BundleSort.bankConfig banks gap valid) shapes)
    ∀ i : Fin (2^bundleBits+2^bundleBits), ram (dirs.bundlePayload+i.val) =
      value (fun z => (CellPacketGeometry.geometry source).eval ((signedSource).eval read) (.inl (i,z))) := by
  intro dirs read source
  have start : dirs.bundlePayload = dest+o₁ := by
    have h := (frozenPacketDirectories_locations tpl₁ dest ((sh).edges+4*(R+1)*tiles) J ((R+1)*tiles) bundleBits).2.2.2.1
    exact h.trans (congrArg (fun c : ℕ => dest+signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) c
      (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) fixed.symm)
  exact Retained.headerBanks_of_returned_words hist ord fit x word first signedSource banks signedFields old₁ desc gap
    shapes valid ram dest dirs.bundlePayload start written

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportCutDecoder
section
/-! # Recovering the full starting machine and prefix from the supported decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


private theorem pair_of_start_digits_return {A A' : PinStart gen n w}
    (eqn : A=A') (p : A.Prefix id) (q : A'.Prefix id)
    (digits : List.ofFn p.1=List.ofFn q.1) (ending : p.2.val=q.2.val) :
    (⟨A,p⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨A',q⟩ := by
  subst A'
  have hd := List.ofFn_injective digits
  obtain ⟨pd,pr⟩ := p
  obtain ⟨qd,qr⟩ := q
  change pd=qd at hd
  subst qd
  obtain rfl : pr=qr := Subtype.ext ending
  rfl

set_option maxHeartbeats 450000 in
/-- Even for an abstract bare decoder, its recovered exterior, pin digits
and chronological return determine the whole supported positive prefix.
This identifies every intermediate report or argument return on that prefix. -/
theorem PreparedHistoryDecoder.supported_restored_pair
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)

    (i : Fin d → Bool) (q : Hist) (v : Route q) (c : Fin ((R+1)*dim*tally) → Bool)
    (a : Report i q v) (u : Fin (R+1)) :
    let team := supportedTeam id B limit burst room next
    let found := decoder.supported limit burst room next Route Report routed
    let z := found.val.symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let hdr := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let ext := hdr.symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (B ext u).start.Prefix id := ⟨_,seen.2.2 u⟩
    (⟨(team z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id)=⟨(B ext u).start,original⟩ := by
  intro team found z seen hdr ext original
  have h := found.property i q v c a
  have e : (⟨z.1.val,z.1.property.1⟩ : {x // PositiveExterior G args pin w x})=ext := Subtype.ext h.1
  have starts := (supportedTeam_start id B limit burst room next z.1 u).trans (congrArg (fun y => (B y u).start) e)
  exact pair_of_start_digits_return gen id starts (z.2 u) original ((h.2 u).2) ((h.2 u).1)


open RoutingISA.Evaluator.SignedPrep DiagonalTallyCellReports

set_option maxHeartbeats 450000 in
/-- Use the report and argument input observed on this route directly
on the corresponding prefix of the selected supported machine. -/
theorem PreparedHistoryDecoder.supported_reportCut
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)

    (i : Fin d → Bool) (q : Hist) (v : Route q) (c : Fin ((R+1)*dim*tally) → Bool)
    (a : Report i q v) (u : Fin (R+1)) {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (cur : ReportCursor) (desc : ℕ) :
    let team := supportedTeam id B limit burst room next
    let found := decoder.supported limit burst room next Route Report routed
    let z := found.val.symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let hdr := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let ext := hdr.symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (B ext u).start.Prefix id := ⟨_,seen.2.2 u⟩
    Nonempty (ReportArgumentCut ((B ext u).start.visited original).reports rows cur desc) →
      Nonempty (ReportArgumentCut ((team z.1 u).start.visited (z.2 u)).reports rows cur desc) := by
  let observation (s : Σ M : PinStart gen n w, M.Prefix id) :=
    Nonempty (ReportArgumentCut (s.1.visited s.2).reports rows cur desc)
  exact (congrArg observation (PreparedHistoryDecoder.supported_restored_pair gen id G pub reg pin L headerWidth code args fixed hw size base fit B
    decoder limit burst room next Route Report routed i q v c a u)).mpr

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredReportCut
section
/-! # Report inputs on the registered family of physical decoder routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


/-- The fitted report scanner and sparse argument program belonging to one
team of a jointly supported physical prefix. -/
def jointReportCutAt {R n w axes boxes lanes copies symbols : ℕ} {X : Type} {gen : Fragment IO}
    {id : TableEntry axes boxes lanes copies symbols → ℕ}
    (T : X → Fin (R+1) → PositiveTeam id gen n w) (z : JointBeforeCells T) (u : Fin (R+1))
    {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) : Prop :=
  ∃ cur desc, Nonempty (ReportArgumentCut ((T z.1 u).start.visited (z.2 u)).reports rows cur desc)

variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (hdr : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports ar (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=ar.b) (s:=ar.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast ar → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit ar hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=ar.b) (s:=ar.s) (owners h)), allowed i h c (routeBroadcast ar (owners h) v).val)

set_option maxHeartbeats 300000 in
/-- The route supplied to the decoder at each pin, history and subtotal is
the joint preparation equivalence of the admitted physical frame. -/
noncomputable def admittedReportRoutes (i : I) (h : Hist) (c : Claim) :
    (Σ v : RawBroadcast ar, ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i
      ⟨code h,v,c⟩) ≃ Σ v : routes h, proposals i h v :=
  (frames i h c).preparations G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (checked i h c) (honest i h c)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit ar id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 400000 in
private theorem supportedOnRoute
    (routed : ∀ i h c, (Σ v : RawBroadcast ar,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i ⟨code h,v,c⟩) ≃
      Σ v : routes h, proposals i h v)
    (i : I) (h : Hist) (v : routes h) (c : Claim) (reports : proposals i h v) (u : Fin (R+1)) :
    pinnedReportCutAt G args pin L fixed positive size base fit ar hdr U ib hb sb digits id i (code h) c
        ((routed i h c).symm ⟨v,reports⟩) u (reports u) →
      jointReportCutAt (supportedTeam id B limit burst room next)
        ((decoder.supported limit burst room next routes proposals routed).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  rintro ⟨cur,desc,cut⟩
  exact ⟨cur,desc,PreparedHistoryDecoder.supported_reportCut gen id G pub reg pin L hdr code args fixed positive size base fit B
    decoder limit burst room next routes proposals routed i h v c reports u (reports u) cur desc cut⟩

set_option maxHeartbeats 700000 in
/-- Every unscreened report and subtotal on the registered decoder reaches
the genuine scanner and argument launcher on its supported positive team. -/
theorem PreparedHistoryDecoder.admitted_reportCut (i : I) (h : Hist) (v : routes h) (c : Claim)
    (reports : proposals i h v) (u : Fin (R+1)) :
    jointReportCutAt (supportedTeam id B limit burst room next)
      ((decoder.supported limit burst room next routes proposals registered).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  apply supportedOnRoute gen G pub reg pin L args fixed positive size base fit ar id hdr code B owners source
    decoder limit burst room next registered i h v c reports u
  dsimp only [admittedReportRoutes]
  have cut := (frames i h c).reportCut G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c)
    (checked i h c) (honest i h c) v reports u
  with_reducible exact cut

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedSourceRoster
section
/-! # The real sparse roster from the bare routed tuple on a supported team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator CompactMachine ScheduleClock BorderVNP.Cube

/-- Public operand words, fragment publication memory, and built argument
memory on exactly the two recorded sparse preparation visits. -/
noncomputable def argumentRosterCut {n w axes b h K letters : ℕ} {gen : Fragment IO}
    {id : TableEntry axes b h K letters → ℕ} (M : PinStart gen n w) (p : M.Prefix id) :
    (Arg → Word w) × Memory w × Memory w :=
  let visit := M.visited p
  let parts := (argumentVisitsEquiv M.pub (install gen n M.routines) visit.reports.val.2.1 visit.reports.val.2.2).symm
    visit.arguments
  (M.pub,parts.1.val.2.2,parts.2.1.val.2.2)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local notation3 (prettyPrint := false) "T" => supportedTeam id B limit burst room next
local notation3 (prettyPrint := false) "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local notation3 (prettyPrint := false) "bare" => routedBareTuple routed f

set_option maxHeartbeats 500000 in
/-- The funded bare input and the supported team have exactly the same
public word bank, fragment rows RAM and sparse-call input RAM. -/
theorem PreparedHistoryDecoder.supported_sparseCut :
    ((T (activePrefix).1 u).start.argumentRosterCut ((activePrefix).2 u)) =
      (B (bare).1 u).start.argumentRosterCut ((bare).2 u) := by
  obtain ⟨i,h,v,c,reports⟩ := f
  let observe (z : Σ M : PinStart gen n w, M.Prefix id) := z.1.argumentRosterCut z.2
  exact congrArg observe (PreparedHistoryDecoder.supported_restored_pair gen id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next Route Report routed i h v c reports u)

set_option maxHeartbeats 500000 in
/-- Transport the funded launcher's actual source on its post-builder RAM
with the same rows, placement, geometry and supplemental records. The
target is precisely the `production` field of the positive finish. -/
theorem PreparedHistoryDecoder.supported_producedRoster (sa : SignedTaskArena.Layout) (rows : CellControlRows.Layout)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let orig := (B (bare).1 u).start.argumentRosterCut ((bare).2 u)
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let v := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install gen n st.routines) v.reports.val.2.1 v.reports.val.2.2).symm v.arguments
    (∃ src : SparseCallInput orig.1 orig.2.2, ProducedRoster sa rows (readings orig.2.1) placed geom extra src) →
      ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
        ProducedRoster sa rows (readings parts.1.val.2.2) placed geom extra src := by
  let isProduced (s : (Arg → Word w) × Memory w × Memory w) :=
    ∃ src : SparseCallInput s.1 s.2.2, ProducedRoster sa rows (readings s.2.1) placed geom extra src
  exact (congrArg isProduced (PreparedHistoryDecoder.supported_sparseCut gen id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u)).mpr

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedFundedRoster
section
/-! # The funded native roster on a restored supported prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local notation3 (prettyPrint := false) "T" => supportedTeam id B limit burst room next
local notation3 (prettyPrint := false) "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local notation3 (prettyPrint := false) "bare" => routedBareTuple routed f

open RoutingISA.FragmentRows CellSparse CellSparse.Packet CellPacket.Supplement SignedTaskArena

local notation3 (prettyPrint := false) "starts" => fun j => (B (bare).1 j).start
local notation3 (prettyPrint := false) "nativeCut" => (B (bare).1 u).start.argumentRosterCut ((bare).2 u)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The original funded fragment and its chosen patch also issue the call
on the supported inverse of this very source, report tape and subtotal. -/
theorem PreparedHistoryDecoder.supported_fundedRoster
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team frame offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
      ProducedRoster sa (sa.controlRows team frame offsets ctl live ports) (readings parts.1.val.2.2)
        patch.placed patch.geometry patch.extra src := by
  apply PreparedHistoryDecoder.supported_producedRoster SparseExterior.driver id G pub reg pin L headerWidth code args
    fixed hw size base fit B decoder limit burst room next routed f u sa (sa.controlRows team frame offsets ctl live ports)
    patch.placed patch.geometry patch.extra
  exact ⟨launch.native.source,launch.rosterOnVisits id starts ((bare).2 u) e patch row atMemory⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The same physical patch supplies the positive team's control rows,
including its own frame read from public operand zero on that prefix. -/
theorem PreparedHistoryDecoder.supported_fundedPatch
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ (Orig : Type) (placed : ℕ → CellPacket.Placed Orig) (geometry : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
      (src : SparseCallInput st.pub parts.2.1.val.2.2),
      ProducedRoster sa (sa.controlRows team (st.pub 0).val offsets ctl live ports) (readings parts.1.val.2.2)
        placed geometry extras src := by
  intro st pr vis parts
  have same := PreparedHistoryDecoder.supported_sparseCut SparseExterior.driver id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next routed f u
  have frame : (st.pub 0).val=((nativeCut).1 0).val := congrArg (fun a => (a.1 0).val) same
  obtain ⟨src,issued⟩ := PreparedHistoryDecoder.supported_fundedRoster id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u e patch row launch atMemory
  refine ⟨Site,patch.placed,patch.geometry,patch.extra,src,?_⟩
  exact (congrArg (fun base => ProducedRoster sa (sa.controlRows team base offsets ctl live ports)
    (readings parts.1.val.2.2) patch.placed patch.geometry patch.extra src) frame).mpr issued

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "transfer" =>
  @PreparedHistoryDecoder.supported_fundedPatch R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols
    Edge Hist id G pub reg pin L headerWidth code args fixed hw size base fit B decoder limit burst room next Route Report routed

/-- The decoded program fixes its own public and private operands when
applying the funded patch observation to the original proposal. -/
theorem PreparedHistoryDecoder.fundedRouteObserver : type_of% (transfer) := transfer

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedPostInputs
section
/-! # Simultaneous owned header, reader and source lookup on the selected public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local notation3 (prettyPrint := false) "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local notation3 (prettyPrint := false) "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local notation3 (prettyPrint := false) "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000


variable {exteriorHeader : List Bool}
    {publicAt : HeaderExterior L exteriorHeader → Fin (R+1) → Arg → Word w}
    {macAt : HeaderExterior L exteriorHeader → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior L exteriorHeader → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L exteriorHeader → Fin (R+1) → Memory w}
    (F : PreparationFrame G L sa.cube decl exteriorHeader pin publicAt macAt regsAt memAt)


open Crossing BorderVNP.Packing BorderVNP.Packing.RoutingOutputs RoutingISA.LocalRow

local notation3 (prettyPrint := false) "machine" => install SparseExterior.driver n (B u).start.routines

/-- All protected post operands use one selected preparation frame, its own
replayed origin and the identical emitted writer. The lookup is valid for
every subsequent gadget count on the actual local team. -/
theorem PreparationFrame.ReturnedOwnershipAt.postInputs
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (origin : HeaderExterior L exteriorHeader)
    (owned : F.ReturnedOwnershipAt sa origin ext template rows v history)
    (A : StartupArena) {res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (dest entries indices : ℕ)
    (read : BootedPinStart.PublishedSourceReadback sa B active u A p dest entries indices)
    (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (gap : ℕ)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin F.dataDir.entries → N.Site)
    (live : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin sa F.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (written : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) W)
    (source : F.source origin u=readings W.sharedInput)
    (base : Fin 81 → Word w) (area cables cells raw team subtotal fresh slots gates outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension sa base F.dataDir area cables cells raw team subtotal
      fresh slots gates outputs width off ell)
    (room : sa.after.packed≤2^w) (head : (pub u 0).val+112 ≤ sa.cube.header.header) :
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2) ∧
      ∀ count, LookupPointers (sa.lookupFrame count) sa.after.ids (pub u 0).val (F.source origin u) := by
  obtain ⟨before,publishedBoot⟩ := read F origin owned index₀ slot reference copy advice fields header sameLayout
    resident gap N cell edgeID portID original live preRegs usedPin profCost sources epoch published W written source
  rw [literal] at publishedBoot
  refine ⟨before,fun count => ?_⟩
  rw [source]
  exact written.signed_lookup sa W base area cables cells raw team subtotal fresh slots gates outputs width off ell count
    publishedBoot room head

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedDispatch
section
/-! # Native issuance through the positive scheduler's actual dispatch table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))

local notation3 (prettyPrint := false) "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)


open RoutingISA.CompactMachine VPVNP.BurstRAM
variable (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received))
local notation3 (prettyPrint := false) "access" => prep.symm f
local notation3 (prettyPrint := false) "net" => N f.2.1
local notation3 (prettyPrint := false) "core" => B f.2.1
local notation3 (prettyPrint := false) "rr" => received f.1 f.2.1 f.2.2.1
local notation3 (prettyPrint := false) "native" => order(f.1,f.2.1,f.2.2.1,(fun _ _ => false)) f.2.2.2.2
local notation3 (prettyPrint := false) "actualCall" =>
  (rr).sourceCall net (core).cell (core).siteID (core).edgeID (core).portID (core).programs (core).owners (core).slot
    (pin f.1) (reported f.2.1) (bundles f.2.1) f.2.2.1.val (fun _ _ => false) native
/-- The real sparse cell read on the chosen issuing team identifies the native
zero-bank call at its compact ordinal. The dispatcher checks the reached owner
before consulting the source's logical field. -/
noncomputable def issuedFromDispatch
    (who : Fin (core).cells → Fin (R+1))
    (owned : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (published : Fin (R+1) → ℕ → CellInput) (base : Fin (R+1) → ℕ)
    (table : ∀ u,OwnerTable (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
      ⟨u.val,base u,(core).cells⟩ (PositiveTeam.ownerWord who))
    (read : ∀ u, let p := (access).2 u
      let T := S (access).1 u
      let row := Frame.ofMemory T.pub (T.postMemory p)
      ∀ c<row.count,readings (T.postMemory p) (row.address c)=row.team → (T.generated p).cell c=published u c)
    (seen : ∀ u (i : Fin ((rr).cells u).length), published u ((rr).order ⟨u,i⟩).val=actualCall u i) :
    Issued B pin reported bundles shape received S prep f := by
  apply ReceivedRows.NativeCallInputs.ofSourceCall
  intro u i
  let c := (rr).order ⟨u,i⟩
  let row := Frame.ofMemory (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
  have frame : row=⟨u.val,base u,(core).cells⟩ := (table u).frame
  have size : c.val<row.count := by rw [frame]; exact c.isLt
  have tag := (table u).atRow c.val c.isLt
  have whoAt : who c=u := owned u i
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt,whoAt] at tag
  have owner : readings ((S (access).1 u).postMemory ((access).2 u)) (row.address c.val)=row.team := by
    rw [frame]
    exact tag
  exact (read u c.val size owner).trans (seen u i)

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedIssuedSource
section
/-! # Issued all-zero private banks on the supported native continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2)≤burst)
    (source : NativeSources id B)


open Crossing Packing.Inherited Packing.BottomReports Packing.CellAddresses
open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports

variable (selected : NativeCalls id B limit burst cap source)
    {D axisCount : ℕ} {P Hist Raw : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) dim axisCount (blocks h) box lanes selectors R)
    (portSource : Raw → Ports bits) (siteOwner : ∀ h,Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : Raw → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (received : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
local notation3 (prettyPrint := false) "teams" => supportedTeam id B limit burst cap selected.next
local notation3 (prettyPrint := false) "choices" => CoreDirectory.Proposals core charts received
variable {axes digits : ℕ}
    (prepare : JointBeforeCells (supportedTeam id B limit burst cap selected.next) ≃ PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
    (out : PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
local notation3 (prettyPrint := false) "start" => prepare.symm out
local notation3 (prettyPrint := false) "i₀" => out.1
local notation3 (prettyPrint := false) "h₀" => out.2.1
local notation3 (prettyPrint := false) "route₀" => out.2.2.1
local notation3 (prettyPrint := false) "path" => out.2.2.1.val
local notation3 (prettyPrint := false) "rr" => received i₀ h₀ route₀
local notation3 (prettyPrint := false) "execCore" => core h₀
local notation3 (prettyPrint := false) "reports" =>
  (rr).physicalReportEquiv (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) (rr).cells (fun _ => rfl) out.2.2.2.2
local notation3 (prettyPrint := false) "actualCall" =>
  (rr).sourceCall (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) reports

/-- On the supported continuation chosen for each boot, read the true three-word
owner table, the published sparse source and its preserved per-cell input before
guessing any private wire. This assembles the native all-false issuer required
by the core decoder on the inverse of the same prepared source tuple. -/
noncomputable def NativeCalls.issuedOnPrefix
    (who : Fin (execCore).cells → Fin (R+1)) (base : Fin (R+1) → ℕ)
    (owner : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (table : ∀ u, OwnerTable ((teams (start).1 u).pub) ((teams (start).1 u).postMemory ((start).2 u))
      ⟨u.val,base u,(execCore).cells⟩ (PositiveTeam.ownerWord who))
    (readback : ∀ u (i : Fin ((rr).cells u).length),
      (source (start).1 (start).2 u).logicalAt ((rr).order ⟨u,i⟩).val=actualCall u i) :
    CoreDirectory.Issued core portSource siteOwner bottom charts received teams prepare out := by
  exact CoreDirectory.issuedFromDispatch core portSource siteOwner bottom charts received teams prepare out who owner
    (fun u => (source (start).1 (start).2 u).logicalAt) base table (selected.reads (start).1 (start).2) readback

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBeforeIssuedCalls
section
/-! # The physical owner and cell facts kept with a pre-continuation sparse source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)


open RoutingISA.CompactMachine VPVNP.BurstRAM
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
variable {dims digits : ℕ}
    (preparation : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
local notation3 (prettyPrint := false) "input" => preparation.1
local notation3 (prettyPrint := false) "h₀" => preparation.2.1
local notation3 (prettyPrint := false) "v₀" => preparation.2.2.1
local notation3 (prettyPrint := false) "rc" => received input h₀ v₀
local notation3 (prettyPrint := false) "K₀" => B h₀
local notation3 (prettyPrint := false) "physical" => order(input,h₀,v₀,(fun _ _ => false)) preparation.2.2.2.2

/-- Local observations before selecting the private continuation. Both the owner
column and the logical cell refer to the same original routed RAM and report. -/
structure IssuedReceipt (u : Fin (R+1)) {w : ℕ} (pub : Arg → Word w) (mem : Memory w)
    (address : ℕ) (who : Fin (K₀).cells → Fin (R+1)) (logical : ℕ → CellInput) where
  ownerTable : OwnerTable pub mem ⟨u.val,address,(K₀).cells⟩ (PositiveTeam.ownerWord who)
  source : ∀ i : Fin ((rc).cells u).length, logical ((rc).order ⟨u,i⟩).val =
    (rc).sourceCall (N h₀) (K₀).cell (K₀).siteID (K₀).edgeID (K₀).portID (K₀).programs (K₀).owners (K₀).slot
      (pin input) (reported h₀) (bundles h₀) (v₀).val (fun _ _ => false) physical u i

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAcquiredIssuedCalls
section
/-! # All source-indexed receipts issue the supported positive private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)

local notation3 (prettyPrint := false) "Router" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "Report" => CoreDirectory.Proposals core charts rc
local notation3 (prettyPrint := false) "Bare" => ((x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Parsed" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  Router Report
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)
local notation3 (prettyPrint := false) "Has(" f "," z "," ns ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core portSource ownedSite bottom charts rc f u (pub u)
    ((Sigma.snd z u).2.val.2.2) taskBase (who (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f))))
      ((ns u).logicalAt))

set_option maxHeartbeats 850000 in
/-- Read the original supported tuple once, before choosing a continuation.
Its retained owner words and source cells issue the true all-zero private bank
on every inverse prepared candidate. Both arrays are carried by the same
original sparse source for each native processor. -/
noncomputable def PreparedHistoryDecoder.acquiredIssued
    (saved : Parsed → (z : Bare) → Inputs(z) → Type*)
    (acquire : ∀ f : Parsed, Σ native : Inputs(front(f)), Has(f,front(f),native) × saved f (front(f)) native)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst) :
    let record := fun (g : Parsed) (z : Bare) (ss : Inputs(z)) => Has(g,z,ss) × saved g z ss
    let deployed := decoder.issuedNativeFamily routed record acquire
    ∀ (calls : NativeCalls id B limit burst privateSize deployed) (f : Parsed),
      let prep := (decoder.supported limit burst privateSize calls.next Router Report routed).val
      let actual := prep.symm f
      let z : Bare := ⟨⟨actual.1.val,actual.1.property.1⟩,actual.2⟩
      CoreDirectory.Issued core portSource ownedSite bottom charts rc (supportedTeam id B limit burst privateSize calls.next)
        prep f × Has(f,z,(deployed actual.1 actual.2)) × saved f z (deployed actual.1 actual.2) := by
  intro record deployed calls f prep actual z
  have facts := decoder.issuedFamilyFacts routed limit burst privateSize calls.next record acquire f
  refine ⟨?_,facts⟩
  exact NativeCalls.issuedOnPrefix id B limit burst privateSize deployed calls core portSource ownedSite bottom charts rc prep f
    (who f.2.1 f.2.2.1) (fun _ => taskBase) (owner f.1 f.2.1 f.2.2.1)
    (fun u => (facts.1.down u).ownerTable) (fun u => (facts.1.down u).source)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedOnDecoder
section
/-! # Apply the issued-source theorem on the decoder's own startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- On the physical decoder the input layout, initial registers, word fit and
boot provenance are determined by that decoder. Only the selected core and
frozen source family remain to be provided at deployment. -/
noncomputable abbrev PreparedHistoryDecoder.issuedAtCore :=
  PreparedHistoryDecoder.acquiredIssued id G pub reg pin L headerWidth code args fixed hw size base fit B
    core portSource ownedSite bottom charts rc who owner taskBase routed decoder

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
