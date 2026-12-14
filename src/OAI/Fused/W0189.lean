-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0173
import OAI.Fused.W0116
import OAI.Fused.W0156
import OAI.Fused.W0166
import OAI.Fused.B0022
import OAI.Fused.W0174
import OAI.Fused.W0178
import OAI.Fused.W0175
import OAI.Fused.W0172
import OAI.Fused.W0167
import OAI.Fused.W0155
import OAI.Fused.W0147
import OAI.Fused.W0090

-- SOURCE OAI.Computability.BorderVNP.DiagonalSuppliedOriginalDirectories
section
/-! # Keeping the physical launch in the acquired source family -/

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

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)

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

local notation3 (prettyPrint := false) "Router" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "Report" => CoreDirectory.Proposals core charts rc
local notation3 (prettyPrint := false) "Bare" => ((x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Parsed" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  Router Report
variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
/-- Enumerate the *supplied* native launch of every original team. Its
receipt and placement are dependent fields of that very launch. -/
noncomputable def PreparedHistoryDecoder.suppliedOriginalDirectories
    {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v) :=
  let front := fun f : Parsed => routedBareTuple routed f
  let localSource := fun (z : Bare) (u : Fin (R+1)) =>
    PinStart.SparseSource id (fun t => (B z.1 t).start) (z.2 u)
  let nativeAt := fun z : Bare => (u : Fin (R+1)) → localSource z u
  let reads := fun (f : Parsed) (z : Bare) (u : Fin (R+1)) (ns : localSource z u) =>
    CoreDirectory.IssuedReceipt core portSource ownedSite bottom charts rc f u (pub u) ((z.2 u).2.val.2.2)
      taskBase (who f.2.1 f.2.2.1) ns.logicalAt
  let held := fun (f : Parsed) (z : Bare) (u : Fin (R+1)) (ns : localSource z u) =>
    SavedSparsePlacement (directory f.2.1) ns.logicalAt
  let record := fun (f : Parsed) (z : Bare) (native : nativeAt z) =>
    PLift (∀ u, reads f z u (native u)) × (∀ u, held f z u (native u))
  fun (packets : ∀ (f : Parsed) (u : Fin (R+1)), Σ ns : localSource (front f) u,
      PLift (reads f (front f) u ns) × held f (front f) u ns) =>
    let acquired (f : Parsed) : (native : nativeAt (front f)) × record f (front f) native :=
      ⟨(fun u => (packets f u).1), ⟨fun u => (packets f u).2.1.down⟩, fun u => (packets f u).2.2⟩
    (acquired,decoder.issuedNativeFamily routed record acquired)

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

/-- The type of the map taking a routed branch and its already issued
per-team packets to the joint native source. -/
noncomputable def PreparedHistoryDecoder.OriginalPacketMap : Type _ :=
  type_of% (decoder.suppliedOriginalDirectories core portSource ownedSite bottom charts rc who taskBase directory)

/-- Keep the type of the original packet map named when installing it on
the much larger concrete calendar. -/
noncomputable def PreparedHistoryDecoder.originalPacketMap :
    PreparedHistoryDecoder.OriginalPacketMap (id:=id) (G:=G) (pub:=pub) (reg:=reg) (pin:=pin)
      (L:=L) (headerWidth:=headerWidth) (code:=code) (args:=args) (fixed:=fixed) (hw:=hw)
      (size:=size) (base:=base) (fit:=fit) (B:=B) core portSource ownedSite bottom charts rc who taskBase directory :=
  decoder.suppliedOriginalDirectories core portSource ownedSite bottom charts rc who taskBase directory

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalStoredSiteIndices
section
/-! # Indices of the physical receipt at an original calendar site

The input to the sparse packet issuer fixes its owner table, logical row
order, and source calls. The placement equivalence fixes the directory in
the original geometry. These choices precede the receipt of the native
source and are recovered from the types of those two operations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta RoutingISA.Evaluator CellPacketGeometry
open BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory

/-- Coordinates of the original owner and read evidence together with the
original saved-placement directory at the same field and team. -/
structure OriginalStoredSiteIndices where
  /-- The owner function whose values the native program reads from its owner bank. -/
  owner : Expr
  /-- The type of a received cell row at the selected field and team. -/
  indexType : Expr
  /-- The native logical index associated to each original row. -/
  index : Expr
  /-- The source call expected at each such row. -/
  want : Expr
  /-- Number of tag keys of the original site directory. -/
  tags : Expr
  /-- The original directory bounds its rows by this parameter plus one. -/
  rows : Expr
  /-- The original geometry directory, before moving the saved placement to the emitted directory. -/
  directory : Expr

/-- The literal dependent pair expected by the supplied packet assembler at
the original field and team. Its first projection is the native source. -/
def originalStoredPacketType (issuer f u : Expr) : MetaM Expr := do
  let .forallE _ packets _ _ ← whnf (← inferType issuer) | throwError "missing original packet map"
  let .forallE _ _ column _ ← whnf packets | throwError "missing original packet field"
  let .forallE _ _ site _ ← whnf (column.instantiate1 f) | throwError "missing original packet team"
  let some sigma ← whnfUntil (site.instantiate1 u) ``Sigma | throwError "expected an original native packet"
  return sigma

private def originalDirectoryIndices (placement : Expr) : MetaM (Expr × Expr × Expr) := do
  forallBoundedTelescope (← inferType placement) (some 1) fun logical conclusion => do
    let some movement ← whnfUntil conclusion ``Iff | throwError "missing original placement equivalence"
    let some available ← whnfUntil movement.getAppArgs[0]! ``Nonempty | throwError "missing original placement"
    let some saved ← whnfUntil available.getAppArgs[0]! ``SavedSparsePlacement |
      throwError "missing original saved sparse directory"
    let #[key,_,rows,directory,_] := saved.getAppArgs | throwError "unexpected saved placement arguments"
    let some keys ← whnfUntil key ``Fin | throwError "expected finite original tags"
    let tags := keys.getAppArgs[0]!
    let free := #[tags,rows,directory].foldl collectFVars {}
    if free.fvarSet.contains logical[0]!.fvarId! then throwError "directory depends on a temporary source"
    return (tags,rows,directory)

/-- Read the seven source coordinates from the issuer at `f` and `u` and the
placement equivalence at that original history. The resulting expressions
contain none of the temporary source, receipt or row variables. -/
def originalStoredSiteIndices (issuer f u placement : Expr) : MetaM OriginalStoredSiteIndices := do
  let (tags,rows,directory) ← originalDirectoryIndices placement
  let site ← originalStoredPacketType issuer f u
  withLocalDeclD `native site.getAppArgs[0]! fun native => do
    let some pair ← whnfUntil (mkApp site.getAppArgs[1]! native) ``Prod |
      throwError "expected the original issued receipt and placement"
    let some lift ← whnfUntil pair.getAppArgs[0]! ``PLift | throwError "missing original receipt"
    let some receipt ← whnfUntil lift.getAppArgs[0]! ``IssuedReceipt | throwError "missing original row evidence"
    let constructor := mkAppN (mkConst ``IssuedReceipt.mk receipt.getAppFn.constLevels!) receipt.getAppArgs
    forallBoundedTelescope (← inferType constructor) (some 2) fun observations _ => do
      let some table ← whnfUntil (← inferType observations[0]!) ``RoutingISA.CellDispatch.OwnerTable |
        throwError "missing the original owner table"
      let owner := table.getAppArgs.back!
      forallBoundedTelescope (← inferType observations[1]!) (some 1) fun row equality => do
        let some read ← whnfUntil equality ``Eq | throwError "missing the logical read at the original row"
        let lhs := read.getAppArgs[1]!
        unless lhs.isApp do throwError "missing the native logical index"
        let indexType ← inferType row[0]!
        let index ← mkLambdaFVars row lhs.appArg!
        let want ← mkLambdaFVars row read.getAppArgs[2]!
        -- The original calendar has shared expressions. Traverse each one only once.
        let free := #[owner,indexType,index,want].foldl collectFVars {}
        for temporary in (observations.push native) ++ row do
          if free.fvarSet.contains temporary.fvarId! then throwError "source read depends on a temporary witness"
        return ⟨owner,indexType,index,want,tags,rows,directory⟩

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalStoredPacketValue
section
/-! # The sparse call packet carried by a stored original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta RoutingISA.FragmentRows
open BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory

/-- Construct the packet at its original field and team. The native launch, owner table,
source reads and saved placement all come from the same certified report. -/
def originalStoredPacketValue (issuer placementAtHistory f u storedAt : Expr) : MetaM Expr := do
  let certified ← storedReportAtOriginalSite storedAt
  let report := mkProj ``Subtype 0 certified
  let some launchField := (getStructureFields (← getEnv) ``EmittedReport).findIdx? (· == `launch) |
    throwError "missing the sparse launch on the original report"
  let launch := mkProj ``EmittedReport launchField report
  let native := mkProj ``SparseEmission.NativeInputAt 0 launch

  -- In FundedFacts, the ten equalities through the native identity precede
  -- the owner-table observation, the ordered logical reads and the saved placement.
  let mut physical := mkProj ``Subtype 1 certified
  for _ in [:10] do physical := mkProj ``And 1 physical
  let owner := mkProj ``And 0 physical
  let tail := mkProj ``And 1 physical
  let reads := mkProj ``And 0 tail
  let saved := mkProj ``And 1 tail

  let site ← originalStoredPacketType issuer f u
  let some pair ← whnfUntil (mkApp site.getAppArgs[1]! native) ``Prod |
    throwError "expected a receipt and placement for this sparse source"
  let some lifted ← whnfUntil pair.getAppArgs[0]! ``PLift | throwError "missing the original receipt"
  let some receipt ← whnfUntil lifted.getAppArgs[0]! ``IssuedReceipt |
    throwError "expected the owner and ordered logical reads of the issued call"
  let observed := mkAppN (mkConst ``IssuedReceipt.mk receipt.getAppFn.constLevels!)
    (receipt.getAppArgs ++ #[owner, reads])
  let evidence := mkAppN (mkConst ``PLift.up lifted.getAppFn.constLevels!) (lifted.getAppArgs.push observed)

  let transport := mkApp placementAtHistory receipt.getAppArgs.back!
  let some movement ← whnfUntil (← inferType transport) ``Iff |
    throwError "expected the original-to-emitted placement equivalence"
  let moved := mkAppN (mkConst ``Iff.mp) (movement.getAppArgs ++ #[transport, saved])
  let some available ← whnfUntil movement.getAppArgs[1]! ``Nonempty |
    throwError "missing the saved placement in the emitted directory"
  let placed := mkApp2 (mkConst ``Classical.choice available.getAppFn.constLevels!) pair.getAppArgs[1]! moved
  let details := mkAppN (mkConst ``Prod.mk pair.getAppFn.constLevels!) (pair.getAppArgs ++ #[evidence, placed])
  return mkAppN (mkConst ``Sigma.mk site.getAppFn.constLevels!) (site.getAppArgs ++ #[native, details])

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReplayOriginalDelivery
section
/-! # Original bundle delivery throughout a returned replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

local notation3 (prettyPrint := false) "verified" step =>
  F.ReportTest (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template count
    origin state siteID edgeID portID geom input original live host hdr body factors slot step

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2200000 in
/-- Transport every assigned original through the actual report execution
selected by the replay. The public directory, capacity and opening all
come from this frame at the current exterior and matching assignment. -/
theorem PreparationFrame.bundleDeliveryOnReplay
    (publication : verified .publication) (capacity : verified .capacity) (opening : verified .opening)
    (address : host=cell ∘ original)
    (receivers : F.cellOwner=fun n => if h : n<t.cube.cells then
      declaredTeam t.cube decl label recv size R (label ⟨n,h⟩ (decl).1) else 0)
    (caps : ∀ x u, Packing.RoutingOutputs.Header (pub x u 0).val (origin u) t.cube.cables
      t.cube.cells d.entries (readings (site x u).geometry))
    (issued : ∀ (operands : SharedWords t.cube decl), let z := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w), ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement
        F.cellOwner F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) →
      ∀ u : Fin (R+1), OriginalReportDelivery t d N cell original F.cellOwner (fun j => (H j).history.val.2.2)
        (report((pub z.1 u 0).val,u)) frozen) :
    verified .delivery := by
  intro operands z H delivery table records writer states substitution writes matched result handoff observed
  obtain ⟨published⟩ := publication z.1
  obtain ⟨bound⟩ := capacity z.1 matched.val
  have entered := opening operands H delivery table records writer states substitution writes matched result handoff observed
  refine candidateBundleDelivery_of_returned_originals (counts:=fun _ _ _ _ => false) (result:=result) (q:=matched.val) (writer:=writer)
    (symbols:=F.frame z.1) (handoff:=handoff) (observed:=observed) (actual:=published) (capacity:=bound)
    (opened:=entered) (address:=address) (ownerAt:=?_) (declared:=caps z.1) (issued:=issued operands H delivery)
  intro c
  exact (routedOwnerWord_declaredCell _ _ _ _ _ _ matched.property.1 c).trans
    (congrArg Fin.val (congrFun receivers c.val)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedCandidatePrefixRun
section
/-! # A complete signed finish from the actual recovered candidate family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeLedger Physical.NativeAssignments

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
set_option autoImplicit false

variable {n : ℕ} (S : PositiveTeam t.id SparseExterior.driver n w) (pr : S.Prefix)
local notation3 (prettyPrint := false) "V" => prefixVisits S pr
local notation3 (prettyPrint := false) "sz" => (S.pub 0).val
local notation3 (prettyPrint := false) "chart(" u ")" => reportLayout t.before t.after sz (ctl(u)) t.p.parameters
  t.p.siteWidth t.p.bodyCap t.cube.stop

/-- Use the particular roster and opening stored by the recovered public
candidate to continue its private report and full typed sparse-call return.
The low sizes here come from the same native joint history, including branches
whose coefficient later vanishes. -/
theorem ReturnedCandidateReports.finishOnPrefix {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) (u : Fin (R+1))
    (nu : Fin t.cube.teams) (numberEq : nu.val=u.val)
    (publishedFrame : (ep u 0).val=sz) (owned : out u=(V).owned.val.2.2)
    (cap : d.candidates ≤ t.cube.maxRows)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (assignment : Fin t.cube.header.d → Fin t.cube.teams)
    (path : Path N cell t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.K t.cube.s)
    (r : ReceivedRows (fun _ : Fin t.cube.teams => chart(u)) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    {res axes groups capacity width : ℕ} (A : StartupArena)
    (claim : PositiveFields res axes groups capacity t.cube.teams t.dim width)
    (frame : sz=A.frame)
    (copied : HeaderSeed t claim S.pub (rawAddress A res axes groups capacity) nu.val (V).owned.val.2.2)
    (prepared : CubePacket.WordPrepared (gadgetLookup t S.pub (Fin.val ∘ assignment) nu.val D
      (pathBanks path t.cube.header.packetBase t.cube.singleBank)) t.id S.pub (V).owned.val.2.2)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter sz (ctl(u)) axis)
      (chart(u)) (r.cells nu) t.after.reportCursor)
    (marks : ∀ c ∈ r.cells nu, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ) (addresses : t.FinishAddresses A (ctl(u)) res axes groups capacity width w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (V).reports (proposed nu) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv S.pub (install SparseExterior.driver n S.routines)
      (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
      ∃ input : ScheduleClock.SparseCallInput S.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows nu.val sz (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (ids : ∀ e,t.id e=(gid e).val) :
    Nonempty (PrefixFinishRun t S pr (ctl(u)) t.p.siteWidth t.p.bodyCap gid assignment path r nu
      (fun k => (reportAssignmentEquiv (r.cells k)).symm (proposed k)) A claim) := by
  let opening := actual.opened.2 u
  have memory := actual.ownedFrameCounts N t cell recv size raw site origin state siteID edgeID portID F original live
    host hdr body factors bank slot counts u cap
  rw [owned] at memory
  have onPrefix : FrozenControlEntry t
      (t.openInputs nu.val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries b host hdr)
      (base(u)) sz (ctl(u)) (tables(u)).ends w (fun c => suppliedSize N cell c)
      (readings (site u).receipt.history.dataInput) (readings (V).owned.val.2.2) := by
    rw [numberEq,←owned,←publishedFrame]
    exact opening
  exact ⟨PrefixFinishRun.ofCandidateOpen t S pr (ctl(u)) t.p.siteWidth t.p.bodyCap gid assignment path r nu A claim
    proposed observed (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries b host hdr
    axis allocation frame copied prepared onPrefix (actual.space u).controlEnd rfl marks query guesses gates addresses
    memory patch locations extras roster ids⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOriginalPrefixRun
section
/-! # The original selected finite report source at its literal returned prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeLedger Physical.NativeAssignments

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
set_option autoImplicit false

variable {n : ℕ} (S : PositiveTeam t.id SparseExterior.driver n w) (pr : S.Prefix)
local notation3 (prettyPrint := false) "V" => prefixVisits S pr
local notation3 (prettyPrint := false) "sz" => (S.pub 0).val
local notation3 (prettyPrint := false) "chart(" u ")" => reportLayout t.before t.after sz (ctl(u)) t.p.parameters
  t.p.siteWidth t.p.bodyCap t.cube.stop

local notation3 (prettyPrint := false) "changeAt(" u "," h ")" =>
  congrArg (fun f => reportLayout t.before t.after f (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) h

/-- The exact input of the original prepared execution, using its fixed
common receiving frame and its physical source tape for the same proposed
subtotal. This is evaluated on the chosen return before reindexing its private
rows to the final candidate. -/
theorem ReturnedCandidateReports.originalPrefixRun {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) (u : Fin (R+1))
    (nu : Fin t.cube.teams) (numberEq : nu.val=u.val)
    (publishedFrame : (ep u 0).val=sz) (owned : out u=(V).owned.val.2.2)
    (cap : d.candidates ≤ t.cube.maxRows)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (assignment : Fin t.cube.header.d → Fin t.cube.teams)
    (path : Path N cell t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.K t.cube.s)
    (fbase : ℕ) (fEq : fbase=sz)
    (r : ReceivedRows (fun _ : Fin t.cube.teams =>
      reportLayout t.before t.after fbase (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    {res groups capacity width : ℕ} (startup : Fin t.cube.teams → StartupArena)
    (header : PositiveFields res t.cube.n groups capacity t.cube.teams t.dim width)
    (cc : Fin (t.cube.teams*t.dim*width) → Bool)
    (frame : sz=(startup nu).frame)
    (copied : HeaderSeed t (header.withSubtotals cc) S.pub (rawAddress (startup nu) res t.cube.n groups capacity) nu.val (V).owned.val.2.2)
    (prepared : CubePacket.WordPrepared (gadgetLookup t S.pub (Fin.val ∘ assignment) nu.val D
      (pathBanks path t.cube.header.packetBase t.cube.singleBank)) t.id S.pub (V).owned.val.2.2)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter sz (ctl(u)) axis)
      (chart(u)) ((r.atLayout (changeAt(u,fEq))).cells nu) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (changeAt(u,fEq))).cells nu, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ) (addresses : t.FinishAddresses (startup nu) (ctl(u)) res t.cube.n groups capacity width w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (V).reports (r.assignmentsAtLayout (changeAt(u,fEq)) proposed nu) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv S.pub (install SparseExterior.driver n S.routines)
      (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
      ∃ input : ScheduleClock.SparseCallInput S.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows nu.val sz (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (ids : ∀ e,t.id e=(gid e).val) :
    OriginalPrefixRun t header gid assignment path fbase (ctl(u)) t.p.siteWidth t.p.bodyCap startup r nu S pr
      proposed cc := by
  refine ⟨fEq,?_⟩
  rw [r.tapesAtLayout_assignments (changeAt(u,fEq)) proposed]
  exact actual.finishOnPrefix N t cell recv size raw site origin state siteID edgeID portID F original live
    host hdr body factors bank slot counts S pr u nu numberEq publishedFrame owned cap gid assignment path
    (r.atLayout (changeAt(u,fEq))) (r.assignmentsAtLayout (changeAt(u,fEq)) proposed) (startup nu)
    (header.withSubtotals cc) frame copied prepared axis allocation marks query guesses gates addresses
    observed patch locations extras roster ids

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalFramePrefixRun
section
/-! # The original selected signed finish from the admitted frame and its native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))

variable (builders : F.Builders fixed t.id (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size)) (agree : F.SourceAgreement fixed (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))) builders)
  (q : {v : Declared t.cube (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))) // (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).pins v.val}) (reports : (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).actual q.val.val)
  (publication : F.LookupPublication t)
local notation3 (prettyPrint := false) "slots" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length+t.cube.header.d.choose 2
local notation3 (prettyPrint := false) "operands" => declaredWords t.cube owns decl q.val
local notation3 (prettyPrint := false) "replayZ" => F.replay fixed operands
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "vis" => fun u => (visitsEquiv t.id (pub full.1 u) (mac full.1 u)
  (reg full.1 u) (mem full.1 u)).symm (full.2 u)
local notation3 (prettyPrint := false) "scan" => visitedOwnedScans (ar:=t.cube) vis

set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option autoImplicit false


open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement

variable (T : PositiveTeam t.id SparseExterior.driver n w) (pr : T.Prefix)
local notation3 (prettyPrint := false) "orig" => prefixVisits T pr
local notation3 (prettyPrint := false) "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ owns q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs owns q.val.val hidden

private theorem mappedNumber {a b : ℕ} (h : a=b) (i : Fin a) : ((finCongr h) i).val=i.val := by
  subst b
  rfl

/-- Continue this declared source with its genuine owned register state, the
real candidate report writer, the original boot's lookup arrays, and the
actual emitted sparse roster. This gives exactly the original-prefix input
to the outer canonical-proposal elimination. -/
theorem PreparationFrame.sourceEquiv_originalPrefixRunOnOwned
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1)
    (u : Fin (R+1)) (teamCount : t.cube.teams=R+1)
    (same : (T.pub,(orig).owned.val)=(pub full.1 u,((vis) u).owned.val))
    (programs : Site.Programs N)
    (hidden : (c : Fin t.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (ids : ∀ e,t.id e=(gid e).val)
    (fEq : initialBase=fr) (r : ReceivedRows (fun _ : Fin t.cube.teams => report(initialBase,u)) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (startup : Fin t.cube.teams → StartupArena)
    (hdr₀ : PositiveFields t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap t.cube.teams t.dim w)
    (cc : Fin (t.cube.teams*t.dim*w) → Bool)
    (installed : (pub replayZ.1 u 0).val=(startup (finCongr teamCount.symm u)).frame)
    (sourceDeck : CubePacket.WordPrepared (gadgetLookup t (pub full.1 u)
      (Fin.valEmbedding ∘ owns q.val.val.1) u.val D
      (Scatter.Assignment.bankData q.val.val.2 t.cube.header.packetBase t.cube.singleBank))
      t.id (pub full.1 u) ((vis) u).owned.val.2.2)
    (sourceHeader : HeaderSeed t (hdr₀.withSubtotals cc) (pub full.1 u)
      (rawAddress (startup (finCongr teamCount.symm u)) t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap)
      u.val ((vis) u).owned.val.2.2)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : t.FinishAddresses (startup (finCongr teamCount.symm u)) (ctl(u)) t.cube.header.profile t.cube.n t.cube.header.d
      t.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ input : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (cap : d.candidates ≤ t.cube.maxRows) :
    OriginalPrefixRun t hdr₀ gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase (ctl(u))
      t.p.siteWidth t.p.bodyCap startup r (finCongr teamCount.symm u) T pr proposed cc := by
  obtain ⟨bank,digits,⟨actual⟩⟩ := F.sourceEquiv_returnedCandidate fixed t N cell recv size raw positive site template
    origin state siteID edgeID portID geom input original live host hdr body factors slot builders agree q reports
    publication reached common room values space scanner constant scheduled
  have samePub : T.pub=pub full.1 u := congrArg Prod.fst same
  have currentFrame : ((scan).pub u 0).val=fr := (congrArg (fun p => (p 0).val) samePub).symm
  have sameMem := (congrArg (fun p => p.2.2.2) same).symm
  have number := mappedNumber teamCount.symm u
  have nuOwner : Fin.val ∘ (ownedBy(teamCount.symm))=Fin.valEmbedding ∘ owns q.val.val.1 :=
    funext fun j => mappedNumber teamCount.symm (owns q.val.val.1 j)
  let data := Scatter.Assignment.bankData q.val.val.2 t.cube.header.packetBase t.cube.singleBank
  let readsDeck (p : (Arg → Word w) × Memory w) :=
    CubePacket.WordPrepared (gadgetLookup t p.1 (Fin.valEmbedding ∘ owns q.val.val.1) u.val D data)
      t.id p.1 p.2
  have transfer := congrArg (fun z => (z.1,z.2.2.2)) same
  have deck := (congrArg readsDeck transfer).mpr sourceDeck
  let namedHeader (p : (Arg → Word w) × Memory w) := HeaderSeed t (hdr₀.withSubtotals cc) p.1
    (rawAddress (startup (finCongr teamCount.symm u)) t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap)
    (finCongr teamCount.symm u).val p.2
  have originalHeader : namedHeader (pub full.1 u,((vis) u).owned.val.2.2) := by
    dsimp only [namedHeader]
    rw [number]
    exact sourceHeader
  have copied := (congrArg namedHeader transfer).mpr originalHeader
  have extEq : full.1=replayZ.1 := Subtype.ext rfl
  have installedFrame : fr=(startup (finCongr teamCount.symm u)).frame :=
    currentFrame.symm.trans ((congrArg (fun ex => (pub ex u 0).val) extEq).trans
      installed)
  apply actual.originalPrefixRun N t cell recv size raw (site full.1) origin state siteID edgeID portID geom
    original live host hdr body factors bank slot digits T pr u (finCongr teamCount.symm u) number
    currentFrame sameMem cap gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase fEq r
    proposed startup hdr₀ cc installedFrame copied ?_ axis allocation marks query guesses gates addresses
    observed patch locations extras ?_ ids
  · rw [rawPath_banks,number,nuOwner]
    exact deck
  · simpa only [number] using roster

/-- Recover both immutable inputs from the same selected boot and continue the original prefix. -/
theorem PreparationFrame.sourceEquiv_originalPrefixRun
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1)
    (u : Fin (R+1)) (teamCount : t.cube.teams=R+1)
    (same : (T.pub,(orig).owned.val)=(pub full.1 u,((vis) u).owned.val))
    (boot : F.BootLookupAt t fixed source builders q u)
    (programs : Site.Programs N)
    (hidden : (c : Fin t.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (ids : ∀ e,t.id e=(gid e).val)
    (fEq : initialBase=fr) (r : ReceivedRows (fun _ : Fin t.cube.teams => report(initialBase,u)) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (startup : Fin t.cube.teams → StartupArena)
    (hdr₀ : PositiveFields t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap t.cube.teams t.dim w)
    (cc : Fin (t.cube.teams*t.dim*w) → Bool)
    (sameArena : boot.arena=startup (finCongr teamCount.symm u))
    (headerBits : (hdr₀.withSubtotals cc).bits=header)
    (sendAt : (boot.args u).dst=boot.arena.broadcastBase)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : t.FinishAddresses (startup (finCongr teamCount.symm u)) (ctl(u)) t.cube.header.profile t.cube.n t.cube.header.d
      t.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ input : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (cap : d.candidates ≤ t.cube.maxRows) :
    OriginalPrefixRun t hdr₀ gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase (ctl(u))
      t.p.siteWidth t.p.bodyCap startup r (finCongr teamCount.symm u) T pr proposed cc := by
  have sourceDeck := boot.prepared t fixed source F builders agree q reports D
  have rawHeader := boot.ownedHeader t fixed source F builders agree q reports (hdr₀.withSubtotals cc)
    (headerBits.trans (replayZ.1.property fixed).symm) sendAt
    ((congrArg StartupArena.header sameArena).trans addresses.headerSize) teamCount
    (teamCount ▸ addresses.teamsFit) addresses.wordPos addresses.endFit
  apply F.sourceEquiv_originalPrefixRunOnOwned fixed t N cell recv size raw positive site template origin state
    siteID edgeID portID geom input original live host hdr body factors slot builders agree q reports publication
    T pr reached common room values space scanner constant scheduled u teamCount same programs hidden gid ids fEq
    r proposed startup hdr₀ cc (boot.head.trans (congrArg StartupArena.frame sameArena)) sourceDeck ?_ axis allocation
    marks query guesses gates addresses observed patch locations extras roster cap
  rw [←sameArena]
  exact rawHeader

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSitePrefixRun
section
/-! # The original report and tally prefix on the chosen signed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type} {bits : P → ℕ} [Fintype A] [Fintype P] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (recv : A → Fin task.cube.cells) (amount : A → ℕ)

variable (positive : 0<task.cube.header.d)
open MotifBase MeanChoice GroupWeights
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Diagonal.ExternalSew.Fragments
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells)
  task.cube.n task.cube.header.d positive

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable (arena : StartupArena)
    (headerData : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (claim : Fin (task.cube.teams*task.dim*w) → Bool)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh geomGates outputs field off ell literalCtl : ℕ)
    (fixed : Routing.Block (R+1))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (origins : Fin (R+1) → ℕ)
    {cb lb widthO outCount ns np : ℕ} {σ : Type} [Fintype σ] (progState : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns task.cube.cables np task.cube.cells cb lb widthO σ)
    (geometryInput : HeaderExterior wire header → Fin (R+1) → σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (reportHost : Fin D.entries → Fin task.cube.cells) (hdr : Fin D.entries → BundleHeader)
    (body factors : Fin D.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))

local notation3 (prettyPrint := false) "frozen" => fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout task.before task.after x (ctl(u)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports task.cube N cell own slot label
  (fun u => report(frame,u)) reportHost frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))

variable (builders : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount)) (agree : F.SourceAgreement fixed (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))) builders)
  (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).pins v.val}) (reports : (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).actual q.val.val)

local notation3 (prettyPrint := false) "packet" => headerData.withSubtotals claim
local notation3 (prettyPrint := false) "rawBase" => rawAddress arena task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "payload" => declaredWords ar own decl q.val
local notation3 (prettyPrint := false) "replayed" => F.replay fixed payload
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "vis" => fun u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
variable (T : PositiveTeam task.id SparseExterior.driver n w) (pr : T.Prefix)
local notation3 (prettyPrint := false) "orig" => prefixVisits T pr
local notation3 (prettyPrint := false) "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origins u) task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ own q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs own q.val.val hidden

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

/-- Register the public writer and ordinary report/kernel continuation on one
actually attained signed frame. Its public data, lookup deck, tally subtotal
and owned return all come from the chosen site's chronological prefix. -/
theorem PreparationFrame.SelectedLookupSites.originalPrefixRun
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (sameReturn : (T.pub,(orig).owned.val)=((pub ∘ back) full.1 u,((vis) u).owned.val))
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (fEq : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocation : ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) task.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows) :
    OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim := by
  let x := back (replayed).1
  let memory := chosen.site x u
  have space : task.after.packed≤2^w := by
    apply Nat.le_trans _ addresses.endFit.le
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits,AfterTasks.localBase,AfterTasks.fresh,
      AfterTasks.descriptors,AfterTasks.refs]
    omega
  have axes : task.cube.header.a=task.cube.n+1 := by rw [memory.input.geometry]; rfl
  let bank := bankData q.val.val.2 task.cube.header.packetBase task.cube.singleBank
  let numbering := Fin.valEmbedding ∘ own q.val.val.1
  have capacity := (CubeAllocation.team_count task.cube bank.axis numbering u.val).trans_eq addresses.vertices
  have shared := chosen.sharedCubeWords (fun y j => by
    obtain ⟨ret,seen,_⟩ := chosen.attained y j
    exact ⟨previous,origin,task.cube.cables,task.cube.cells,rawBase,w,seen.oldWords⟩) valid axes space
  have groups := F.groupMap ar label recv amount chosen.projection.groupNumber q.val
  have ready := PreparationFrame.SelectedLookupSites.signedOwnedReadback G skeleton header task D pp lp pin guess
    dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell label recv amount wire same
    arena packet previous origin fresh geomGates outputs field off ell literalCtl fixed source F builders agree q reports
    snap charge tail chosen cube valid axes baseRoom addresses.headerSize addresses.position addresses.endFit space
    teamCount addresses.teamsFit addresses.wordPos values cubeRoom u dest dim capacity addresses.digitsFit.le
  exact F.sourceEquiv_originalPrefixRunOnOwned (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) fixed task N cell recv amount word positive
    (fun y j => chosen.site (back y) j) (task.lookupFrame 0) origins progState siteID edgeID portID geom geometryInput
    original live reportHost hdr body factors slot builders agree q reports chosen.publication T pr reached
    (chosen.commonFrame (replayed).1) space values cubeRoom (fun j => (shared (replayed).1 j).scanner)
    (fun j => (shared (replayed).1 j).fields (task.lookupFrame 0)) groups u teamCount sameReturn programs hidden
    gid ids fEq r proposed (fun _ => arena) headerData claim (memory.origin.trans baseRoom) ready.2.1 ready.2.2
    axis allocation marks query guesses gates addresses observed patch locations extras roster cap

/-- Register all issued report and continuation operands on the chosen frame.
The admitted route decoder supplies the remaining ownership equality uniformly
over every original source proposal and subtotal. -/
theorem PreparationFrame.SelectedLookupSites.registerOriginalPrefix
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (fEq : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocation : ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) task.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) ((pub ∘ back) full.1 u,((vis) u).owned.val)
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  refine ⟨fun sameReturn => ?_⟩
  exact PreparationFrame.SelectedLookupSites.originalPrefixRun G skeleton header task D pp lp pin guess dst ib hb sb
    frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive wire same arena
    headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F origins progState siteID
    edgeID portID geom geometryInput original live reportHost hdr body factors slot builders agree q reports T pr
    snap charge tail chosen reached cube valid baseRoom values cubeRoom u teamCount sameReturn dest programs hidden
    gid ids fEq r proposed axis allocation marks query guesses gates addresses observed patch locations extras roster cap

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSourceIssuance
section
/-! # Issuing the original prefix from the selected frame's reached report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type} {bits : P → ℕ} [Fintype A] [Fintype P] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (recv : A → Fin task.cube.cells) (amount : A → ℕ)

variable (positive : 0<task.cube.header.d)
open MotifBase MeanChoice GroupWeights
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Diagonal.ExternalSew.Fragments
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells)
  task.cube.n task.cube.header.d positive

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable (arena : StartupArena)
    (headerData : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (claim : Fin (task.cube.teams*task.dim*w) → Bool)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh geomGates outputs field off ell literalCtl : ℕ)
    (fixed : Routing.Block (R+1))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (origins : Fin (R+1) → ℕ)
    {cb lb widthO outCount ns np : ℕ} {σ : Type} [Fintype σ] (progState : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns task.cube.cables np task.cube.cells cb lb widthO σ)
    (geometryInput : HeaderExterior wire header → Fin (R+1) → σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (reportHost : Fin D.entries → Fin task.cube.cells) (hdr : Fin D.entries → BundleHeader)
    (body factors : Fin D.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))

local notation3 (prettyPrint := false) "frozen" => fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout task.before task.after x (ctl(u)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports task.cube N cell own slot label
  (fun u => report(frame,u)) reportHost frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))

variable (builders : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount)) (agree : F.SourceAgreement fixed (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))) builders)
  (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).pins v.val}) (reports : (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).actual q.val.val)

local notation3 (prettyPrint := false) "packet" => headerData.withSubtotals claim
local notation3 (prettyPrint := false) "rawBase" => rawAddress arena task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "payload" => declaredWords ar own decl q.val
local notation3 (prettyPrint := false) "replayed" => F.replay fixed payload
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "vis" => fun u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
variable (T : PositiveTeam task.id SparseExterior.driver n w) (pr : T.Prefix)
local notation3 (prettyPrint := false) "orig" => prefixVisits T pr
local notation3 (prettyPrint := false) "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origins u) task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ own q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs own q.val.val hidden

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000


/-- Read the uncast source allocation, marked bits and report tape on the same
physical layout that issued them. The selected site's public register gives the
current processor frame when the decoded ownership return is identified. -/
theorem PreparationFrame.SelectedLookupSites.issueSourcePrefix
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocation : ReportAllocation task.before task.after (task.cube.cellWriter frame (ctl(u)) axis)
      (report(frame,u)) (r.cells (finCongr teamCount.symm u)) task.after.reportCursor)
    (marks : ∀ c ∈ r.cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    (returned : ∃ cur descriptor, Nonempty (ReportArgumentCut (orig).reports
      (proposed (finCongr teamCount.symm u)) cur descriptor))
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows)
    (issued : (Arg → Word w) × List (TeamRAM.Event w) × RoutingISA.Bank w × Memory w)
    (identified : issued=F.sourceOwnedAt fixed source builders agree q reports u) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) issued
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  subst issued
  refine ⟨fun matched => ?_⟩
  have registers : T.pub=(pub ∘ back) full.1 u := congrArg Prod.fst matched
  have atFrame : frame=fr := ((congrArg (fun z : Arg → Word w => (z 0).val) registers).trans
    (chosen.site (back full.1) u).origin).symm
  obtain ⟨cur,desc,observed⟩ := returned
  have allocation' := r.allocationAtFrame task (ctl(u)) task.p.siteWidth task.p.bodyCap atFrame
    (finCongr teamCount.symm u) (ctl(u)) axis allocation
  have marks' := r.marksAtFrame task (ctl(u)) task.p.siteWidth task.p.bodyCap atFrame (finCongr teamCount.symm u) marks
  have tape := r.cutAtLayout (frameCast(u,atFrame)) proposed (finCongr teamCount.symm u) (orig).reports observed.some
  have registration := PreparationFrame.SelectedLookupSites.registerOriginalPrefix G skeleton header task D pp lp
    pin guess dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive
    wire same arena headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F origins
    progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot builders agree
    q reports T pr snap charge tail chosen reached cube valid baseRoom values cubeRoom u teamCount dest programs hidden
    gid ids atFrame r proposed axis allocation' marks' query guesses gates addresses tape patch locations extras roster cap
  exact registration.atSource matched

/-- On the physical processor frame, combine its allocated report rows and
marked positions with the registered tape returned on the original candidate
and the sparse patch produced on the very same argument invocation. -/
theorem PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrame
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (snap : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
              (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (atFrame : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocated :
      ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis) (report(fr,u))
        ((r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u)) task.after.reportCursor ∧
      ∀ c ∈ (r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u),
        ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    (returned : ∃ cur descriptor, Nonempty (ReportArgumentCut (orig).reports
      ((r.assignmentsAtLayout (frameCast(u,atFrame)) proposed) (finCongr teamCount.symm u)) cur descriptor))
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ (Orig : Type) (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
        (geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2),
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows)
    (issued : (Arg → Word w) × List (TeamRAM.Event w) × RoutingISA.Bank w × Memory w)
    (identified : issued=F.sourceOwnedAt fixed source builders agree q reports u) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) issued
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  obtain ⟨cur,desc,observed⟩ := returned
  obtain ⟨Orig,patch,locations,extras,built,produced⟩ := roster
  rw [identified]
  exact PreparationFrame.SelectedLookupSites.registerOriginalPrefix G skeleton header task D pp lp pin guess
    dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive
    wire same arena headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F
    origins progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot
    builders agree q reports T pr snap charge tail chosen reached cube valid baseRoom values cubeRoom u teamCount
    dest programs hidden gid ids atFrame r proposed axis allocated.1 allocated.2 query guesses gates addresses
    observed.some patch locations extras ⟨built,produced⟩ cap

end TeamContraction

end BorderVNP
end Computability
end OAI
end
