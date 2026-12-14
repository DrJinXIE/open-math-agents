-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0093
import OAI.Fused.W0084
import OAI.Fused.W0094
import OAI.Fused.W0106
import OAI.Fused.W0095
import OAI.Fused.W0101
import OAI.Fused.W0105
import OAI.Fused.W0103
import OAI.Fused.W0085

-- SOURCE OAI.Computability.BorderVNP.DiagonalDecodedOwnerTables
section
/-! # The controller's returned owner table on every recovered positive prefix -/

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

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

open CellDispatch

/-- Transfer each complete owner table read from the physical route's final argument RAM
to the exact supported returned prefix used by the private compiler. This preserves the count,
global numbering and every owned or unowned control row, including empty rows. -/
theorem PreparedHistoryDecoder.supported_owner_tables
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (C : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (C q) → Fin (R+1))
    (baseWord : (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) →
      Fin (R+1) → ℕ)
    (sourceRows : ∀ i q v claim (rows : Report i q v) u,
      let source := (routed i q claim).symm ⟨v,rows⟩
      OwnerTable (pub u) (source.2.2 u).val.2.2 ⟨u.val,baseWord ⟨i,q,v,claim,rows⟩ u,C q⟩
        (PositiveTeam.ownerWord (owner q v))) :
    let team := supportedTeam id B limit burst room next
    let prep := (decoder.supported limit burst room next Route Report routed).val
    ∀ (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (team z.1 u).pub ((team z.1 u).postMemory (z.2 u)) ⟨u.val,baseWord f u,C f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)) := by
  intro team prep f u
  obtain ⟨i,q,v,claim,rows⟩ := f
  let z := prep.symm ⟨i,q,v,claim,rows⟩
  have cut := (decoder.supported limit burst room next Route Report routed).property i q v claim rows
  have finalMemory := congrArg Prod.snd (congrArg Prod.snd ((cut.2 u).1))
  change OwnerTable (pub u) (z.2 u).2.val.2.2 _ _
  rw [finalMemory]
  exact sourceRows i q v claim rows u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalObservedFrameBuilders
section
/-! # Retaining the actual scanner observation of each selected builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments TeamContraction

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {b : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}

/-- The actual all-team scanner runs in the builder's inverse on this routed
assignment, starting at its own installed dictionary. -/
noncomputable def DeliveredBuilder.ownedAt (B : DeliveredBuilder ar owners decl raw id pub mac b m)
    (q : Matching ar owners decl raw) : TeamRows.Returns (Fin (R+1)) ar w :=
  ownedHistory ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2) (B.owned.symm q)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : Frame) (count : ℕ)

/-- The selected scanner inverse has the returned delivery, pin substitutions
and observations on the very same hardware banks as the external route replay. -/
def PreparationFrame.ObservedBuilders (B : F.Builders fixed id owners) : Prop :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
      ∀ q : Matching ar owners decl raw.val, let endRows := (B raw).ownedAt q
        OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count endRows ∧
          ObservedOwned ar decl F.group endRows owners raw.val q.val

private theorem transport_builder {raw raw' : Symbols ar.header.d → List Bool}
    {p p' : Fin (R+1) → Arg → Word w} {mac₀ mac₁ : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {m m' : Fin (R+1) → Memory w} (S : SourceReports ar owners)
    (handoff : TeamRows.Returns (Fin (R+1)) ar w → Prop) (group : Fin ar.header.d → Fin (R+1))
    (words : raw=raw') (pubs : p=p') (macros : mac₀=mac₁) (regs : b=b') (outputs : m=m')
    (B : DeliveredBuilder ar owners decl raw id p mac₀ b m) (agree : B.matchesSource S)
    (attained : ∀ q : Matching ar owners decl raw, handoff (B.ownedAt q) ∧
      ObservedOwned ar decl group (B.ownedAt q) owners raw q.val) :
    ∃ B' : DeliveredBuilder ar owners decl raw' id p' mac₁ b' m', B'.matchesSource S ∧
      ∀ q : Matching ar owners decl raw', handoff (B'.ownedAt q) ∧
        ObservedOwned ar decl group (B'.ownedAt q) owners raw' q.val := by
  subst raw'; subst p'; subst mac₁; subst b'; subst m'
  exact ⟨B,agree,attained⟩

set_option maxHeartbeats 1100000 in
/-- Choose the builder, mathematical row agreement and full observed owned
receipt together at each raw exterior. Reindexing the genuine return to
the replay preserves all three. -/
theorem PreparationFrame.observedBuildersOnReturned (S : SourceReports ar owners)
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∃ B : DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2),
          B.matchesSource S ∧ ∀ q : Matching ar owners decl (f.receivedRows F.rows F.group),
            OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count (B.ownedAt q) ∧
            ObservedOwned ar decl F.group (B.ownedAt q) owners (f.receivedRows F.rows F.group) q.val) :
    ∃ B : F.Builders fixed id owners, F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template count B := by
  classical
  let Candidate (raw : SharedWords ar decl) := DeliveredBuilder ar owners decl raw.val id
    (pub (F.replay fixed raw).1) (mac (F.replay fixed raw).1)
    (fun u => ((F.replay fixed raw).2 u).val.2.1) (fun u => ((F.replay fixed raw).2 u).val.2.2)
  have which (raw : SharedWords ar decl) : ∃ B : Candidate raw, B.matchesSource S ∧
      let z := F.replay fixed raw
      ∃ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
        ∀ q : Matching ar owners decl raw.val, OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count
          (B.ownedAt q) ∧ ObservedOwned ar decl F.group (B.ownedAt q) owners raw.val q.val := by
    obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
    let z := F.replay fixed raw
    obtain ⟨B,source,seen⟩ := installAt raw H f ft fr writer actual pinned read
    obtain ⟨B',src,records⟩ := transport_builder id owners S
      (OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count) F.group read
      (funext fun u => (actual u).1) (funext fun u => (actual u).2.1)
      (funext fun u => congrArg Prod.fst (actual u).2.2) (funext fun u => congrArg Prod.snd (actual u).2.2) B source seen
    exact ⟨B',src,H,f,ft,fr,writer,actual,pinned,read,records⟩
  choose B source records using which
  exact ⟨B,⟨fun raw => (source raw).1,fun raw => (source raw).2⟩,records⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrameReportBuilders
section
/-! # Signed report builders on the selected physical preparation frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (task : SignedTaskArena.Layout)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} (fixed : Block (R+1))
    {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L task.cube decl header pin pub mac reg mem)
    {Cell Data : Type*} [Fintype Data] (label : Cell → Label (task.cube.n+1) task.cube.header.d)
    (recv : Data → Cell) (amount : Data → ℕ) (template : Frame) (frame dataCount : ℕ)

local notation "ar" => task.cube
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "total" => dataCount+task.cube.header.d.choose 2

/-- Physical controls and reports on every owned scan reached from the selected
frame. No return of the later cell evaluator appears among its inputs. -/
abbrev PreparationFrame.AfterOwned (S : SourceReports ar own) : Prop :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∀ (q : Matching ar own decl (f.receivedRows F.rows F.group)) (endRows : TeamRows.Returns (Fin (R+1)) ar w),
          OwnedHandoff f F.rows (F.source z.1) ar decl F.group template task.id total endRows →
          ObservedOwned ar decl F.group endRows own (f.receivedRows F.rows F.group) q.val →
          ∃ program : Fin (R+1) → OpenSuffix.Inputs,
            OpenSuffix.ControlFamily program endRows.pub endRows.macros endRows.finalRegs endRows.output (S.pins q.val) ∧
            (S.pins q.val → ∀ u, ∃ v : LocalReportData (endRows.pub u) (endRows.macros u) (endRows.finalRegs u)
              (endRows.output u), SameReportCells v.cells (S.cells q.val u))

set_option maxHeartbeats 1400000 in
/-- The returned writers on every physical exterior determine their own signed
dictionary, owner scans and row choices. Only the four reached controls, the
local report setup and its actual sparse argument continuation are needed
after observing the owned scans. -/
theorem PreparationFrame.signedReportBuilders (S : SourceReports ar own)
    (rows : F.rows=(ar).sharedRows frame decl.1.val dataCount)
    (table : F.tab=(ar).table frame total) (common : ∀ x u,readings (pub x u) 0=frame)
    (space : task.after.packed≤2^w) (values : CubeConstants.valueBound task.id<2^w)
    (room : (ar).ReplayRoom w frame)
    (words : ∀ x u, SharedCubeWords task decl F.group u.val (readings (pub x u)) (F.source x u) dataCount)
    (scheduled : F.group=declaredTeam ar decl label recv amount R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) (copies : 1≤(ar).K)
    (afterOwned : F.AfterOwned task fixed label recv amount template dataCount S) :
    ∃ B : F.Builders fixed task.id own, F.SourceAgreement fixed S B ∧
      F.ObservedBuilders fixed task.id own template total B := by
  apply F.observedBuildersOnReturned fixed task.id own template total S
  intro raw z H f ht hr writer actual pins received
  have commonAt (u : Fin (R+1)) : readings (H u).pub 0=frame := (actual u).1 ▸ common z.1 u
  have wordsAt (u : Fin (R+1)) : SharedCubeWords task decl F.group u.val (readings (H u).pub) (F.source z.1 u) dataCount :=
    (actual u).1 ▸ words z.1 u
  have continuation := afterOwned raw H f ht hr writer actual pins received
  rw [rows] at writer continuation ⊢
  exact writer.signedReportBuilder task decl label recv amount F.group template frame dataCount S commonAt
    (ht.trans table) space values (fun u => (commonAt u).symm ▸ room) wordsAt scheduled least copies continuation

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedPinnedFrames
section
/-! # Selecting one physical signed implementation for each admitted cube broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
/-- The native pin return and its public/macro inputs on a variable wire
allocation. The admitted wire reads the same public header as the decoder. -/
noncomputable abbrev pinnedBroadcastFrame (c : RawBroadcast ar) (wire : WireLayout (R+1) r link)
    (same : wire.header=L.header) :=
  let back := (HeaderExterior.changeLayout L wire same (p(c)).bits).symm
  let key := fun x : HeaderExterior wire (p(c)).bits => (headers).symm ⟨p(c),back x⟩
  let pins := fun x u => (U (key x) u).pins
    ((Equiv.arrowCongr (finCongr (pinWidth (key x) u).symm) (Equiv.refl Bool)) ((G.jointGuess ib hb sb).symm rawPin u))
  PreparationFrame G wire ar (decodedBroadcast ar c) (p(c)).bits live (fun x u => (U (key x) u).pub)
    (fun x u => CompactMachine.install gen n (U (key x) u).routines) (fun x u => (pins x u).val.2.1)
    (fun x u => (pins x u).val.2.2)

local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

/-- The wires, complete writer frames and observed builders of the very same
physical implementation, indexed by the parsed cube bits. -/
structure AdmittedPinnedFrames where
  /-- Header and relay lengths for this physical broadcast. -/
  wire : RawBroadcast ar → WireLayout (R+1) r link
  /-- All relay layouts use the original header length. -/
  extent : ∀ c, (wire c).header=L.header
  /-- The actual native preparation on each admitted declaration. -/
  frame : ∀ (c : CheckedBroadcast ar), allowed c.val → PF(c.val,wire c.val,extent c.val)
  /-- The installed per-exterior owner and report programs of that preparation. -/
  builder : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).Builders fixed id owners
  /-- Source rows and endpoint tests of the selected builder. -/
  source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).SourceAgreement fixed S (builder c a)
  /-- The selected inverse retains its actual routing and ownership scans. -/
  observed : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
    (frame c a).ObservedBuilders fixed id owners template entries (builder c a)

set_option maxHeartbeats 900000 in
/-- Choose each admitted frame together with its observed scanner inverse.
A malformed or over-capacity declaration only needs a wire with the parser's
header extent, since a prepared execution at those bits is impossible. -/
theorem admittedPinnedFrames_nonempty
    (real : ∀ c : CheckedBroadcast ar, allowed c.val →
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B) :
    Nonempty (AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      LocalRow.declarationInRange c → allowed c →
      ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B := by
    by_cases h : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen⟩ := real ⟨c,h.1⟩ h.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen⟩⟩
    · exact ⟨L,rfl,fun range admitted => (h ⟨range,admitted⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩⟩

set_option maxHeartbeats 1200000 in
/-- Select all eligible broadcasts together with any additional physical
readback of their actual frame and builder. The frame used by the weighted
inverse remains the one used for the native return and its terminating
clock at every raw word. -/
theorem admittedPinnedFrames_with
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      ∀ (ok : LocalRow.declarationInRange c) (a : allowed c), ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧ Q ⟨c,ok⟩ a wire same F B := by
    by_cases e : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen,held⟩ := real ⟨c,e.1⟩ e.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen,held⟩⟩
    · exact ⟨L,rfl,fun ok a => (e ⟨ok,a⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen held using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩,held⟩

local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 750000 in
/-- The actual joint prepared inputs at the fixed raw pin, profile and claim
are in bijection with the padded routed assignments and their private reports.
The scanner receipts of this very equivalence are retained by the candidate. -/
noncomputable def AdmittedPinnedFrames.preparations
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    (Σ c : RawBroadcast ar, runs(c)) ≃ Σ q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v},
      S.actual q.val :=
  routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S rawPin
    profile claim candidates.wire candidates.extent allowed checked honest candidates.frame candidates.builder candidates.source

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The report observations of the selected admitted writer frames -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 500000
set_option maxRecDepth 7000

/-- The source reports are the ones read by the chosen writer frame, on
its own preparation inverse. This statement ranges over every source
proposal, including those later rejected by private computation. -/
def PreparationFrame.ReportCutsOn (agree : F.SourceAgreement fixed S B) : Prop :=
  ∀ (q : {v : Declared ar owners decl // S.pins v.val}) (r : S.actual q.val.val) (u : Fin (R+1)),
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,r⟩
    let visit := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ∃ cursor description, Nonempty (ReportArgumentCut visit.reports (r u) cursor description)

/-- Observing the original physical source inverse supplies the cut for
every team, uniformly in the proposed report tape. -/
theorem PreparationFrame.reportCutsOn (agree : F.SourceAgreement fixed S B) :
    F.ReportCutsOn fixed S B agree := by
  intro q r u
  exact ⟨_,_,F.sourceEquiv_report_cut fixed S B agree q r u⟩

end TeamContraction

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

/-- Select the implementation, its extra writer properties, and the actual
unscreened report cuts simultaneously. Source observations use precisely
the builder and agreement proofs retained by the chosen frame. -/
theorem admittedPinnedFrames_with_report_cuts
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) ∧
        (chosen.frame c a).ReportCutsOn fixed S (chosen.builder c a) (chosen.source c a) := by
  obtain ⟨chosen,held⟩ := admittedPinnedFrames_with G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries Q real
  exact ⟨chosen,fun c a => ⟨held c a,(chosen.frame c a).reportCutsOn fixed S (chosen.builder c a) (chosen.source c a)⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedBundleRows
section
/-! # The bundle inputs of each actual row of a prepared native report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM
open private originalInputs from OAI.Fused.W0055

variable {l : ReportLayout} {w description : ℕ}

/-- The report cursor advances through exactly the earlier rows of this local scan. -/
def previousReportCursor (cs : List (ReportCell l)) (q : ReportCursor) (i : ℕ) : ReportCursor :=
  (cs.take i).foldl (fun previous cell => cell.after previous) q

/-- The numeric memory immediately before a row is the ordered image of the
preceding compiled cell writes. -/
def previousReportMemory (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  cellImages (cs.take i) q m

private theorem cellInput_get (cs : List (ReportCell l)) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ)
    (inputs : cellInputs w description cs q base m) (i : Fin cs.length) :
    (cs.get i).Input (previousReportCursor cs q i.val) w (base+6*i.val) description (previousReportMemory cs q m i.val) := by
  induction cs generalizing q base m with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,previousReportCursor,previousReportMemory,List.take_zero,
        List.foldl_nil,cellImages,List.get_cons_zero] using inputs.1
    · have after := ih (c.after q) (base+6) (c.image q m) inputs.2 j
      simpa only [Fin.val_succ,previousReportCursor,previousReportMemory,List.take_succ_cons,List.foldl_cons,cellImages,
        List.get_cons_succ',Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm 6 (6*j.val)] using after

/-- Extract the actual native private-bundle scanner inputs at any compact
row, with the same count image and six-word bundle pointer as the compiler. -/
theorem PreparedReportInput.bundleAt {pub : Arg → Word w} {mem : Memory w} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub mem cs q description) (i : Fin cs.length) :
    let c := cs.get i
    let prev := previousReportCursor cs q i.val
    bundleInputs w l description c.bundles (c.localStart prev) (l.bundleTable+6*c.first)
      ((c.countFrame prev).image .count (previousReportMemory cs q (readings mem) i.val)) :=
  (cellInput_get cs q l.headers (readings mem) (originalInputs seed) i).1.bundles

open RoutingISA.TypedTaskBuilder

/-- The source reports visited by the actual local owner scan, indexed using
the global cell determined by the running count. -/
noncomputable def visitedReportRows (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :=
  List.ofFn fun i : Fin (rows.before raw rows.cells) => atCell (globalCell rows.toLayout raw i.val)

/-- This compact list is exactly the increasing restriction of all global
cells to the processor's local owner word. -/
theorem visitedReportRows_scan (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :
    visitedReportRows rows raw atCell =
      ((List.range rows.cells).filter fun c => decide (rows.owner raw c=rows.team)).map atCell := by
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl]
  simp only [visitedReportRows,List.map_ofFn,Function.comp_def]

/-- Each physically owned global cell occurs at the index given by the owner
prefix counter, even when a different team proposed different owners. -/
theorem visitedReportRows_owned (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    ∃ j : Fin cs.length, j.val=rows.before raw c ∧ cs.get j=atCell c := by
  have member : c ∈ ((List.range rows.cells).filter fun x => decide (rows.owner raw x=rows.team)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr realCell,by simp only [owned,decide_true]⟩
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl,List.mem_ofFn] at member
  obtain ⟨i,address⟩ := member
  have previous := (global_spec rows.toLayout raw i.isLt).2.2
  change globalCell rows.toLayout raw i.val=c at address
  rw [address] at previous
  let cs := visitedReportRows rows raw atCell
  let j : Fin cs.length := ⟨i.val,by simpa only [cs,visitedReportRows,List.length_ofFn] using i.isLt⟩
  have selected : cs.get j = atCell c := by
    simpa only [cs,j,visitedReportRows,List.get_eq_getElem,List.getElem_ofFn] using congrArg atCell address
  exact ⟨j,previous.symm,selected⟩

/-- A prepared scanner yields the compiler's actual bundle inputs at the
local prefix length of each owned global ordinal. -/
theorem PreparedReportInput.ownedBundleAt {pub : Arg → Word w} {mem : Memory w} {q : ReportCursor}
    (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (seed : PreparedReportInput pub mem (visitedReportRows rows raw atCell) q description)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    let previous := previousReportCursor cs q (rows.before raw c)
    let r := atCell c
    bundleInputs w l description r.bundles (r.localStart previous) (l.bundleTable+6*r.first)
      ((r.countFrame previous).image .count (previousReportMemory cs q (readings mem) (rows.before raw c))) := by
  let cs := visitedReportRows rows raw atCell
  obtain ⟨j,previous,selected⟩ := visitedReportRows_owned rows raw atCell c realCell owned
  have native := seed.bundleAt j
  change bundleInputs w l description (cs.get j).bundles ((cs.get j).localStart (previousReportCursor cs q j.val))
    (l.bundleTable+6*(cs.get j).first) (((cs.get j).countFrame (previousReportCursor cs q j.val)).image .count
      (previousReportMemory cs q (readings mem) j.val)) at native
  rw [selected,previous] at native
  exact native

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalVisitedReportWidths
section
/-! # Recovering each returned sparse tail width on the local report owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TypedTaskBuilder DiagonalTallyAllocation

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- The real signed report return published the unfilled row's tail width at
its original global number for every choice of its count and use bits. -/
theorem returned_report_width (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) (i : Fin cs.length) :
    readings ret.val.2.2 (l.tailWidths+cs[i].number)=cs[i].tailWidth := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let j : Fin chosen.val.length := ⟨i.val,i.isLt.trans_eq chosen.length.symm⟩
  have actual := returned_report_binding alloc seed ret j
  have same := chosen.row_eq i
  have ordinal := congrArg ReportCell.number same
  have number : chosen.val[j].number=cs[i].number := ordinal
  have width : chosen.val[j].tailWidth=cs[i].tailWidth :=
    (congrArg ReportCell.tailWidth same).trans (ReportCell.withTape_tailWidth ..)
  exact (congrArg (fun k => readings ret.val.2.2 (l.tailWidths+k)) number.symm).trans (actual.width.trans width)

/-- The word indexed by an owned global number on the actual report return
holds the width of the selected source row. -/
theorem returned_owned_width (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (numbers : ∀ c, (atCell c).number=c) (csEq : cs=visitedReportRows layout raw atCell)
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (c : ℕ) (realCell : c<layout.cells)
    (owned : layout.owner raw c=layout.team) :
    readings ret.val.2.2 (l.tailWidths+c)=(atCell c).tailWidth := by
  subst cs
  obtain ⟨i,_,selected⟩ := visitedReportRows_owned layout raw atCell c realCell owned
  have width := returned_report_width alloc seed ret i
  change readings ret.val.2.2 (l.tailWidths+((visitedReportRows layout raw atCell).get i).number)=
    ((visitedReportRows layout raw atCell).get i).tailWidth at width
  rwa [selected,numbers] at width

/-- The actual native report return determines its chronological count and use
stream, padded with false only beyond the last requested digit. -/
noncomputable def PreparedReportInput.returnedTape (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (k : ℕ) : Bool :=
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let tape := (reportAssignmentEquiv cs).symm chosen
  if h : k < (reportBits cs).length then tape ⟨k,h⟩ else false

/-- Offset of the first chosen bit of the indicated global cell on this
one native team, following every preceding local row in chronological order. -/
def returnedTapePosition (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (source : List (ReportCell l)) (c : ℕ) : ℕ :=
  ((source.take (layout.before raw c)).map ReportCell.tailWidth).sum

/-- Stable compact enumeration of the proposed global source cells reconstructs
the exact returned assignment, including all digits of rejected private reports. -/
theorem PreparedReportInput.returnedVisitedRows (layout : CellControlRows.Layout) (raw : ℕ → ℕ)
    (atCell : ℕ → ReportCell l) (order : cs=visitedReportRows layout raw atCell)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) :
    visitedReportRows layout raw (fun c => (atCell c).withTape (seed.returnedTape ret)
      (returnedTapePosition layout raw cs c)) = ((assignedReportReturnEquiv seed mac s).symm ret).val := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  have length : cs.length = layout.before raw layout.cells := by
    rw [order,visitedReportRows,List.length_ofFn]
  apply List.ext_getElem
  · simpa only [visitedReportRows,List.length_ofFn] using length.symm.trans chosen.length.symm
  · intro i hi hi'
    have inRange : i<cs.length := hi'.trans_eq chosen.length
    let j : Fin cs.length := ⟨i,inRange⟩
    have native := chosen.row_eq j
    change chosen.val[i]=cs[i].withTape (seed.returnedTape ret) ((cs.take i).map ReportCell.tailWidth).sum at native
    have range : i<layout.before raw layout.cells := j.isLt.trans_eq length
    have cell : cs[i]=atCell (globalCell layout.toLayout raw i) := by
      calc
        cs[i] = (visitedReportRows layout raw atCell)[i]'(order ▸ inRange) := getElem_congr_coll order
        _ = _ := by simp only [visitedReportRows,List.getElem_ofFn]
    have pos := (global_spec layout.toLayout raw range).2.2
    simp only [visitedReportRows,List.getElem_ofFn]
    rw [native,cell]
    exact congrArg ((atCell _).withTape _) (congrArg (fun k => ((cs.take k).map ReportCell.tailWidth).sum) pos)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedSparseReportClock
section
/-! # Transport the actually returned report source to the native post-scan roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory TypedTaskBuilder

variable {Site E I P A : Type} [Fintype P] {w : ℕ} {a : CubeArena.Layout}
    {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {assigned : ℕ → ℕ}
    {r description p d R H B : ℕ} {team : Fin (r+1)} {pub : Arg → Word w} {m : Memory w}
    {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ} {l : CellControlRows.Layout} {mem : ℕ → ℕ}

variable {inputs : A → ℕ}
    (S : SparseReportSources Site E I P a D label recv inputs assigned team.val description p d R H B src f bank l mem)

local notation "owner" => scheduledCellOwner a D label assigned

/-- Recover an original native roster on the very same fields used in the
report charge, and identify its compact array with the private report return. -/
theorem SparseReportSources.LocalReadback.returnedRoster {arena : SignedTaskArena.Layout}
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (submitted : ℕ → SparseExterior.Owned) {L : ReportLayout} (atCell : ℕ → ReportCell L)
    {cs : List (ReportCell L)} {q : ReportCursor} {buf : Memory w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
    (rawSeed : PreparedReportInput pub buf cs q description) (ret : Returns prepareCellReports pub mac reg buf)
    (ordered : cs=visitedReportRows l mem atCell)
    (roster : ProducedRoster arena l mem p geom extra src)
    (seed : PreparedReportInput pub buf (S.reportRows (team:=team)) q description) :
    let selected := fun c : ℕ => (atCell c).withTape (rawSeed.returnedTape ret) (returnedTapePosition l mem cs c)
    S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        (((List.range l.cells).filter (fun c => decide (l.owner mem c=l.team))).map selected) →
      ProducedRoster arena l mem S.places S.geometry S.extra src ∧
      PreparedReportInput pub buf (S.reportRows (team:=team)) q description ∧
      S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        ((assignedReportReturnEquiv rawSeed mac reg).symm ret).val := by
  intro selected source
  have actual := (visitedReportRows_scan l mem selected).symm.trans (rawSeed.returnedVisitedRows l mem atCell ordered ret)
  refine ⟨?_,seed,?_⟩
  · rw [source.placedEq,source.geometryEq,source.extraEq]
    exact roster
  · rw [←actual]
    exact source

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCompletedReader
section
/-! # Native team and reader readback on the accepted report candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.UncheckedCandidate

open VPVNP.BurstRAM TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube DiagonalTallyCellReports

variable {axes box lanes selectors symbols teams n w reserve groups cap dim digits : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {fields : PositiveFields reserve axes groups cap teams dim digits}
    (X : UncheckedCandidate id gen n w teams dim digits) (H : X.Completion fields)
    (reports : NativeReports X.assigned) (raw : Fin (teams*dim*digits) → Bool)
    (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (u : Fin teams)
local notation3 (prettyPrint := false) "canonical" => canonicalReports X.assigned H.core
local notation3 (prettyPrint := false) "S₀" => X.team canonical raw u
local notation3 (prettyPrint := false) "p₀" => (X.candidate canonical raw).1 u

/-- The operand ledger and shared low-address placement for a guarded
source at one team. The projected ledger is the one constructed from its
real selected rows, including choices whose later matrix entry vanishes. -/
structure Completion.Protected (X : UncheckedCandidate id gen n w teams dim digits)
    (H : X.Completion fields) (raw : Fin (teams*dim*digits) → Bool) (u : Fin teams)
    (l : SignedTaskArena.Layout) (A : StartupArena) : Prop where
  post : (H.input raw u).post = l.after
  retained : ∀ j<l.after.start, j≠((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val+35 →
    (H.input raw u).selected j=((X.candidate (canonicalReports X.assigned H.core) raw).1 u).2.val.2.2 j
  frame : ((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val = A.frame
  placement : A.next ≤ l.cube.header.header

/-- The branch selector retained the actual numbered team on any passing
candidate. The local call directory is read on this very execution. -/
theorem Completion.teamAt (l : SignedTaskArena.Layout) (A : StartupArena)
    (kept : H.Protected X raw u l A) :
    (((X.team reports raw u).finish ((X.candidate reports raw).1 u) (ok.2 u)).val.2.2
      ((X.team reports raw u).pub 0).val).val=u.val := by
  have eq := (((X.completed H).pass_iff reports raw).mp ok).1
  subst reports
  exact (S₀).teamOfFinishReceipt p₀ (ok.2 u) l A (H.input raw u) kept.post kept.retained kept.frame
    kept.placement ((X.joined canonical raw (X.candidate canonical raw).1).teamAt u)

end RoutingISA.Evaluator.UncheckedCandidate

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)
local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin
local notation "dim" => par+Fintype.card J

variable {axes box lanes selectors symbols n sites time link inner length : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena)
    (W : Wiring T sites time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)

/-- Physical chart inputs on the single selected lead-team execution. These
are local address and memory observations before subtotal verification. -/
structure ChosenReader.LeadPacketAt
    (S : PositiveTeam id gen n w) (p : S.Prefix) (row col : Fin bits → Bool) where
  /-- The complete extension of the installed reference packet. -/
  extension : Fin 81 → Word w
  /-- Address of the reference pin array. -/
  star : ℕ
  /-- The shared exterior words of the positive branch. -/
  exterior : Exterior T sites link → Bool
  /-- The actual destination and sources of the shared-header copy. -/
  frame : BroadcastFrame
  /-- Offset of the copied entry stripe in each literal. -/
  offset : ℕ
  /-- Number of advice bits available to the public copy. -/
  copied : ℕ
  /-- The full chronological header carried by the boot. -/
  header : List Bool
  boot : let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    BootHeaderState (W.processorFields 0 col exterior A.ibase A.hbase star) frame ⟨offset,copied,A.dense⟩
      packet S.pub header S.bank S.memory
  tape : (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row
  operand : S.pub 20=word w (l.entry w (Fintype.card query) (Fintype.card guess) reader.gates)
  stride : (W.pinLayout 0 A.ibase A.hbase star).stride<2^w
  extent : sites*(W.program.length+time)<2^w
  pins : bits ≤ sites*(W.program.length+time)
  loops : Pins.LoopFits w (W.pinLayout 0 A.ibase A.hbase star)
  separated : Pins.Separated (W.pinLayout 0 A.ibase A.hbase star)
  indexRoom : bits ≤ A.count
  packetRoom : (6+3*reader.gates+Fintype.card query)*w ≤ A.copied
  endRoom : l.endAddress w (Fintype.card query) (Fintype.card guess) reader.gates < 2^w
  kept : ReaderKept A (6+3*reader.gates+Fintype.card query) bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2

variable {reserve groups cap digits B : ℕ}
  {fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits}
  (X : UncheckedCandidate id gen n w (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : X.Completion fields)
  (reports : NativeReports X.assigned)
  (raw : Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool)
  (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
local notation3 (prettyPrint := false) "canonical" => canonicalReports X.assigned H.core
local notation3 (prettyPrint := false) "lead" => X.team canonical raw 0
local notation3 (prettyPrint := false) "chosen" => (X.candidate canonical raw).1 0

/-- On a physically accepted candidate the guarded source uniquely fixes
the report bits and shared substotals. The native reader at its actual
finishing memory therefore sees the decoded path's original total powers
and scalar multiplicities. -/
noncomputable def readerAtCompletedCandidate
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (row col : Fin bits → Bool) (tally : Tally (Fin (T+1)) (Fin par) J B)
    (protectedWords : H.Protected X raw 0 l A) (input : reader.LeadPacketAt l A W lead chosen row col)
    (columns : ∀ c, (∑ i,H.rows i c)=∑ i,DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) :
    ReaderImage reader (X.team reports raw 0).pub
      ((X.team reports raw 0).finish ((X.candidate reports raw).1 0) (ok.2 0)).val.2.2 row col
      tally.exponents (fun x => ∑ a : Fin (T+1),tally.counts a x) := by
  obtain ⟨eq,claim⟩ := ((X.completed H).pass_iff reports raw).mp ok
  subst reports
  let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
  let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits input.extension
  have len : packet.entry.length=6+3*reader.gates+Fintype.card query := payload_length ..
  exact readerImageOfReceipt reader lead chosen (ok.2 0) l A pdim gdim teamCount (fields.withSubtotals raw)
    H.rows (H.input raw 0) protectedWords.post protectedWords.retained input.extension W input.star input.exterior row col
    input.frame input.offset input.copied input.header tally input.boot input.tape input.operand protectedWords.frame
    input.stride input.extent input.pins input.loops input.separated protectedWords.placement input.indexRoom
    (len ▸ input.packetRoom) input.endRoom (len ▸ input.kept) claim H.rowFit H.sumFit columns

/-- Physical inputs belonging to the exact canonical inverse of the report
check. Each local ledger retains the low fields of the same selected
processor; the lead packet carries its own true pin choice and advice. -/
structure ChosenReader.CompletedPacket (X : UncheckedCandidate id gen n w (T+1)
    (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (H : X.Completion fields) (row col : Fin bits → Bool) where
  /-- The local post-call task allocation used by each returning team. -/
  layout : Fin (T+1) → SignedTaskArena.Layout
  /-- The length allocation holding each team’s startup operands and pins. -/
  arena : Fin (T+1) → StartupArena
  protectedWords : ∀ t, H.Protected X (PositiveFields.canonicalSubtotals digits H.rows) t (layout t) (arena t)
  parameters : (layout 0).p.parameters=par
  gadgets : Fintype.card J=(layout 0).p.report.gadgets
  teams : (layout 0).cube.teams=T+1
  /-- The live pin and field-reader copy on the canonical lead execution. -/
  leadPacket : let reports := canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals digits H.rows
    reader.LeadPacketAt (layout 0) (arena 0) W (X.team reports claim 0)
      ((X.candidate reports claim).1 0) row col

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedNativeCompletion
section
/-! # Actual assigned rows in the signed native finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance completionBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open TeamContraction.JointHeader DiagonalTallyCellReports

variable {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{u} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U)
    {reserve groups capacity : ℕ} {id : TableEntry cn cb ch cK cs → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen (k+1) (b.physical.word (k+1)) (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))
    (header : PositiveFields reserve cn groups capacity (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))

local notation3 (prettyPrint := false) "sourceRows" => nativeRow p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank ord scalar i u

variable
    (passing : ∀ t c, c ∈ X.assigned t → c.Passing (b.physical.word (k+1)) (k+1))
    (finish : ∀ raw t, let reports := canonicalReports X.assigned passing
      let S₀ := X.team reports raw t
      let a₀ := (X.candidate reports raw).1 t
      let mac := install gen (k+1) S₀.routines
      PositiveFields.FinishInput t (nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u) (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords)

include room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time occupied_le packed passing finish

/-- Complete the physical report and subtotal tests on an actual term of (11.2).
The row at each team counts the occurrences it received on this term. Both the
row and its all-team sum fit the machine word on the selected schedule. -/
noncomputable def nativeCompletion :
    X.Completion header := by
  have bounds := native_reader_bounds p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied occupied_le packed scalar 0
  have same : b.physical.tally (k+1) = b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  refine ⟨passing,sourceRows,finish,same.le,bounds.2.1,?_⟩
  exact same ▸ bounds.2.2.1

local notation3 (prettyPrint := false) "completedPath" => nativeCompletion p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small
  seedCap time ord i u occupied occupied_le packed scalar X header passing finish

/-- The all-team input of the residue-reader ledger equals the selected
original term's column at every numbered parameter and scalar position. -/
theorem nativeCompletion_totals (c : Fin (parameterCount (2*(k+1)) k s+U)) :
    (∑ t,(completedPath).rows t c) =
      ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c :=
  sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c

open TeamContraction.ProcessorSlots

omit finish in
/-- Select each true native operand receipt once. The very same dependent
return completes the guarded source and certifies the low-memory protection
that the reader later needs. The selected rows are precisely those of the
original numbered history. -/
theorem exists_nativeProtectedCompletion
    (layout : Fin (R+1) → SignedTaskArena.Layout) (arena : Fin (R+1) → StartupArena)
    (physical : ∀ raw t, let rr := canonicalReports X.assigned passing
      let S₀ := X.team rr raw t
      let a₀ := (X.candidate rr raw).1 t
      let mac := install gen (k+1) S₀.routines
      ∃ receipt : PositiveFields.FinishInput t sourceRows (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(S₀.pub 0).val+35 →
        receipt.selected j=a₀.2.val.2.2 j) ∧ (S₀.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header) :
    ∃ H : X.Completion header, H.rows=sourceRows ∧
      (∀ raw t, H.Protected X raw t (layout t) (arena t)) ∧
      ∀ c, (∑ t,H.rows t c) = ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c := by
  choose finish evidence using physical
  let H := nativeCompletion p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u
    occupied occupied_le packed scalar X header passing finish
  refine ⟨H,rfl,?_,?_⟩
  · intro raw t
    obtain ⟨base,kept,frame,place⟩ := evidence raw t
    exact ⟨base,kept,frame,place⟩
  · exact nativeCompletion_totals p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
      scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied
      occupied_le packed scalar X header passing finish

variable (reports : NativeReports X.assigned) (raw : Fin ((R+1)*(parameterCount (2*(k+1)) k s+U)*b.physical.tally (k+1)) → Bool)

/-- Across all report guesses and all shared words the native checks recover
the current owner counts of this particular original assignment. -/
theorem nativeCompletion_fields :
    positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw) ↔
      reports = canonicalReports X.assigned passing ∧ raw = PositiveFields.canonicalSubtotals (b.physical.tally (k+1)) sourceRows :=
  (X.completed completedPath).pass_iff reports raw

/-- The actual chosen returning suffix on any passing proposal writes the
integer sum from the original numbered term at its physical output address. -/
theorem nativeCompletion_word (pass : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (t : Fin (R+1)) (c : Fin (parameterCount (2*(k+1)) k s+U)) (j : ℕ) (hj : j<b.physical.word (k+1)) :
    let a := (X.candidate reports raw).1 t
    let out := ((X.team reports raw t).finish a (pass.2 t)).val.2.2
    out ((finish raw t).outputBase (header.withSubtotals raw)+(c.val*b.physical.word (k+1)+j)) =
      DiagonalResidueRAM.word (b.physical.word (k+1))
        (((∑ v, DiagonalTallyRAM.tallyRow (nativeTally p fit W position free count M bottom installed y hy pos hg
          packet cubePos bank ord scalar i u) v c).testBit j).toNat) := by
  have read := RoutingISA.Evaluator.UncheckedCandidate.Completion.finish_output X completedPath reports raw pass t c j hj
  exact read.trans (congrArg (fun z : ℕ => DiagonalResidueRAM.word (b.physical.word (k+1)) ((z.testBit j).toNat))
    (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGuardedReportTransport
section
/-! # Report passing and native finish receipts indexed by the received rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CompactMachine CellMacro.Generator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader DiagonalTallyCellReports
open BorderVNP.Cube
open scoped Classical BigOperators

/-- The common layout and typed cell lists identify every pre-call passing
proof with the corresponding proof for the assigned row. -/
theorem passing_of_same_rows {T n w : ℕ} {a b : Fin T → ReportLayout}
    {xs : ∀ t,List (AssignedCell (a t))} {ys : ∀ t,List (AssignedCell (b t))}
    (sameLayout : a=b) (sameRows : HEq xs ys)
    (pass : ∀ t c, c∈ys t → c.Passing w n) : ∀ t c, c∈xs t → c.Passing w n := by
  subst b
  obtain rfl := eq_of_heq sameRows
  exact pass

/-- The concrete prepared candidate installed these typed rows and their
report layout. Both identities are definitional on the genuine prepared
source, including the layout of each receiving team. -/
def UncheckedCandidate.UsesRows {axes box lanes selectors symbols n w teams dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) {chart : Fin teams → ReportLayout}
    (cells : ∀ u, List (AssignedCell (chart u))) : Prop :=
  X.layout=chart ∧ HEq X.assigned cells

/-- The actual selected-operand return for every subtotal proposal on one
given original assignment, including the preserved low memory and the
placement of the processor's startup arena. -/
def UncheckedCandidate.ReturnedFinish {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena) : Prop :=
  ∀ (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) raw t, let rr := canonicalReports X.assigned pass
    let team := X.team rr raw t
    let a := (X.candidate rr raw).1 t
    let mac := install gen n team.routines
    ∃ receipt : PositiveFields.FinishInput t rows width team.pub mac (cellBank team.pub mac a.2.val.2.1 a.2.val.2.2)
      a.2.val.2.2 (p.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(team.pub 0).val+35 →
        receipt.selected j=a.2.val.2.2 j) ∧ (team.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header


/-- Choose each actual selected-operand return once and retain its protected
low words together with the checked numerical row it reported. -/
theorem UncheckedCandidate.completeReturned {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena)
    (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) (received : X.ReturnedFinish p rows layout arena)
    (room : width ≤ w) (rowBounds : ∀ t c, rows t c < 2^width) (sumBounds : ∀ c, ∑ t,rows t c < 2^w) :
    ∃ H : X.Completion p, H.rows=rows ∧ ∀ raw t,H.Protected X raw t (layout t) (arena t) := by
  choose start evidence using received pass
  let H : X.Completion p := ⟨pass,rows,start,room,rowBounds,sumBounds⟩
  refine ⟨H,rfl,?_⟩
  intro raw t
  obtain ⟨post,retained,frame,place⟩ := evidence raw t
  exact ⟨post,retained,frame,place⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
