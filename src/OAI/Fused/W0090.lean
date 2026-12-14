-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0062
import OAI.Fused.W0074
import OAI.Fused.W0031
import OAI.Fused.W0068
import OAI.Fused.B0360
import OAI.Fused.W0071
import OAI.Computability.BorderVNP.PackedInheritedPlacementWork
import OAI.Computability.BorderVNP.PackedFinalCellObservationTail

-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceOwnedVisit
section
/-! # The owned scanner and actual constant installation at a decoded pinned assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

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


set_option maxHeartbeats 1600000 in
/-- The original chronological native returns reconstructed at a pinned
assignment contain the route selected by the exact exterior replay and
the complete owned scan selected by its physical selector. Every
report history above this same underlying scan has these same three stages. -/
theorem PreparationFrame.sourceEquiv_native_visits (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let z := F.replay fixed raw
    let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    (v.routing.val,v.constants.val,v.owned.val) = ((z.2 u).val,((B raw).constants u).val,(physical u).val) := by
  intro full raw z physical v
  apply visits_rebuilt_observation id (F.schedule z.1 u) (F.empty z.1 u) (z.2 u) ((B raw).constants u) (physical u)

private theorem ownedHistory_eq_by_values
    {p p' : Fin (R+1) → Arg → Word w} {mac₀ mac₁ : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {m m' : Fin (R+1) → Memory w}
    (v : OwnedRuns ar p mac₀ b m) (z : OwnedRuns ar p' mac₁ b' m')
    (pubs : p=p') (macros : mac₀=mac₁) (registers : b=b') (memories : m=m')
    (runs : ∀ u, (v u).val=(z u).val) :
    ownedHistory ar p mac₀ b m v = ownedHistory ar p' mac₁ b' m' z := by
  subst p'; subst mac₁; subst b'; subst m'
  exact congrArg (ownedHistory ar p mac₀ b m) (funext fun u => Subtype.ext (runs u))

set_option maxHeartbeats 1250000 in
/-- All public arguments, initial banks, full chronological words and output
banks in the original decoded family equal those on the genuine scanner
receipt for its declared routed assignment. -/
theorem PreparationFrame.sourceEquiv_owned_history (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let z := F.replay fixed raw
    let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
    let v := fun u => (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ownedHistory ar (pub full.1) (mac full.1) (fun u => (v u).constants.val.2.1) (fun u => (v u).constants.val.2.2)
        (fun u => (v u).owned) =
      ownedHistory ar (pub z.1) (mac z.1) (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2)
        physical := by
  intro full raw z physical v
  have ext : full.1=z.1 := Subtype.ext rfl
  have seen := F.sourceEquiv_native_visits fixed S B agree q reports
  have result (u : Fin (R+1)) : (v u).constants.val=((B raw).constants u).val ∧ (v u).owned.val=(physical u).val :=
    Prod.mk.inj (Prod.mk.inj (seen u)).2
  exact ownedHistory_eq_by_values (ar:=ar) (fun u => (v u).owned) physical (congrArg pub ext) (congrArg mac ext)
    (funext fun u => congrArg (fun x => x.2.1) (result u).1)
    (funext fun u => congrArg (fun x => x.2.2) (result u).1) (fun u => (result u).2)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrameSourceOwnedAt
section
/-! # The public arguments and complete ownership return of a prepared source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (builders : F.Builders fixed id owners) (agree : F.SourceAgreement fixed S builders)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val)

/-- The decoded source provides its own public words and ownership return.
The trace, register bank and RAM come from splitting its original native
preparation on the actual source exterior. -/
noncomputable def PreparationFrame.sourceOwnedAt (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
  let original := (F.sourceEquiv fixed S builders agree).symm ⟨q,reports⟩
  let v := (visitsEquiv id (pub original.1 u) (mac original.1 u) (reg original.1 u)
    (mem original.1 u)).symm (original.2 u)
  (pub original.1 u,v.owned.val)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalUniformSourceOwnedAt
section
/-! # Reindexing the actual issued ownership state at the common frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {Φ : Type} (atFrame : Φ → SourceReports ar owners) {physical uniform : Φ}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem) (builders : F.Builders fixed id owners)

/-- The native ownership register bank, trace and memory are the same after
the installed frame coordinates are replaced by their common value. The cast
carries the original report proposal and the selected padded route. -/
theorem PreparationFrame.sourceOwnedAt_onUniform (alignment : physical=uniform)
    (agree : F.SourceAgreement fixed (atFrame physical) builders)
    (q : {v : Declared ar owners decl // (atFrame physical).pins v.val})
    (reports : (atFrame physical).actual q.val.val) (u : Fin (R+1)) :
    let canonical := (congrArg (fun f => F.SourceAgreement fixed (atFrame f) builders) alignment).mp agree
    let padded : {v : Declared ar owners decl // (atFrame uniform).pins v.val} :=
      ⟨q.val,(congrArg (fun f => (atFrame f).pins q.val.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (atFrame f).actual q.val.val) alignment) reports
    F.sourceOwnedAt fixed (atFrame physical) builders agree q reports u =
      F.sourceOwnedAt fixed (atFrame uniform) builders canonical padded tape u := by
  cases alignment
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceOwnedReceipt
section
/-! # Identifying the physically recovered ownership receipt at the exact source route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

open VPVNP.BurstRAM BorderVNP.Cube Physical Scatter Scatter.Assignment TeamContraction
open private native_injective from OAI.Fused.B0380x0

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (B : DeliveredBuilder ar owners decl raw id pub mac reg mem)
    (z : OwnedRuns ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2))
    {group : Fin ar.header.d → Fin (R+1)}

local notation3 (prettyPrint := false) "family" => ownedHistory ar pub mac (fun u => (B.constants u).val.2.1)
  (fun u => (B.constants u).val.2.2) z

/-- Every physical recovery of the native ownership pass has the very selector,
common traffic and private choices returned by its builder. The proof uses
injectivity of the full routed encoding, including each team's ordered tape. -/
theorem observedReceipt (any : ∃ v, ObservedOwned ar decl group family owners raw v) :
    ObservedOwned ar decl group family owners raw (B.owned z).val := by
  obtain ⟨v,obs⟩ := any
  have native := (Routed.realizes_iff owners Fin.valEmbedding ((family).layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) v _).mp obs.observed
  have same : v=(B.owned z).val := native_injective owners (native.trans (B.observes z).symm)
  exact same ▸ obs

end RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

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


/-- On the exact original prepared registers, the physical recovery witness
returned by the trace scanner belongs to the decoded route. No separate
identification or uniqueness premise on decoded selectors is required. -/
theorem PreparationFrame.sourceEquiv_owned_receipt (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let v := fun u => (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    let reached := ownedHistory ar (pub full.1) (mac full.1) (fun u => (v u).constants.val.2.1)
      (fun u => (v u).constants.val.2.2) (fun u => (v u).owned)
    (∃ v, ObservedOwned ar decl F.group reached owners raw.val v) →
      ObservedOwned ar decl F.group reached owners raw.val q.val.val := by
  intro full raw v reached
  let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
  have restored := F.sourceEquiv_owned_history fixed S B agree q reports
  change reached = _ at restored
  rw [restored]
  intro any
  have seen := (B raw).observedReceipt physical any
  simp only [physical,Equiv.apply_symm_apply] at seen
  exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportFrame
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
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

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


/-- The physical source inverse reconstructs its local preparation by
passing each chosen report to its own physical assignment on the same pinned packet. -/
theorem PreparationFrame.sourceEquiv_return_reports (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let pin : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
    let input := (F.returnEquiv fixed id owners B).symm ⟨pin,fun t =>
      (agree.cells raw checked t).equiv.symm (reports t)⟩
    full=input := by
  intro full raw a checked pin input
  apply congrArg (F.returnEquiv fixed id owners B).symm
  rfl

/-- The remainder of the native computation at the exact state of the
shared router replay. Both cuts use this same dependent family. -/
abbrev PreparationFrame.RoutedInputs (raw : SharedWords ar decl) :=
  let z := F.replay fixed raw
  (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
    (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2

/-- All reports on one physically compatible assignment of the shared words. -/
abbrev PreparationFrame.LocalSelections (raw : SharedWords ar decl) :=
  Σ c : Subtype (B raw).pins, (u : Fin (R+1)) → ReportAssignments ((B raw).localRows c u).cells

/-- The joint equivalence at the routing cut, before the per-team scalar
constants, owned scans, report traversals and typed argument calls. -/
noncomputable def PreparationFrame.preparedRawEquiv :
    (Σ x : HeaderExterior L header, (u : Fin (R+1)) → Returns
      (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
        (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)))
      (pub x u) (mac x u) (reg x u) (mem x u)) ≃
    Σ raw : SharedWords ar decl, F.RoutedInputs (id:=id) fixed raw :=
  exteriorPreparedEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows decl fixed header
    F.length id pub mac reg mem F.schedule F.empty F.initialized F.copies F.emitted F.fitted F.records F.count
    F.dataCount F.room F.frame

/-- The remaining joint input returns after the physical router replay. -/
noncomputable def PreparationFrame.reportInputEquiv (raw : SharedWords ar decl) :
    F.RoutedInputs (id:=id) fixed raw ≃ F.LocalSelections fixed B raw :=
  let z := F.replay fixed raw
  nativeOwnedReportEquiv ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1)
    (fun u => (z.2 u).val.2.2) (B raw).constants (B raw).owned (B raw).pins (B raw).controlsAt
    (B raw).paths (B raw).localRows

/-- Separate the routing, local report and global indexing equivalences
before using any concrete RAM return as their argument. -/
theorem PreparationFrame.returnEquiv_decomposition :
    let pins := fun raw => (B raw).pins
    let rows := jointRowReportsEquiv ar owners decl pins (fun raw q u => ((B raw).localRows q u).layout)
      (fun raw q u => ((B raw).localRows q u).cells)
    F.returnEquiv fixed id owners B = (F.preparedRawEquiv (id:=id) fixed).trans
      ((Equiv.sigmaCongrRight (fun raw => F.reportInputEquiv fixed B raw)).trans rows) := by
  unfold PreparationFrame.returnEquiv nativePreparedReportEquiv PreparationFrame.preparedRawEquiv
    PreparationFrame.reportInputEquiv
  rfl

/-- The simulator's original schedule and routed return are concatenated
with precisely the selected post-routing continuation on each team. -/
theorem PreparationFrame.preparedRawEquiv_rebuilt (raw : SharedWords ar decl)
    (inputs : let z := F.replay fixed raw
      (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
        (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2) :
    let z := F.replay fixed raw
    (F.preparedRawEquiv (id:=id) fixed).symm ⟨raw,inputs⟩ =
      ⟨z.1,fun u => (fixedScheduleEquiv id (F.schedule z.1 u) (F.empty z.1 u)) ⟨z.2 u,inputs u⟩⟩ := by
  unfold PreparationFrame.preparedRawEquiv exteriorPreparedEquiv
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportReconstruction
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Chronological rows of the physical source inverse -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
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

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


private theorem orderedInverse {I X Y : Type*} {V W : I → Type*} (all : X ≃ Y) (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (sort : Sigma W ≃ Y)
    (decomposed : all=start.trans ((Equiv.sigmaCongrRight localEquiv).trans sort)) (y : Y) (i : I) (w : W i)
    (picked : sort.symm y=⟨i,w⟩) :
    all.symm y=start.symm ⟨i,(localEquiv i).symm w⟩ := by
  subst all
  exact congrArg (fun pair => start.symm ((Equiv.sigmaCongrRight localEquiv).symm pair)) picked

local notation3 (prettyPrint := false) "reportPins" => fun raw : SharedWords ar decl => (B raw).pins
local notation3 (prettyPrint := false) "assignedCharts" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).layout
local notation3 (prettyPrint := false) "assignedCells" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).cells
local notation3 (prettyPrint := false) "allSorted" => jointRowReportsEquiv ar owners decl reportPins assignedCharts assignedCells
local notation3 (prettyPrint := false) "inputsOf(" p ")" => (pinnedMatchingEquiv ar owners decl reportPins).symm p

/-- Taking the inverse at the declared row cut recovers the unique native
word table together with its selected owned and local returns. -/
theorem PreparationFrame.returnEquiv_input (pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins))
    (rs : let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
      (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells) :
    let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
    (F.returnEquiv fixed id owners B).symm ⟨pn,rs⟩ =
      (F.preparedRawEquiv (id:=id) fixed).symm ⟨x.1,(F.reportInputEquiv fixed B x.1).symm ⟨x.2,rs⟩⟩ := by
  have shapeProof := F.returnEquiv_decomposition fixed B
  have sorted := jointRowReportsEquiv_rebuilt ar owners decl reportPins assignedCharts assignedCells pn rs
  with_reducible_and_instances
    have actual := orderedInverse (V:=F.RoutedInputs (id:=id) fixed) (W:=F.LocalSelections fixed B)
      (F.returnEquiv fixed id owners B) (F.preparedRawEquiv (id:=id) fixed) (fun raw => F.reportInputEquiv fixed B raw)
      allSorted shapeProof ⟨pn,rs⟩ (inputsOf(pn)).1 ⟨(inputsOf(pn)).2,rs⟩ sorted
  dsimp only at actual ⊢
  with_reducible_and_instances exact actual

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceChosenReturn
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The routed physical return selected by a particular joint report proposal -/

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

set_option maxHeartbeats 550000
set_option maxRecDepth 6500

local notation3 (prettyPrint := false) "chosenAt(" packet "," ok ")" =>
  (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm ⟨(packet).val,ok⟩

private theorem changeInputIndex {I X : Type*} {V W : I → Type*} (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (i j : I) (a : W i) (b : W j) (h : Sigma.mk i a=Sigma.mk j b) :
    start.symm ⟨i,(localEquiv i).symm a⟩=start.symm ⟨j,(localEquiv j).symm b⟩ :=
  congrArg (fun packet : Sigma W => start.symm ⟨packet.1,(localEquiv packet.1).symm packet.2⟩) h

/-- A declared proposal reconstructs the particular shipped router and the
matching owned/local input continuation for every team. The equality retains
the whole source run, including its registers and memory. -/
theorem PreparationFrame.sourceEquiv_chosen_return (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
    let z := F.replay fixed raw
    let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
    (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩ =
      ⟨z.1,fun t => (fixedScheduleEquiv id (F.schedule z.1 t) (F.empty z.1 t)) ⟨z.2 t,inputs t⟩⟩ := by
  intro raw a checked rs z inputs
  let pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
  have s0 := F.sourceEquiv_return_reports fixed S B agree q reports
  have s1 := F.returnEquiv_input fixed B pn rs
  have s2 := F.preparedRawEquiv_rebuilt (id:=id) fixed raw inputs
  dsimp only [pn,rs,inputs,raw,a,checked] at s0 s1 s2
  with_reducible_and_instances have firstTwo := s0.trans s1
  let named := (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm pn
  let original : Σ word, F.LocalSelections fixed B word := ⟨named.1,named.2,rs⟩
  let current : Σ word, F.LocalSelections fixed B word := ⟨raw,checked,rs⟩
  have name_eq : original=current := by rfl
  let leftData : F.LocalSelections fixed B (chosenAt(q,checked.property)).1 := ⟨(chosenAt(q,checked.property)).2,rs⟩
  have state_eq := changeInputIndex (V:=fun word => F.RoutedInputs (id:=id) fixed word)
      (W:=fun word => F.LocalSelections fixed B word) (F.preparedRawEquiv (id:=id) fixed)
      (fun word => F.reportInputEquiv fixed B word) (chosenAt(q,checked.property)).1 raw leftData ⟨checked,rs⟩ name_eq
  dsimp only [leftData,pn,rs,raw,a,checked] at state_eq
  with_reducible_and_instances have currentState := firstTwo.trans state_eq
  with_reducible_and_instances have fullEq := currentState.trans s2
  dsimp only [z,inputs,rs,checked,a,raw]
  with_reducible_and_instances exact fullEq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportVisit
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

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

set_option maxHeartbeats 420000
set_option maxRecDepth 6500

/-- For arbitrary report guesses the actual source equivalence returns that
same report on the previously reconstructed control state and then runs the
typed argument program on its particular output. No equality of field values
or validity test of the private cells is used. -/
theorem PreparationFrame.sourceEquiv_report_visits (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let ctl := (((B raw).paths a).returns.mpr checked.property).some u
    let data := (B raw).localRows checked u
    let bits := ((agree.cells raw checked u).equiv).symm (reports u)
    let report := assignedReportReturnEquiv (data.seed ctl) (mac full.1 u) ctl.val.2.1 bits
    let args := (arguments_returns (data.argumentsFit ctl bits)).some
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,report.val,args.val) := by
  intro full raw a checked ctl data bits report args v
  let physical := (B raw).owned.symm a
  let z := F.replay fixed raw
  let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
  let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
  have fullEq := F.sourceEquiv_chosen_return fixed S B agree q reports
  have last := nativeOwnedReportEquiv_rebuilt ar owners decl raw.val id (pub z.1) (mac z.1)
    (fun t => (z.2 t).val.2.1) (fun t => (z.2 t).val.2.2) (B raw).constants (B raw).owned (B raw).pins
    (B raw).controlsAt (B raw).paths (B raw).localRows checked rs u
  let tail := (fittedReportTailEquiv ctl (data.seed ctl) (data.argumentsFit ctl)).symm bits
  have localInput : inputs u=(inputCut id (pub z.1 u) (mac z.1 u) ((B raw).constants u)).symm
      ⟨physical u,tail⟩ := last
  with_reducible_and_instances
    have assembled := returned_report_visits id pub mac reg mem z.1 (F.schedule z.1) (F.empty z.1)
      z.2 inputs full fullEq u ((B raw).constants u) (physical u) ctl data bits localInput
  dsimp only [v,report,args]
  with_reducible_and_instances exact assembled

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBroadcastOwnerReceipt
section
/-! # The chronological owner receipt on the inverse complete broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source

local notation "AllPreps" => Σ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c

/-- The route, installed constants, and owned return in one restored physical preparation. -/
noncomputable def broadcastVisitWords (full : AllPreps) (u : Fin (R+1)) :=
  let v := (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u) (reg full.1 full.2.1 u)
    (mem full.1 full.2.1 u)).symm (full.2.2 u)
  (v.routing.val, v.constants.val, v.owned.val)

/-- Joint scanner events in the seven real preparations associated to this broadcast. -/
noncomputable def broadcastOwnedHistory (full : AllPreps) :=
  let v := fun u => (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u)
    (reg full.1 full.2.1 u) (mem full.1 full.2.1 u)).symm (full.2.2 u)
  ownedHistory ar (pub full.1 full.2.1) (mac full.1 full.2.1) (fun u => (v u).constants.val.2.1)
    (fun u => (v u).constants.val.2.2) (fun u => (v u).owned)

section
variable (c : RawBroadcast ar)
    (F : PreparationFrame G (L c) ar (decodedBroadcast ar c) (header c) pin (pub c) (mac c) (reg c) (mem c))
    (B : F.Builders fixed id owners) (agreement : F.SourceAgreement fixed S B)
    (dcl : {v : Declared ar owners (decodedBroadcast ar c) // S.pins v.val}) (rows : S.actual dcl.val.val)

private theorem source_broadcast_visits (u : Fin (R+1)) :
    let z := F.replay fixed (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    let b := B (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    broadcastVisitWords ar id L header pub mac reg mem
        ⟨c,(F.sourceEquiv fixed S B agreement).symm ⟨dcl,rows⟩⟩ u =
      ((z.2 u).val,(b.constants u).val,(b.owned.symm ⟨dcl.val.val,dcl.val.property,rfl⟩ u).val) :=
  F.sourceEquiv_native_visits fixed S B agreement dcl rows u

private theorem source_broadcast_owned :
    let z := F.replay fixed (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    let b := B (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    broadcastOwnedHistory ar id L header pub mac reg mem
        ⟨c,(F.sourceEquiv fixed S B agreement).symm ⟨dcl,rows⟩⟩ =
      ownedHistory ar (pub c z.1) (mac c z.1) (fun u => (b.constants u).val.2.1)
        (fun u => (b.constants u).val.2.2) (b.owned.symm ⟨dcl.val.val,dcl.val.property,rfl⟩) :=
  F.sourceEquiv_owned_history fixed S B agreement dcl rows

end

/-- The inverse of the physical cube-header quotient returns the exact
routed wires, constant installation, and complete owned trace at every
team. These reads precede the subsequent independent report guesses. -/
theorem allBroadcastPreparedEquiv_nativeVisits
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val)
    (u : Fin (R+1)) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let physical := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    broadcastVisitWords ar id L header pub mac reg mem ((joint).symm ⟨q,reports⟩) u =
      ((z.2 u).val,(B.constants u).val,(physical u).val) := by
  intro c f raw z B physical
  have step := congrArg (fun e => broadcastVisitWords ar id L header pub mac reg mem e u) (allBroadcastPreparedEquiv_restored
    G ar owners id S L fixed header pin pub mac reg mem allowed checked honest frames builders source q reports)
  refine step.trans ?_
  have observed := source_broadcast_visits G ar owners id S L fixed header pin pub mac reg mem c.val f
    (builders c (honest q.val)) (source c (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports u
  with_reducible exact observed

/-- The full original ownership history at this returned broadcast can be used
directly wherever the delivered physical scanner receipt is required. -/
theorem allBroadcastPreparedEquiv_ownedHistory
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let physical := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    broadcastOwnedHistory ar id L header pub mac reg mem ((joint).symm ⟨q,reports⟩) =
      ownedHistory ar (pub c.val z.1) (mac c.val z.1) (fun u => (B.constants u).val.2.1)
        (fun u => (B.constants u).val.2.2) physical := by
  intro c f raw z B physical
  have step := congrArg (broadcastOwnedHistory ar id L header pub mac reg mem) (allBroadcastPreparedEquiv_restored
    G ar owners id S L fixed header pin pub mac reg mem allowed checked honest frames builders source q reports)
  refine step.trans ?_
  have observed := source_broadcast_owned G ar owners id S L fixed header pin pub mac reg mem c.val f
    (builders c (honest q.val)) (source c (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports
  with_reducible exact observed

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalRetainedBottom
section
/-! # Recovering bottom wire choices from the actual installed private banks

Each original site has a unique final host. Its intrinsic private bank is the
row-major array of completed original copies. All inherited cut and subdivision
records append forced work, and final cell placement appends the current incident
words. The decoder reads the original prefix in the true installed cell slab.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open scoped Classical

variable {D m np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : Site.Programs N)
    {J : Type*} (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)

/-- Work and incidence width physically allocated for a whole host program. -/
abbrev placedSize (state : Site.Programs N) (v : N.Site) := (state v).program.size

/-- Each original copy starts at its old offset in the actual final site, even
after its private program has retained several subdivisions and crossing epochs. -/
def retainedLocation (j : J) : BottomLocation N (placedSize N state) (slabs j) (mult j) where
  site := host j
  offset := 0
  fits := (Nat.zero_add _).le.trans ((birthWidth j).symm.le.trans
    ((state (host j)).retention.work_le.trans (Nat.le_add_right ..)))

/-- All non-private fields in a completed one-copy bottom slab. -/
abbrev BottomFields (s : Slab) := (Fin s.supplied → Bool) × (Fin s.incoming → Bool) × (Fin s.used → Bool)

/-- The complete work tape at a retained original site at its birth. -/
def originalWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (j : J) (k : Fin (state (host j)).birth.work) : Bool :=
  let coord := finProdFinEquiv.symm (Fin.cast (birthWidth j) k)
  let f := data j coord.1
  (slabs j).complete (z j coord.1) f.1 f.2.1 f.2.2 coord.2

/-- The intrinsic work of a site, using the actual bottom copy contents exactly
when this is the retained host of an original input. -/
noncomputable def sourceWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (v : N.Site) : Fin (state v).birth.work → Bool := by
  by_cases hv : ∃ j, host j = v
  · let j := hv.choose
    exact (hv.choose_spec ▸ originalWork N state host slabs mult birthWidth z data j)
  · exact other v

/-- Host injectivity retrieves the prescribed original copy at its own birth address. -/
theorem sourceWork_at (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (j : J) :
    sourceWork N state host slabs mult birthWidth z data other (host j) =
      originalWork N state host slabs mult birthWidth z data j := by
  have hx : ∃ k, host k = host j := ⟨j,rfl⟩
  have agree (k : J) (e : host k = host j) :
      (e ▸ originalWork N state host slabs mult birthWidth z data k) =
        originalWork N state host slabs mult birthWidth z data j := by
    obtain rfl := host.injective e
    rfl
  unfold sourceWork
  rw [dite_eq_left hx]
  exact agree _ hx.choose_spec

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

variable (supply : Routed (b := b) (s := s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (fields : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ v : N.Site, Fin (state v).birth.work → Bool)

/-- The actual installed incidence data and the uniquely extended intrinsic work
at each site, as addressed by the physical cell's site-word map. -/
noncomputable def retainedExpected (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners) : Expected N cell (placedSize N state) := fun c g =>
  let input := fun v : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast (state v.val).size
  let work := fun v : {v : N.Site // cell v=c} => (state v.val).retention.complete (input v)
    (sourceWork N state host slabs mult birthWidth z (fields z q c g) (other z q c g) v.val)
  siteWords N cell c siteID (placedSize N state)
    (Placement.install N cell c siteID edgeID portID (fun v => (state v).program) (fun v => (state v).size)
      g (supply q c) work)

omit [DecidableEq Cell] in
/-- The particular retained original lane contains the complete designated data of its
birth copy, including the actual fine guessed and supplied bits and the report lanes. -/
theorem retainedExpected_lane (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners)
    (j : J) (i : Fin (mult j)) (g : Fin (guessedSize N cell (cell (host j))) → Bool)
    (k : Fin (slabs j).stride) :
    let f := fields z q (cell (host j)) g j i
    retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
      z q (cell (host j)) g ⟨host j,rfl⟩ (BottomLocation.lane N (placedSize N state)
        (retainedLocation N state host slabs mult birthWidth j) i k) =
      (slabs j).complete (z j i) f.1 f.2.1 f.2.2 k := by
  let c := cell (host j)
  let data := fields z q c g
  let v : {v : N.Site // cell v=c} := ⟨host j,rfl⟩
  let input := fun u : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state u.val).size
  let work := fun u : {v : N.Site // cell v=c} => (state u.val).retention.complete (input u)
    (sourceWork N state host slabs mult birthWidth z data (other z q c g) u.val)
  let lane := Fin.cast (birthWidth j).symm (finProdFinEquiv (i,k))
  let here := state (host j)
  have native := Placement.read_install N cell c siteID edgeID portID (fun u => (state u).program)
    (fun u => (state u).size) g (supply q c) work v
  have atLane := congrFun native ((lane.castLE here.retention.work_le).castAdd here.program.incoming)
  have named : BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k =
      (lane.castLE here.retention.work_le).castAdd here.program.incoming := by
    apply Fin.ext
    simp [BottomLocation.lane,retainedLocation,lane]
  change retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
    z q c g v (BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k) = _
  rw [named]
  refine atLane.trans ((Fin.append_left (work v) (input v) _).trans ?_)
  rw [show work v _ = _ from here.retention.complete_prefix (input v) _ lane]
  change sourceWork N state host slabs mult birthWidth z data (other z q c g) (host j) lane = _
  rw [sourceWork_at]
  simp only [originalWork,lane,Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply]
  rfl

omit [DecidableEq Cell] in
/-- The true installed expected banks have the precise bottom-copy images consumed by
the native wire decoder. -/
theorem retainedBottomImages :
    BottomImages N cell (placedSize N state) owners slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j)
      (retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other) := by
  intro z q j i g
  let f := fields z q (cell (host j)) g j i
  exact ⟨f.1,f.2.1,f.2.2,retainedExpected_lane N cell siteID edgeID portID state host slabs mult birthWidth owners
    supply fields other z q j i g⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellRetainedGuard
section
/-! # A placed guard recovers the birth work and the true incident words

The actual sparse row group contains the terminal site's translated records
and the final cable and port ties. At a fixed cell bank, its checked observations
recover the original site's work and every forced retained and incident lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical
open private site_checked from OAI.Computability.BorderVNP.PackedFinalCellObservationTail

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') {Cell : Type} (cell : N.Site → Cell) (c : Cell)
variable (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
variable (state : Site.Programs N)
private abbrev prog := fun v : N.Site => (state v).program
private abbrev sizes := fun v : N.Site => (state v).program.size

/-- A site's successful placed rows are equivalent to one birth work vector,
with the same observation list, whose forced extension and true local input
exactly occupy this site's slice of the original guessed cell bank. -/
theorem checked_site_birth_iff (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (sizes N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (merged : List (List Factor)) (base : N.Site → ℕ) (v : {v : N.Site // cell v=c})
    (loc : (state v.val).birth.Local) (schema : (state v.val).program.Schema)
    (span : base v.val+(state v.val).program.boxes.length ≤ merged.length)
    (get : ∀ j < (state v.val).program.boxes.length, merged.getD (base v.val+j) [] = (state v.val).program.boxes.getD j [])
    (relative : (state v.val).program.RelativeBoxes) (os : List (Bool × Option ℕ)) :
    let L := state v.val
    let inputs := canonical N cell c edgeID portID v g x ∘ Fin.cast L.size
    let z := siteWords N cell c siteID (sizes N state) a v
    let dir := (⟨merged,siteRows N cell c siteID edgeID portID (prog N state) base v,[]⟩ : Directory)
    dir.guardedObservations (lookup (bank N cell c (sizes N state) g a x)) = some os ↔
      ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some os ∧
        z = Fin.append (L.retention.complete inputs orig) inputs := by
  intro L inputs z dir
  let program := prog N state
  let s := L.program
  let mem := lookup (bank N cell c (sizes N state) g a x)
  let shift := siteBase N cell c siteID (sizes N state) v
  let work : Fin s.work → Bool := fun j => z (Fin.castAdd s.incoming j)
  have tiesSpec : (∀ r ∈ ties N cell c siteID edgeID portID program v, r.Valid merged mem) ↔ z = Fin.append work inputs := by
    have both := ties_valid N cell c siteID edgeID portID program v L.size g a x merged
    constructor
    · intro all
      have same := both.mp all
      funext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · exact (Fin.append_left work inputs k).symm
      · rw [Fin.append_right]
        exact congrFun same (Fin.cast L.size k)
    · intro eq
      apply both.mpr
      funext j
      change z (Fin.natAdd s.work (Fin.cast L.size.symm j)) = _
      rw [eq,Fin.append_right]
      simp [inputs]
  have result (placed : z=Fin.append work inputs) :
      s.placedObserve merged shift (base v.val) mem = s.observe (bits work inputs) := by
    rw [s.placed_observe merged shift (base v.val) (fun r hr => (schema r hr).1) span get (relative.reachable shift)]
    apply L.retention.locality loc
    intro j hj
    change j < s.work+L.program.incoming at hj
    rw [bits,dite_eq_left hj]
    exact (site_at N cell c (sizes N state) siteID g a x v ⟨j,hj⟩).trans (congrFun placed ⟨j,hj⟩)
  change (⟨merged,siteRows N cell c siteID edgeID portID program base v,[]⟩ : Directory).guardedObservations mem = _ ↔ _
  rw [site_checked]
  by_cases hz : z=Fin.append work inputs
  · rw [ite_eq_left (tiesSpec.mpr hz)]
    change s.placedObserve merged shift (base v.val) mem = some os ↔ _
    rw [result hz,L.retention.observe_iff loc]
    constructor
    · rintro ⟨orig,birth,complete⟩
      exact ⟨orig,birth,complete ▸ hz⟩
    · rintro ⟨orig,birth,complete⟩
      refine ⟨orig,birth,funext fun j => ?_⟩
      exact (Fin.append_left _ _ j).symm.trans (congrFun complete (Fin.castAdd _ j)).symm
  · rw [ite_eq_right (mt tiesSpec.mp hz)]
    constructor
    · intro bad; cases bad
    · rintro ⟨orig,_,complete⟩
      apply hz.elim
      have eq : work = L.retention.complete inputs orig := funext fun j =>
        (congrFun complete (Fin.castAdd _ j)).trans (Fin.append_left _ _ j)
      exact eq.symm ▸ complete

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end
