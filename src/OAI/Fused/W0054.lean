-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0031
import OAI.Fused.W0029
import OAI.Fused.W0018a
import OAI.Fused.W0037
import OAI.Fused.W0014b

-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepOwned
section
/-! # The owned-group fiber on its actual common row words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open TeamContraction TeamRows Padding.Banks
open private owned_native from OAI.Fused.W0008

variable {w R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

set_option quotPrecheck false in
local notation "Layout" => fun u : Fin (R+1) => ar.scanner (readings (pub u) 0) u.val decl.1.val ar.rowSelectorBits

/-- Actual owned-group histories starting after the cube constants have been installed. -/
abbrev OwnedRuns := ∀ u : Fin (R+1), Evaluator.Returns (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
  (pub u) (mac u) (bank u) (mem u)

/-- The joint scan, its physical bank outputs, and each team's original chronological trace. -/
def ownedHistory (z : OwnedRuns ar pub mac bank mem) : TeamRows.Returns (Fin (R+1)) ar w :=
  ⟨pub,mac,bank,mem,fun u => (z u).val.1,fun u => (z u).val.2.1,fun u => (z u).val.2.2,fun u => (z u).property⟩

/-- The two public parts of the encoding of an owned routed cube assignment. -/
abbrev Matching := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  (Routed.encode owners q).declaration=decl ∧ (Routed.encode owners q).shared=raw}

/-- True operand and arena conditions at the local scan entry, evaluated on
the specific complete assignment whose owned execution is being replayed. -/
def ownedFit (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop :=
  ∀ u : Fin (R+1), PhysicalSetup (l := Layout u)
    (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1) ar.powerBase ar.vertexBase
    ar.publicBase (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 (pub u) (mem u)

/-- On real physical input words, replay an assignment by its exact dispatcher tape.
The verified native computation constructs all the per-cell and vertex views. -/
theorem replay_owned (q : Matching ar owners decl raw) (ready : ownedFit ar owners decl pub mem q.val) :
    ∃ z : OwnedRuns ar pub mac bank mem, (ownedHistory ar pub mac bank mem z).observed ar decl raw = Routed.encode owners q.val := by
  have run (u : Fin (R+1)) := ownedGroups_physical_run (ready u) (mac u) (bank u)
  choose ev st m path tr _cost _image using run
  let z : OwnedRuns ar pub mac bank mem := fun u => ⟨(ev u,st u,m u),path u⟩
  refine ⟨z,Routed.Words.ext q.property.1.symm q.property.2.symm ?_⟩
  rw [Routed.encode_tapes owners Fin.valEmbedding Layout (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl)]
  funext u
  exact (tr u).2.1

/-- Every genuine owned-family return reads the private callback tapes of its
unique routed assignment. Conversely the installed physical operands run the
actual scanner once for every compatible assignment. -/
noncomputable def ownedEquiv
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val) :
    OwnedRuns ar pub mac bank mem ≃ Matching ar owners decl raw := by
  let F := ownedHistory ar pub mac bank mem
  let chosen (z : OwnedRuns ar pub mac bank mem) := (recover z).choose
  have encoded (z : OwnedRuns ar pub mac bank mem) : Routed.encode owners (chosen z) = (F z).observed ar decl raw :=
    (Routed.realizes_iff owners Fin.valEmbedding ((F z).layout ar Fin.valEmbedding decl)
      (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed
  let assign (z : OwnedRuns ar pub mac bank mem) : Matching ar owners decl raw :=
    ⟨chosen z,congrArg Routed.Words.declaration (encoded z),congrArg Routed.Words.shared (encoded z)⟩
  refine Equiv.ofBijective assign ⟨?_,?_⟩
  · intro x y eq
    have e : chosen x = chosen y := congrArg Subtype.val eq
    have obs := (encoded x).symm.trans ((congrArg (Routed.encode owners) e).trans (encoded y))
    funext u
    have tape := congrArg (fun z => z.tapes u) obs
    obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns ((TeamRows.ownedGroups ..).program_tag_native (owned_native ..))
      (x u).property (y u).property (tail := []) (tail' := []) (congrArg (· ++ []) tape)
    exact Subtype.ext (Prod.ext he (Prod.ext hr hm))
  · intro q
    obtain ⟨z,obs⟩ := replay_owned ar owners decl raw pub mac bank mem q (ready q)
    have eq := (encoded z).trans obs
    have inj : Function.Injective (Routed.encode (b := ar.b) (s := ar.s) owners) := by
      intro x y he
      exact (Routed.wordsEquiv owners ar.b ar.s).injective (Subtype.ext he)
    exact ⟨z,Subtype.ext (inj eq)⟩

/-- The native tape, routed row words, physical end banks, real word-level
completion and cost bounds of the assignment selected by the bijection. -/
theorem ownedEquiv_receipt
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    let q := (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val
    ObservedOwned ar decl (owners q.1) (ownedHistory ar pub mac bank mem z) owners raw q :=
  (recover z).choose_spec

/-- The decoded assignment reproduces the original common rows and each team's
actual private callback tape, including the declared axis and all row totals. -/
theorem ownedEquiv_observed
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    Routed.encode owners (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val =
      (ownedHistory ar pub mac bank mem z).observed ar decl raw := by
  let F := ownedHistory ar pub mac bank mem z
  change Routed.encode owners (recover z).choose=F.observed ar decl raw
  exact (Routed.realizes_iff owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepOwnedPhysical
section
/-! # Genuine all-team ownership at the output of transmission and the constant installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit
open private declaredTeam_eq from OAI.Fused.W0031

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

/-- These premises consist of the true routed buffers, the installed constant operands,
and the decoded declaration and least-coordinate checks. The program itself constructs
every assignment's native history and recovers the original assignment on every return. -/
noncomputable def SharedWriters.physicalOwnedEquiv (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1)
    (bounds : CubeLengths.Fits w (readings p) (readings mu))
    (claimed : (CubeLengths.layout (readings p) (readings mu)).claimed=dyn.dense)
    (totals : (CubeLengths.layout (readings p) (readings mu)).totals=dyn.totals)
    (coords : (CubeLengths.layout (readings p) (readings mu)).coordinates=dyn.a)
    (chosen : (CubeLengths.layout (readings p) (readings mu)).chosen=decl.1.val)
    (stored : CubeLengths.StoredRows (readings mu) dyn.dense decl.2) :
    OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) ≃
      Matching ar owners decl (f.receivedRows g group) := by
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  apply ownedEquiv ar owners decl (f.receivedRows g group) pub mac regs mem
  · intro z
    let F := ownedHistory ar pub mac regs mem z
    have handoff : OwnedHandoff f g src ar decl group template id count F :=
      ⟨fun _ => rfl,fun _ => rfl,banks,spacing,room,table,fp,source,fit,fields,
        fun u => ⟨_,(installed u).property⟩⟩
    obtain ⟨⟨q,obs,_⟩,_⟩ := writer.recover_owned_family ar decl label recv dataWidth group F
      scheduled symbols handoff copies labels packets dyn decode minimum fits atFrame primary header
      totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen (claimed.symm ▸ stored)
    exact ⟨q,obs.allocation.symm ▸ obs⟩
  · intro q u
    have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
    have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
      (Routed.physicalShared owners q.val)
    have assigned : group=owners q.val.1 := scheduled.trans
      ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
    have emits := (Routed.encode_shared owners q.val).symm.trans q.property.2
    obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
      banks spacing (room u) (table u) (fp u) (source u) (fit u) (fields u) (installed u).property
    exact ar.replaySetup owners Fin.valEmbedding q.val u (H u).pub (mem u) decl (f.receivedRows g group)
      shape emits (room u) (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
      (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepInputCut
section
/-! # The ownership and report cuts inside the genuine signed cell-input builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports
open private simultaneous from OAI.Fused.W0029

variable {n b h K symbols w : ℕ} (id : TableEntry n b h K symbols → ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}

/-- The constant installer takes no choices. Its fitted real return fixes the
owned scanner's initial state for all possible subsequent local continuations. -/
noncomputable def inputCut (c : Returns (CubeConstants.install id) pub mac s m) :
    Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) pub mac s m ≃
      (Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac c.val.2.1 c.val.2.2,
        LocalTail pub mac o.val.2.1 o.val.2.2) := by
  let next (x : Returns (CubeConstants.install id) pub mac s m) :=
    Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac x.val.2.1 x.val.2.2,
      LocalTail pub mac o.val.2.1 o.val.2.2
  have empty : c.val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (c.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have once : next c ≃ (Σ x, next x) := Equiv.ofBijective (Sigma.mk c) ⟨
    fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2,
    fun ⟨x,y⟩ => by
      obtain rfl := return_eq_of_empty pub mac ((CubeConstants.install id).nativeOnly_of_unsigned
        (CubeConstants.install_unsigned id).1) c x empty
      exact ⟨y,rfl⟩⟩
  exact (inputVisitsEquiv id pub mac _ s m).symm.trans once.symm

variable {U : Type*} (pubs : U → Arg → Word w) (macs : U → TeamOpcode.Macros w 8)
    (regs : U → Bank w) (memory : U → Memory w)

/-- The joint cell-input builder is indexed by its true all-team owned-group
histories. The local tails start at each original resulting memory. -/
noncomputable def jointInputCut
    (c : ∀ u, Returns (CubeConstants.install id) (pubs u) (macs u) (regs u) (memory u)) :
    ((u : U) → Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) (pubs u) (macs u) (regs u) (memory u)) ≃
      (Σ z : (u : U) → Returns (TeamRows.ownedGroups n b h K symbols) (pubs u) (macs u) (c u).val.2.1 (c u).val.2.2,
        (u : U) → LocalTail (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => inputCut id (pubs u) (macs u) (c u)).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepOwnedReports
section
/-! # Admitted owned cube assignments and physical report rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {w : ℕ}

/-- Owned cell headers and their physical report and task allocations on the
particular state returned by the ownership scan. -/
structure LocalReportData (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- Addresses and word widths of the report traversal. -/
  layout : ReportLayout
  /-- Actual cells, in the returned ownership order. -/
  cells : List (ReportCell layout)
  /-- Initial report descriptor and counter cursors. -/
  cursor : ReportCursor
  /-- Width of a delivered private site record. -/
  description : ℕ
  seed : ∀ d : Returns controls pub mac s m, PreparedReportInput pub d.val.2.2 cells cursor description
  /-- Fitted argument writers on each particular report assignment. -/
  argumentsFit : ∀ (d : Returns controls pub mac s m) (rows : ReportAssignments cells),
    let r := assignedReportReturnEquiv (seed d) mac d.val.2.1 rows
    ArgumentInput pub mac r.val.2.1 r.val.2.2

private def restrictBase {A : Type*} {T : A → Type*} {P : A → Prop} (valid : ∀ a, T a → P a) :
    (Σ a, T a) ≃ Σ p : Subtype P, T p.val where
  toFun q := ⟨⟨q.1,valid q.1 q.2⟩,q.2⟩
  invFun p := ⟨p.1.val,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
    (constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u))

local notation "Q" => Matching ar owners decl raw
set_option quotPrecheck false in
local notation "End" => OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2)

/-- For the observed public declaration and raw shared rows, the true signed
builders are indexed by a compatible routed cube assignment satisfying all
physical zero pins, followed by an independent assignment of the report digits
at each team's actual received cells. The ownership equivalence is supplied
by `SharedWriters.physicalOwnedEquiv` and the control relation by
`SharedWriters.controls_iff_pins`. -/
noncomputable def nativeOwnedReportEquiv (owned : End ≃ Q) (pins : Q → Prop)
    (controlsAt : Q → Fin (R+1) → OpenSuffix.Inputs)
    (controlPaths : ∀ a : Q, let z := owned.symm a
      OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a))
    (data : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
      LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2) :
    ((u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
      (pub u) (mac u) (reg u) (mem u)) ≃
      Σ a : Subtype pins, (u : Fin (R+1)) → ReportAssignments (data a u).cells := by
  let tail (q : Q) := (u : Fin (R+1)) → LocalTail (pub u) (mac u) (owned.symm q u).val.2.1 (owned.symm q u).val.2.2
  have pin (q : Q) (x : tail q) : pins q := (controlPaths q).returns.mp ⟨fun u => (x u).1⟩
  let positive (q : Subtype pins) := ((controlPaths q.val).returns.mpr q.property).some
  let rows (q : Subtype pins) (u : Fin (R+1)) :=
    fittedReportTailEquiv (pub := pub u) (mac := mac u) (positive q u) ((data q u).seed (positive q u))
      ((data q u).argumentsFit (positive q u))
  exact (jointInputCut id pub mac reg mem constants).trans ((Equiv.sigmaCongrLeft' owned).trans
    ((restrictBase (T := tail) pin).trans (Equiv.sigmaCongrRight fun q => Equiv.piCongrRight (rows q))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepRows
section
/-! # Elimination of the extra shared-row index -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyCellReports

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d)

/-- All shared row words at the declared physical widths. -/
abbrev SharedWords := {raw : Symbols ar.header.d → List Bool //
  ∀ p, (raw p).length=SharedRows.reserved ar.header.blocks ar.K ar.h decl p}

/-- All routed assignments selecting the declared axis and attaining each claimed row subtotal. -/
abbrev Declared := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  (Routed.encode owners q).declaration=decl}

/-- The physical shared word of a declared assignment fits its transmitted row. -/
noncomputable def declaredWords (q : Declared ar owners decl) : SharedWords ar decl :=
  ⟨(Routed.encode owners q.val).shared,fun p => by
    have width := (Routed.encode_accepts owners q.val).common.lengths p
    rw [q.property] at width
    exact width⟩

/-- Every routed cube assignment determines its shared traffic exactly once. -/
noncomputable def sharedMatchingEquiv :
    (Σ raw : SharedWords ar decl, Matching ar owners decl raw.val) ≃ Declared ar owners decl where
  toFun x := ⟨x.2.val,x.2.property.1⟩
  invFun q := ⟨declaredWords ar owners decl q,⟨q.val,q.property,rfl⟩⟩
  left_inv := fun ⟨⟨raw,width⟩,⟨q,shape,shared⟩⟩ => by
    change (Routed.encode owners q).shared=raw at shared
    subst raw
    rfl
  right_inv _ := rfl

variable (pins : ∀ raw : SharedWords ar decl, Matching ar owners decl raw.val → Prop)

/-- Pinned assignments expressed without a second copy of their physical traffic. -/
abbrev PinnedDeclared := {q : Declared ar owners decl //
  let x := (sharedMatchingEquiv ar owners decl).symm q
  pins x.1 x.2}

/-- Drop the unique shared word while preserving the physical host guard. -/
noncomputable def pinnedMatchingEquiv :
    (Σ raw : SharedWords ar decl, Subtype (pins raw)) ≃ PinnedDeclared ar owners decl pins := by
  let C := sharedMatchingEquiv ar owners decl
  let joined : (Σ raw, Subtype (pins raw)) ≃ {x : Σ raw : SharedWords ar decl, Matching ar owners decl raw.val // pins x.1 x.2} :=
    { toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      invFun x := ⟨x.val.1,⟨x.val.2,x.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact joined.trans (Equiv.subtypeEquivOfSubtype' C)

/-- At fixed parsed claims the physically free reports at all teams are indexed
only by the compatible pinned cube assignment and the true received cell rows. -/
noncomputable def jointRowReportsEquiv
    (layout : ∀ (raw : SharedWords ar decl), Subtype (pins raw) → Fin (R+1) → ReportLayout)
    (cells : ∀ (raw : SharedWords ar decl) (q : Subtype (pins raw)) (u : Fin (R+1)), List (ReportCell (layout raw q u))) :
    (Σ raw : SharedWords ar decl, Σ q : Subtype (pins raw), (u : Fin (R+1)) → ReportAssignments (cells raw q u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments (cells x.1 x.2 u) :=
  (Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrLeft' (pinnedMatchingEquiv ar owners decl pins))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepBroadcast
section
/-! # The unique raw public declaration of every passing routed assignment

All bits of the grouping coordinate and the direction-by-direction row lengths
come from the broadcast. The native range check excludes unused codes. At an
in-range code, the selector and row checks determine every decoded integer, hence
the raw broadcast itself. Reports and zero-padding pins remain dependent on the
actual routed assignment throughout this reindexing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open private read_write from OAI.Fused.B0197x1

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- The exact field width used by the secondary geometry header. -/
abbrev RawBroadcast := Broadcast ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s)

/-- Raw bit strings surviving the native axis and row-field range comparisons. -/
abbrev CheckedBroadcast := {raw : RawBroadcast ar // LocalRow.declarationInRange raw}

/-- The actual machine's grouped axis and integer row array after binary decoding. -/
def decodedBroadcast (raw : RawBroadcast ar) : LengthDeclaration ar.n ar.header.d :=
  (Fin.ofNat (ar.n+1) (readCode _ raw.1),fun p j => readCode _ (raw.2 p j))

/-- Public words selected by the physical packet summands of a routed assignment. -/
noncomputable def routeBroadcast (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    CheckedBroadcast ar :=
  ⟨broadcast ar.b ar.s q.1,(LocalRow.broadcast_passes_minimum ar.b ar.s q.1).1⟩

/-- The advertised values recovered by the actual decoder are exactly the selector's
chosen axis and all of its measured subtotals. -/
theorem decoded_routeBroadcast (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    decodedBroadcast ar (routeBroadcast ar owners q).val = (Routed.encode owners q).declaration := by
  apply Prod.ext
  · apply Fin.ext
    simp only [decodedBroadcast,routeBroadcast,broadcast,read_write,Fin.ofNat,Fin.val_mk,
      Nat.mod_eq_of_lt (chosen ar.b ar.s q.1).isLt]
    rfl
  · funext p j
    simp only [decodedBroadcast,routeBroadcast,broadcast,read_write]
    rfl

/-- At any surviving raw bit string, actual declaration agreement forces
word-for-word equality with the routed assignment's encoding. -/
theorem declared_iff_routeBroadcast (x : CheckedBroadcast ar)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    (Routed.encode owners q).declaration = decodedBroadcast ar x.val ↔ x = routeBroadcast ar owners q := by
  constructor
  · intro same
    apply Subtype.ext
    apply (passesBroadcast_iff ar.b ar.s q.1 x.val).mp
    refine ⟨(decodedBroadcast ar x.val).1,?_,(passesLengths_iff ..).mpr same.symm⟩
    exact (Nat.mod_eq_of_lt x.property.1).symm
  · rintro rfl
    exact (decoded_routeBroadcast ar owners q).symm

/-- Summing over the in-range public declaration and every compatible physical
assignment visits each actual route exactly once. -/
noncomputable def declaredBroadcastEquiv :
    (Σ x : CheckedBroadcast ar, Declared ar owners (decodedBroadcast ar x.val)) ≃
      NativeAssignments.Routed (b := ar.b) (s := ar.s) owners where
  toFun x := x.2.val
  invFun q := ⟨routeBroadcast ar owners q,⟨q,(decoded_routeBroadcast ar owners q).symm⟩⟩
  left_inv := by
    rintro ⟨x,⟨q,same⟩⟩
    obtain rfl := (declared_iff_routeBroadcast ar owners x q).mp same
    rfl
  right_inv _ := rfl

variable (pins : ∀ (x : CheckedBroadcast ar) (raw : SharedWords ar (decodedBroadcast ar x.val)),
  Matching ar owners (decodedBroadcast ar x.val) raw.val → Prop)

/-- The host pins on the true routed assignment, evaluated with its unique
public declaration and its unique physical shared row. -/
abbrev BroadcastPinnedRoute := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  let x := (declaredBroadcastEquiv ar owners).symm q
  let y := (sharedMatchingEquiv ar owners (decodedBroadcast ar x.1.val)).symm x.2
  pins x.1 y.1 y.2}

/-- Eliminate the raw declaration without dropping any of the real host pin checks. -/
noncomputable def pinnedBroadcastEquiv :
    (Σ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x)) ≃
      BroadcastPinnedRoute ar owners pins := by
  let joined : (Σ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x)) ≃
      {z : Σ x : CheckedBroadcast ar, Declared ar owners (decodedBroadcast ar x.val) //
        let y := (sharedMatchingEquiv ar owners (decodedBroadcast ar z.1.val)).symm z.2
        pins z.1 y.1 y.2} :=
    { toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact joined.trans (Equiv.subtypeEquivOfSubtype' (declaredBroadcastEquiv ar owners))

/-- Reindex the actual team-local report fibers while eliminating the broadcast
axis. The inverse uses the very same declaration and pinned route for the reports. -/
noncomputable def pinnedBroadcastReportsEquiv
    (Report : ∀ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x) → Type*) :
    (Σ x : CheckedBroadcast ar, Σ q : PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x), Report x q) ≃
      Σ q : BroadcastPinnedRoute ar owners pins, let z := (pinnedBroadcastEquiv ar owners pins).symm q
        Report z.1 z.2 :=
  (Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrLeft' (pinnedBroadcastEquiv ar owners pins))

/-- Erase precisely the out-of-range raw header fibers when every actual return
of the native stage has passed its range check. -/
def returningBroadcastEquiv (Ret : RawBroadcast ar → Type*) (range : ∀ x, Ret x → LocalRow.declarationInRange x) :
    (Σ x : RawBroadcast ar, Ret x) ≃ (Σ x : CheckedBroadcast ar, Ret x.val) where
  toFun z := ⟨⟨z.1,range z.1 z.2⟩,z.2⟩
  invFun z := ⟨z.1.val,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepEnd
section
/-! # Joint signed preparations at a fixed public profile and substituted column -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {R w : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

/-- Data of the three physically validated local stages after a fixed delivery.
The owned cube path bijection is `SharedWriters.physicalOwnedEquiv`, the padding
guards are `SharedWriters.controls_iff_pins`, and `LocalReportData` gives the
actual directory operands for the native report and typed sparse writers. -/
structure DeliveredBuilder where
  /-- Real returning instructions installing the cube lookup tables. -/
  constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u)
  /-- The physical ownership fiber on the installed states. -/
  owned : OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2) ≃
    Matching ar owners decl raw
  /-- Each decoded assignment spells its true private choices and received rows. -/
  observes : ∀ z, Cube.Scatter.Assignment.Routed.encode owners (owned z).val =
    (ownedHistory ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2) z).observed ar decl raw
  /-- Both ends of each unused physical host slot pass the zero tests. -/
  pins : Matching ar owners decl raw → Prop
  /-- Actual host, bundle and control directories for the received cube assignment. -/
  controlsAt : Matching ar owners decl raw → Fin (R+1) → OpenSuffix.Inputs
  paths : ∀ a : Matching ar owners decl raw, let z := owned.symm a
    OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a)
  /-- Physical report and typed operands on the native owned scan output. -/
  localRows : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
    LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout) (ar : CubeArena.Layout)
variable (decl : LengthDeclaration ar.n ar.header.d) (fixed : Block (R+1)) (header : List Bool) (len : header.length=L.header)
variable (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

local notation "Domain" => HeaderExterior L header
local notation "Input" => signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) Input

/-- Every family of genuine pre-call preparations, including its actual exterior,
is indexed at the fixed public header by one pinned routed assignment and the
independently sampled physical report digits at its true receiving cells. -/
noncomputable def nativePreparedReportEquiv {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin ar.header.d → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : Domain → Fin (R+1) → Arg → Word w) (mac : Domain → Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Domain → Fin (R+1) → Bank w) (mem : Domain → Fin (R+1) → Memory w)
    (schedule : ∀ x u, Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (bank x u) (mem x u))
    (empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices=[])
    (initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x)
      (fun u => (schedule x u).val.2.2) dst ib hb sb guess)
    (copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w)
    (emitted : ∀ x u, g.Emitted (src x u) (readings (schedule x u).val.2.2)) (fitted : ∀ x u, g.Fits w (src x u))
    (records : tab.records=g.records) (count : tab.count=g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length=g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : ∀ x, SymbolFrame g (src x anchor) ar.header.blocks ar.K ar.h decl group) :
    let E := exteriorNativeRoutesEquiv G L tab row D pp lp guess g decl fixed header len pub mac
      (fun x u => (schedule x u).val.2.1) (fun x u => (schedule x u).val.2.2) initialized copies
      emitted fitted records count dataCount room frame
    ∀ (B : ∀ raw : SharedWords ar decl, let z := E.symm raw
      DeliveredBuilder ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1) (fun u => (z.2 u).val.2.2)),
    let pins := fun raw => (B raw).pins
    (Σ x : Domain, (u : Fin (R+1)) → Returns Prepared (pub x u) (mac x u) (bank x u) (mem x u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells := by
  intro E B pins
  let source := exteriorPreparedEquiv G L tab row D pp lp guess g decl fixed header len id pub mac bank mem schedule
    empty initialized copies emitted fitted records count dataCount room frame
  let cut (raw : SharedWords ar decl) := nativeOwnedReportEquiv ar owners decl raw.val id _ _ _ _
    (B raw).constants (B raw).owned (B raw).pins (B raw).controlsAt (B raw).paths (B raw).localRows
  exact source.trans ((Equiv.sigmaCongrRight cut).trans (jointRowReportsEquiv ar owners decl pins
    (fun raw q u => ((B raw).localRows q u).layout) (fun raw q u => ((B raw).localRows q u).cells)))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepBuilder
section
/-! # Constructing the signed local builder from the true routed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit DiagonalTallyCellReports BorderVNP.FiniteEvaluator
open private declaredTeam_eq from OAI.Fused.W0031

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

variable (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1)
    (bounds : CubeLengths.Fits w (readings p) (readings mu))
    (claimed : (CubeLengths.layout (readings p) (readings mu)).claimed=dyn.dense)
    (totals : (CubeLengths.layout (readings p) (readings mu)).totals=dyn.totals)
    (coords : (CubeLengths.layout (readings p) (readings mu)).coordinates=dyn.a)
    (chosen : (CubeLengths.layout (readings p) (readings mu)).chosen=decl.1.val)
    (stored : CubeLengths.StoredRows (readings mu) dyn.dense decl.2)
local notation "Raw" => f.receivedRows g group
set_option quotPrecheck false in
local notation "startRegs" => fun v : Fin (R+1) => (H v).history.val.2.1
set_option quotPrecheck false in
local notation "memory" => fun v : Fin (R+1) => (H v).history.val.2.2
set_option quotPrecheck false in
local notation:max "ownedWith" fit:arg fields:arg => writer.physicalOwnedEquiv ar decl label recv dataWidth group template id count scheduled
  symbols banks spacing room table fp source fit fields installed copies labels packets dyn decode minimum fits
  atFrame primary header totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen stored

/-- Package the native ownership bijection with the true control and report operands.
The complete owned run, its recovered physical bank views, and its original tape
are produced by the word-level scheduler and scanner. -/
noncomputable def SharedWriters.deliveredBuilder
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (pinsOk : Matching ar owners decl Raw → Prop)
    (program : Matching ar owners decl Raw → Fin (R+1) → OpenSuffix.Inputs)
    (tested : ∀ a, let z := (ownedWith fit fields).symm a
      OpenSuffix.ControlFamily (program a) pub mac (fun v => (z v).val.2.1) (fun v => (z v).val.2.2) (pinsOk a))
    (data : ∀ a : Subtype pinsOk, ∀ v, let z := (ownedWith fit fields).symm a.val v
      LocalReportData ((H v).pub) ((H v).macros) z.val.2.1 z.val.2.2) :
    DeliveredBuilder ar owners decl Raw id pub mac startRegs memory := by
  refine ⟨installed,ownedWith fit fields,?_,pinsOk,program,tested,data⟩
  intro z
  unfold SharedWriters.physicalOwnedEquiv
  apply ownedEquiv_observed

/-- On this actual writer the assignment selected by the builder carries the
full original scanner receipts, including its physical cube and singleton banks. -/
theorem SharedWriters.deliveredReceipt
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (z : OwnedRuns ar pub mac
    (fun v => (installed v).val.2.1) (fun v => (installed v).val.2.2)) :
    let q := ((ownedWith fit fields) z).val
    let F := ownedHistory ar pub mac (fun v => (installed v).val.2.1) (fun v => (installed v).val.2.2) z
    ObservedOwned ar decl group F owners Raw q := by
  intro q F
  have obs : ObservedOwned ar decl (owners q.1) F owners Raw q := by
    dsimp only [q]
    unfold SharedWriters.physicalOwnedEquiv
    apply ownedEquiv_receipt
  have shape : Routed.trueDeclaration ar.b ar.s q.1=decl := ((ownedWith fit fields) z).property.1
  have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.1) label recv dataWidth
    (Routed.physicalShared owners q)
  have assignment : group=owners q.1 :=
    scheduled.trans ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
  exact assignment.symm ▸ obs

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepFrame
section
/-! # The physical schedule and its admissible signed builders at one broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (L : WireLayout (R+1) r link) (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    (fixed : Block (R+1)) (header : List Bool) (pin : Fin d → Bool)
    (pub : HeaderExterior L header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior L header → Fin (R+1) → Bank w) (mem : HeaderExterior L header → Fin (R+1) → Memory w)

local notation "Domain" => HeaderExterior L header

/-- The actual profile and decoded public scheduling directory on exteriors sharing
one fixed bit header, before any owned-cell choices. -/
structure PreparationFrame where
  length : header.length=L.header
  /-- Memory layout of the native routing table. -/
  tab : TableLayout
  /-- Route record written at each table index. -/
  row : ℕ → TableRow
  /-- Directory of the original private and live deliveries. -/
  dataDir : Packing.Directory.Layout
  /-- Receiving cell and bit offset for each original private entry. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Receiving cell and bit offset for each live input slice. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- Team to which the public schedule assigns a cell. -/
  cellOwner : ℕ → Fin (R+1)
  /-- Starting address of the receiving cell banks. -/
  origin : ℕ
  /-- Distance between consecutive receiving cell banks. -/
  stride : ℕ
  /-- Destination address of the copied common broadcast on each team. -/
  destination : Fin (R+1) → ℕ
  /-- Starting address of the substituted column on each team. -/
  inputBase : Fin (R+1) → ℕ
  /-- Starting address of the live column on each team. -/
  columnBase : Fin (R+1) → ℕ
  /-- Starting address of the reference column in each team’s gathered advice. -/
  referenceBase : Fin (R+1) → ℕ
  /-- Substitution bits installed at each team’s selected pin. -/
  guess : Fin (R+1) → ℕ → Bool
  /-- Layout of the shared rows written from the native source memories. -/
  rows : SharedRows.Layout
  /-- The shared-row writer reads each team’s memory on this same exterior. -/
  source : Domain → Fin (R+1) → ℕ → ℕ
  /-- Team assigned to each group in the public declaration. -/
  group : Fin ar.header.d → Fin (R+1)
  /-- Team whose source memory certifies the declaration and the group owners. -/
  anchor : Fin (R+1)
  /-- Native scheduling return on every exterior with this header and every team. -/
  schedule : ∀ x u, Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (reg x u) (mem x u)
  empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices=[]
  initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L dataDir privatePlacement livePlacement cellOwner
    origin stride tab row (pub x) (fun u => (schedule x u).val.2.2) destination inputBase columnBase referenceBase guess
  /-- Native common-header copy and its returned memory on each exterior. -/
  copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w
  emitted : ∀ x u, rows.Emitted (source x u) (readings (schedule x u).val.2.2)
  fitted : ∀ x u, rows.Fits w (source x u)
  records : tab.records=rows.records
  count : tab.count=rows.dataCount+rows.groups.choose 2
  dataCount : (dataDir.directory privatePlacement livePlacement).length=rows.dataCount
  room : rows.banks+rows.stride*rows.groups^2≤2^w
  frame : ∀ x, SymbolFrame rows (source x anchor) ar.header.blocks ar.K ar.h decl group

variable {G L ar decl header pin pub mac reg mem}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)

/-- The returned native exterior and each team's physical route state for these row words. -/
noncomputable def PreparationFrame.replay (raw : SharedWords ar decl) :=
  (exteriorNativeRoutesEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows decl fixed
    header F.length pub mac (fun x u => (F.schedule x u).val.2.1) (fun x u => (F.schedule x u).val.2.2)
    F.initialized F.copies F.emitted F.fitted F.records F.count F.dataCount F.room F.frame).symm raw

variable (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- Concrete word-level builder operands at every replayed shared-row array. -/
abbrev PreparationFrame.Builders :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
    DeliveredBuilder ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1) (fun u => (z.2 u).val.2.2)

local notation "Input" => signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) Input

/-- The joint pre-call paths on the physical states of this schedule, with the
shared words eliminated and the complete local report assignments retained. -/
noncomputable def PreparationFrame.returnEquiv (B : F.Builders fixed id owners) :
    let pins := fun raw => (B raw).pins
    (Σ x : Domain, (u : Fin (R+1)) → Returns Prepared (pub x u) (mac x u) (reg x u) (mem x u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells :=
  nativePreparedReportEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows ar decl fixed
    header F.length id owners pub mac reg mem F.schedule F.empty F.initialized F.copies F.emitted F.fitted
    F.records F.count F.dataCount F.room F.frame B

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepSourceRows
section
/-! # Report rows on a fixed routed source assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports BorderVNP.Cube Physical Physical.NativeAssignments

/-- The physical layout and all immutable fields of the ordered received cells
match the source cells. Sampled gadget digits and marked use flags are erased. -/
structure SameReportCells {l k : ReportLayout} (cs : List (ReportCell l)) (ds : List (ReportCell k)) : Prop where
  /-- Absolute operands and digit dimensions agree for this team. -/
  layout : l=k
  /-- Clearing the guess fields leaves the same original ordered cell list. -/
  rows : (layout ▸ eraseReportBits cs)=eraseReportBits ds

/-- Reindex physically sampled reports on identical immutable inputs. -/
def SameReportCells.equiv {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) : ReportAssignments cs ≃ ReportAssignments ds := by
  obtain ⟨eq,rows⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at rows
  exact Equiv.subtypeEquivRight fun _ => by rw [rows]

/-- No chronological count or marked-use bit changes in the reindexing. -/
theorem SameReportCells.equiv_bits {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) (a : ReportAssignments cs) :
    reportBits ((same.equiv a).val)=reportBits a.val := by
  cases same with
  | mk eq _ => subst k; rfl

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- The physical zero pins and report cells belonging to one source path, fixed
before any subtotal claim or observed native history is chosen. -/
structure SourceReports where
  /-- Zero pins at the unfilled host ports of the selected cube. -/
  pins : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners → Prop
  /-- The reporting team's field widths and its physical input addresses. -/
  layout : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners → Fin (R+1) → ReportLayout
  /-- The received cells in the source's ordinal order. -/
  cells : ∀ q u, List (ReportCell (layout q u))

variable {ar owners} (S : SourceReports ar owners)

/-- All independently sampled reports at the physical source assignment. -/
abbrev SourceReports.actual (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :=
  (u : Fin (R+1)) → ReportAssignments (S.cells q u)

end RoutingISA.Evaluator.SignedPrep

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

set_option quotPrecheck false in
local notation "guard" => fun raw => (B raw).pins

/-- Identify the physical host checks and actual immutable per-team reporting rows
with the same source path even when the claimed subtotal fields vary. -/
structure PreparationFrame.SourceAgreement : Prop where
  /-- The true native free-port guard agrees with the source zero pins. -/
  pins : ∀ raw : SharedWords ar decl, ∀ q : Matching ar owners decl raw.val, (B raw).pins q ↔ S.pins q.val
  /-- The physical cells and their source counterparts differ only in their seed guesses. -/
  cells : ∀ (raw : SharedWords ar decl) (q : Subtype ((B raw).pins)) u,
    SameReportCells ((B raw).localRows q u).cells (S.cells q.val.val u)

/-- At this genuine header the full signed preparations are indexed by the
source's compatible pinned cube paths and their original per-team report rows. -/
noncomputable def PreparationFrame.sourceEquiv (agree : F.SourceAgreement fixed S B) :
    (Σ x : HeaderExterior L header, (u : Fin (R+1)) → Returns
      (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
        (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))) (pub x u) (mac x u) (reg x u) (mem x u)) ≃
      Σ q : {v : Declared ar owners decl // S.pins v.val}, S.actual q.val.val := by
  let convert : PinnedDeclared ar owners decl guard ≃ {v : Declared ar owners decl // S.pins v.val} :=
    Equiv.subtypeEquivRight fun v => by
      let x := (sharedMatchingEquiv ar owners decl).symm v
      exact agree.pins x.1 x.2
  refine (F.returnEquiv fixed id owners B).trans (Equiv.sigmaCongr convert ?_)
  intro q
  let x := (pinnedMatchingEquiv ar owners decl guard).symm q
  exact Equiv.piCongrRight fun u => (agree.cells x.1 x.2 u).equiv

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepAllBroadcasts
section
/-! # Elimination of every raw cube broadcast in the actual joint pre-call program -/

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


/-- The joint physical preparations at the particular bit string for this
candidate's cube rows, including every possible exterior with that prefix. -/
abbrev BroadcastPreparations (c : RawBroadcast ar) :=
  Σ x : HeaderExterior (L c) (header c), (u : Fin (R+1)) →
    Returns (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
      (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))) (pub c x u) (mac c x u) (reg c x u) (mem c x u)

local notation "Ret" => BroadcastPreparations ar id L header pub mac reg mem

/-- At fixed row pins, profile and subtotal claim, eliminate the entire raw
broadcast, exterior and native preparation. The only resulting indices are a
true pinned routed assignment and its own immutable, per-team source report
slots. Out-of-range, nonminimal and overloaded native candidates contribute no
histories. Every genuine routed assignment uses its unique truthful broadcast. -/
noncomputable def allBroadcastPreparedEquiv
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, Ret c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a)) :
    (Σ c : RawBroadcast ar, Ret c) ≃ Σ q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v},
      S.actual q.val := by
  let Good := {c : CheckedBroadcast ar // allowed c.val}
  let check : (Σ c : RawBroadcast ar, Ret c) ≃ (Σ c : Good, Ret c.val.val) :=
    { toFun := fun z => ⟨⟨⟨z.1,(checked z.1 z.2).1⟩,(checked z.1 z.2).2⟩,z.2⟩
      invFun := fun z => ⟨z.1.val.val,z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cuts (c : Good) := (frames c.val c.property).sourceEquiv fixed S
    (builders c.val c.property) (source c.val c.property)
  let collapse :
      (Σ c : Good, Σ v : {q : Declared ar owners (decodedBroadcast ar c.val.val) // S.pins q.val},
        S.actual v.val.val) ≃ Σ q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}, S.actual q.val :=
    { toFun := fun z => ⟨⟨z.2.1.val.val,z.2.1.property⟩,z.2.2⟩
      invFun := fun z => ⟨⟨routeBroadcast ar owners z.1.val,honest z.1.val⟩,
        ⟨⟨z.1.val,(decoded_routeBroadcast ar owners z.1.val).symm⟩,z.1.property⟩,z.2⟩
      left_inv := by
        rintro ⟨⟨c,hc⟩,⟨⟨q,shape⟩,pins⟩,reports⟩
        obtain rfl := (declared_iff_routeBroadcast ar owners c q).mp shape
        rfl
      right_inv := fun _ => rfl }
  exact check.trans ((Equiv.sigmaCongrRight cuts).trans collapse)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
