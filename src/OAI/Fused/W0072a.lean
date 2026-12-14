-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedFrozenRowCapacity
import OAI.Fused.W0049
import OAI.Fused.B0076x4
import OAI.Fused.W0053
import OAI.Fused.W0050
import OAI.Fused.W0051
import OAI.Fused.W0030
import OAI.Fused.W0026b
import OAI.Fused.B0305x0
import OAI.Fused.W0045
import OAI.Fused.B0287x2

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenHistoryCapacity
section
/-! # Capacity of all earlier frozen blocks in the same physical tree

An inner node retains one tape from each child and appends the three actual
fresh block rectangles. The enclosing epoch adds the subdivision rectangle
before these combining steps. The bound charges inactive rows as well. Since
the old site and cable rectangles survive each step, the cumulative number of
slots costs at most a factor linear in the number of preceding stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Diagonal
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The actual outer rectangle of the published site and cable state. -/
private noncomputable abbrev boundary (start t : ℕ) := epochRows e S.fanIn S.rounds (interiors S) (seedCount S start)
  (bottom (D := D) start) t

/-- The row-major port arity inside an epoch. The repeated original bundle has one grouped port per tile. -/
noncomputable def portSlots (start t j : ℕ) :=
  S.fanIn^j*((S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start)

/-- Cardinality of the actual nested port type on those grouped original ports. -/
theorem portSlots_card (start t j : ℕ) :
    Fintype.card (Port S.fanIn (Port (S.fanIn^S.rounds) (Fin (CoverScale.sites (Cube D) start)) t) j) = portSlots S start t j := by
  rw [Fintype.card_congr (portEquiv S.fanIn _ j),Fintype.card_prod,Fintype.card_fin,
    Fintype.card_congr (portEquiv (S.fanIn^S.rounds) _ t),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rfl

omit [NeZero D] in
private theorem combine_sites {fan extra : ℕ} (seeds : ℕ → ℕ) (s : Shape) (j : ℕ) :
    fan^j*s.sites ≤ (combineRows e fan seeds (s.subdivide extra) j).sites := by
  induction j with
  | zero => simp [combineRows,Shape.subdivide]
  | succ j ih =>
    change fan^(j+1)*s.sites ≤ fan*(combineRows e fan seeds (s.subdivide extra) j).sites+_
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left fan ih).trans (Nat.le_add_right _ _)

/-- Distinct grouped ports fit the true old site rectangle, also at its outer boundary. -/
theorem ports_fit (start : ℕ) :
    (∀ t, (S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start ≤ (boundary S start t).sites) ∧
    ∀ t j, portSlots S start t j ≤ (before S start t j).sites := by
  have outer (t : ℕ) : (S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start ≤ (boundary S start t).sites := by
    induction t with
    | zero => simp [boundary,epochRows,bottom,gridShape]
    | succ t ih =>
      rw [pow_succ',Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ ih).trans (combine_sites (e := e) _ _ S.rounds)
  exact ⟨outer,fun t j => (Nat.mul_le_mul_left _ (outer t)).trans (combine_sites (e := e) _ _ j)⟩

/-- Literal integer cardinality recurrence of a parallel tape followed by a fresh block. -/
def combineSlots (fan : ℕ) (fresh : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | j+1 => fan*combineSlots fan fresh base j+fresh j

/-- Literal cardinality recurrence of subdivision followed by the complete inner path. -/
def epochSlots (fan rounds : ℕ) (sub : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => combineSlots fan (fresh t) (epochSlots fan rounds sub fresh base t+sub t) rounds

/-- The actual size of a parallel immutable tape appended to another fixed block,
for both its owner rows and its separately forwarded payload. -/
theorem append_card (fan : ℕ) (Old Fresh : Type*) [Fintype Old] [Fintype Fresh] :
    Fintype.card ((Fin fan × Old) ⊕ Fresh) = fan*Fintype.card Old+Fintype.card Fresh := by simp

private theorem combined_le {start t : ℕ} (initial C A : ℕ) (fresh : ℕ → ℕ)
    (hi : initial ≤ A*physicalRows (before S start t 0))
    (hf : ∀ j, fresh j ≤ C*physicalRows (before S start t (j+1))) (j : ℕ) :
    combineSlots S.fanIn fresh initial j ≤ (A+j*C)*physicalRows (before S start t j) := by
  induction j with
  | zero => simpa [combineSlots] using hi
  | succ j ih =>
    have step : S.fanIn*physicalRows (before S start t j) ≤ physicalRows (before S start t (j+1)) := by
      rw [before_next,←parallel_physicalRows]
      exact retained_le_sewn e _ _
    change S.fanIn*combineSlots S.fanIn fresh initial j+fresh j ≤ _
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ ih) (hf j)).trans
    calc
      _ = (A+j*C)*(S.fanIn*physicalRows (before S start t j))+C*physicalRows (before S start t (j+1)) := by ring
      _ ≤ (A+j*C)*physicalRows (before S start t (j+1))+C*physicalRows (before S start t (j+1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ step) _
      _ = _ := by ring

/-- Both real frozen row slots and their immutable public scalar pins obey this
recurrence. Its bound holds at every child rectangle before carrying the old
tape, and on the terminal state after the last epoch. -/
theorem historySlots_le (start base C : ℕ) (sub : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ)
    (hb : base ≤ C*physicalRows (boundary S start 0))
    (hsub : ∀ t, sub t ≤ C*physicalRows (before S start t 0))
    (hf : ∀ t j, fresh t j ≤ C*physicalRows (before S start t (j+1))) :
    let old := epochSlots S.fanIn S.rounds sub fresh base
    (∀ t, old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t)) ∧
    ∀ t j, combineSlots S.fanIn (fresh t) (old t+sub t) j ≤
      ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  intro old
  have one (t : ℕ) (bound : old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t)) (j : ℕ) :
      combineSlots S.fanIn (fresh t) (old t+sub t) j ≤ ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
    have startSize : physicalRows (boundary S start t) ≤ physicalRows (before S start t 0) :=
      retained_le_subdivided _ _
    have initial : old t+sub t ≤ ((t*(S.rounds+1)+2)*C)*physicalRows (before S start t 0) := by
      calc
        _ ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (before S start t 0)+C*physicalRows (before S start t 0) :=
          Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ startSize)) (hsub t)
        _ = _ := by ring
    exact (combined_le S (old t+sub t) C _ (fresh t) initial (hf t) j).trans_eq (by ring)
  have all (t : ℕ) : old t ≤ ((t*(S.rounds+1)+1)*C)*physicalRows (boundary S start t) := by
    induction t with
    | zero => simpa only [old,epochSlots,Nat.zero_mul,Nat.zero_add,Nat.one_mul] using hb
    | succ t ih =>
      exact (one t ih S.rounds).trans_eq (by change _ = _*physicalRows (before S start t S.rounds); ring)
  exact ⟨all,fun t => one t (all t)⟩

/-- Stage data are the fixed retained, seed and hook rows on the full parallel old rectangle. -/
theorem actual_roundSlots (start t j w : ℕ) (A : Type*) [Fintype A] (arity : Fintype.card A = seedCount S start t j) :
    let old := (before S start t j).parallel S.fanIn
    let np := portSlots S start t (j+1)
    let next := physicalRows (before S start t (j+1))
    Fintype.card (RoundRows e (0,false) A old.edges np) ≤ roundSlots e (0,false)*next ∧
      Fintype.card (RoundData e (0,false) A old.edges np w) ≤ roundSlots e (0,false)*next*w := by
  intro old np next
  have room : np ≤ old.sites := by
    change S.fanIn^(j+1)*_ ≤ S.fanIn*_
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t j)
  exact round_cards e (0,false) old np w _ A room arity

/-- Static endpoint/port/relay rows of the physical subdivision on the original grouped ports. -/
theorem actual_subdivisionSlots (start t : ℕ) :
    let s := boundary S start t
    Fintype.card (Subdivision.Gates.Row s.edges (portSlots S start t 0) (interiors S)) ≤
      2*physicalRows (before S start t 0) := by
  intro s
  exact subdivision_card s _ _ (by simpa only [portSlots,pow_zero,one_mul] using (ports_fit S start).1 t)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryLeafPrograms
section
/-! # Initial hypotheses in the original flat copy order

The existing nested presentation takes the actual independently supplied
programs of the flat leaves. Its restriction to a child is the same nested
presentation of that child's copies, so every hypothesis can be discharged
on the original individual inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {I P K : Type} [Fintype I] [Fintype P] {bits : P → ℕ} {A : ℕ → Type*} {depth : ℕ → ℕ}
  (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Restricting the actual nested presentation returns the programs of the
corresponding flat child block, including the original per-copy ordering. -/
theorem subInitial_nested (n : ℕ) (flat : Fin (k^(n+1)) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout) (j : Fin k) :
    subInitial (view := view) n (leavesEquiv k _ (n+1) flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) (n+1) flat initial) j =
      nestedPrivatePrograms (fun x => (view 0 x).pack) n (fun i => flat (copyIndex k n (j,i)))
        (fun i => initial (copyIndex k n (j,i))) := by
  funext v
  rfl

set_option maxHeartbeats 1200000 in
/-- Genuine field or resource properties at each original flat input imply
the corresponding base hypotheses on the nested replay. -/
theorem nestedLeaves_within (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)
    (n : ℕ) (flat : Fin (k^n) → A 0) (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (hb : ∀ z, good 0 (flat z) (initial z)) :
    LeavesWithin (view := view) good n (leavesEquiv k _ n flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) n flat initial) := by
  induction n with
  | zero =>
    dsimp only [LeavesWithin,nestedPrivatePrograms]
    change good 0 (flat 0) _
    refine (congrArg (good 0 (flat 0)) ?_).mpr (hb 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let init := fun i => initial (copyIndex k n (j,i))
    change LeavesWithin (view := view) good n (leavesEquiv k _ n sub)
      (subInitial (view := view) n _ (nestedPrivatePrograms _ (n+1) flat initial) j)
    rw [subInitial_nested]
    exact ih sub init (fun i => hb (copyIndex k n (j,i)))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivateReplayModels
section
/-! # Local field models of the original adaptive private histories

At each selected ordinal the complete private tapes are read in the physical
cable and port order certified by the saved public state. A leafwise field
model therefore persists through every actual program update, stable sort,
and the final flattening of the exterior ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
  (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ) (values : ℕ → K)

/-- The physical factor models at a named state, including each program's locality. -/
def SiteModelRows.models (n : ℕ) (x : A n) (programs : Site.Programs (view n x).pack.layout) : Prop :=
  Site.Programs.FieldModels (view n x).pack (layout.edges n x) (rows.ports n) programs values

/-- Original normalized replay at any attained histogram, assuming only genuine
field identities at its leaves, the actual paid constants, and the public row receipt. -/
theorem replayPrivatePrograms_models (paid : ∀ i, values (number i) = e.entry i)
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (start : LeavesWithin (view := view) (layout.models F store rows values) n a initial)
    (q : (F.system.histories n hn a).Index) :
    layout.models F store rows values n (RowTrace.state F.system n hn a q)
      (F.replayPrivatePrograms store rows number n hn a initial q) := by
  apply F.replayPrivatePrograms_invariant store rows number _ _ n hn a initial start q
  intro i c hist old h
  exact F.savePrivatePrograms_models store rows number i c hist old
    (fun j => layout.edges i.val (c j)) (layout.inputCap i c) (layout.inputRows i c)
    (layout.edges _ (F.advance i c hist)) (layout.savedCap i c hist) (layout.savedRows i c hist)
    (layout.portCap i) (layout.portRows i) values paid h

/-- The saved programs realize every local field factor on the selected original
histogram, from the physical models of its independently supplied flat leaf tapes. -/
theorem joined_replay_models (paid : ∀ i, values (number i) = e.entry i)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (leaf : ∀ z, layout.models F store rows values 0 (flat z) (initial z))
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    layout.models F store rows values n (RowTrace.state F.system n hn (leavesEquiv k _ n flat) q)
      (F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat)
        (nestedPrivatePrograms (fun x => (view 0 x).pack) n flat initial) q) :=
  F.replayPrivatePrograms_models store rows layout number values paid n hn _ _
    (nestedLeaves_within view _ n flat initial leaf) q

/-- At the terminal of the actual inner execution, every private site
realizes its physical table on the true flattened copy ports. -/
theorem flatPrivatePrograms_models (paid : ∀ i, values (number i) = e.entry i)
    (flat : Fin (k^b) → A 0) (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (leaf : ∀ z, layout.models F store rows values 0 (flat z) (initial z)) (q : F.Hist flat) :
    let x := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let p := (F.terminal flat q).pack
    Site.Programs.FieldModels (flattenPack b p) (layout.edges b x) (Flat.portRows b (rows.ports b))
      (F.flatPrivatePrograms store rows number flat initial q) values := by
  intro x p
  let src := nestedPrivatePrograms (fun z => (view 0 z).pack) b flat initial
  let prog := F.replayPrivatePrograms store rows number b le_rfl (leavesEquiv k _ b flat) src q
  have hm : Site.Programs.FieldModels p (layout.edges b x) (rows.ports b) prog values :=
    F.joined_replay_models store rows layout number values paid b le_rfl flat initial leaf q
  intro v
  refine ⟨(hm v).1,?_⟩
  exact Site.Models.flattenPack b p (layout.edges b x) (rows.ports b) v (prog v).program
    (prog v).size (fieldWeight values) (hm v).2

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkFlat
section
/-! # Readback on the row-major input tuple of a compiled epoch

The entire shared inner gate tree sees the canonical histogram bit tuple.
Its private programs are precisely those in the actual flattened private
replay; the per-child width witnesses follow the same copy ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
open private leafFrames from OAI.Fused.B0305x0
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1500000

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G) (read : PrivateOutput view W)

omit [NeZero D] [Field K] in
private theorem flat_leaves {σ : Type} [Fintype σ] (x : σ → Bool) (n : ℕ)
    (flat : Fin (k^n) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (f : Fin (k^n) → Frame σ (W 0)) (hr : ∀ i, read 0 (flat i) (pr i) ((f i).eval x)) :
    PrivateLeaves read x n (leavesEquiv k _ n flat) (nestedPrivatePrograms (fun z => (view 0 z).pack) n flat pr)
      (leavesEquiv k _ n f) := by
  induction n with
  | zero =>
    dsimp only [PrivateLeaves,nestedPrivatePrograms]
    change read 0 (flat 0) _ ((f 0).eval x)
    refine (congrArg (fun s => read 0 (flat 0) s ((f 0).eval x)) ?_).mpr (hr 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let prior := fun i => pr (copyIndex k n (j,i))
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) (n+1) flat pr
    have eq : privateChild (leavesEquiv k _ (n+1) flat) nested j =
        nestedPrivatePrograms (fun z => (view 0 z).pack) n sub prior := subInitial_nested view n flat pr j
    change PrivateLeaves read x n (leavesEquiv k _ n sub) (privateChild (leavesEquiv k _ (n+1) flat) nested j) _
    rw [eq]
    exact ih sub prior (fun i => f (copyIndex k n (j,i))) (fun i => hr _)

/-- The flat physical gate list on the encoded local histograms has the
readback property of the exact recursively saved private programs. -/
theorem private_flat_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (pr : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (pr j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q pr)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (flat : Fin (k^b) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (y : Fin (k^b) × W 0 → Bool) (leaf : ∀ i, read 0 (flat i) (pr i) (fun z => y (i,z))) (q : F.Hist flat) :
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) b flat pr
    let root := F.replayPrivatePrograms store rows number b le_rfl (leavesEquiv k _ b flat) nested q
    read b ((flatChoice F.system flat).term q) root
      (fun z => (flatEpoch step).eval (Sum.elim y (flatWord codec flat q)) (.inl z)) := by
  intro nested root
  let leafF (i : Fin (k^b)) : Frame (Fin (k^b) × W 0) (W 0) := Frame.initial fun z => (i,z)
  have readF (i) : (leafF i).eval y = fun z => y (i,z) := funext (Frame.initial_eval _ _)
  have hl := flat_leaves read y b flat pr leafF (fun i => (readF i).symm ▸ leaf i)
  exact F.private_output store rows number codec step read y next b le_rfl (leavesEquiv k _ b flat)
    nested (leavesEquiv k _ b leafF) hl q

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStageSavedTags
section
/-! # The pointwise tagged fibers after a normalized stage's actual dense save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical
attribute [local instance] portFintype

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

/-- Sort the true result cables and transport both the original work predicate and
the tag table to the physical stored state. -/
theorem carryPrivatePrograms_tagModels {D d ne nf np : ℕ} {K Q I Param Gadget : Type}
    [Fintype I] {fin fin' : Fintype Q} {bits : Q → ℕ}
    (p saved : PlacedPack D Q bits K I d) (edge : p.pack.layout.Edge ↪ Fin ne)
    (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout)
    (tags : p.pack.layout.Tables (Entry Param Gadget)) (num : Gadget ↪ ℕ)
    (pred : p.pack.layout.Site → (ℕ → Bool) → Prop)
    (model : @TagModels D ne np Q fin bits Param Gadget p.pack.layout edge port old tags num pred)
    (dest : saved.pack.layout.Edge ↪ Fin nf) (cap : nf = ne)
    (names : HEq dest (CutCircuit.denseRows p.pack.layout edge)) :
    let storage := privateStorage p saved edge stored
    @TagModels D nf np Q fin' bits Param Gadget saved.pack.layout dest port
      (carryPrivatePrograms p saved edge stored (fin' := fin') old) (storage.tables tags) num
      (carryPred (Retains.store storage).site pred) := by
  subst saved
  subst nf
  have enum : fin' = fin := Subsingleton.elim _ _
  subst fin'
  obtain rfl := eq_of_heq names
  let _ := fin
  intro storage v
  let host := (Retains.store storage).site
  have agrees : carryPred host pred v = pred v := by
    funext g
    exact propext (carryPred_old host pred v g)
  rw [agrees]
  exact Site.Lineage.TagModel.dense (⟨p.pack.layout,tags⟩ : Pack D Q bits (Entry Param Gadget)) edge port v
    (old v) _ num (model v)

namespace Program

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)

/-- Child tags indexed by the same enumeration of original teams as the public replay. -/
abbrev ReplayInput (n : ℕ) (x : A n) := by
  letI : Fintype (Port k Team n) := Replay.batchFinite k Team n
  exact Tracked (Port k Team n) Param Gadget exp (view n x).pack.layout

/-- The public and private normalized updates use the same result histogram, row
injections and second sort. This includes the original work predicate at every retained host. -/
theorem savePrivatePrograms_tagModels (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (input : ∀ j, ReplayInput (k := k) (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (view := view) i.val (c j))
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (pred : ∀ j, (view i.val (c j)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ j, TagModels (view i.val (c j)).pack.layout (layout.edges i.val (c j)) (rows.ports i.val)
      (old j) (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team i.val) _ _ _ (input j)) num (pred j)) :
    let st := F.stage i c
    let state := F.advance i c q
    let save := namesStorage F store
    TagModels (view (i.val+1) state).pack.layout (layout.edges (i.val+1) state) (rows.ports (i.val+1))
      (F.savePrivatePrograms store rows (num ∘ pos) i c q old)
      (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team (i.val+1)) _ _ _
        (DenseReplay.move F y hy pos save i.val i.isLt c input q)) num
      (carryPred ((normalizedStage e st q).trans (Retains.store (save i c q))).site (fun v => pred v.1 v.2)) := by
  intro st state save
  let _ : Fintype (Port k Team i.val) := Replay.batchFinite k Team i.val
  let edge := store.number i c q
  let outPort := rows.ports (i.val+1)
  let fresh := st.privatePrograms e q old (rows.sites i c q) edge outPort (rows.seeds i) (num ∘ pos)
  let atStage := DenseReplay.stageOutput st input e y hy pos q
  let test := carryPred (normalizedStage e st q).site (fun v => pred v.1 v.2)
  have ports {nf : ℕ} (dest : (Fin k × Port k P i.val) ↪ Fin nf)
      (cap : nf = k*rows.nPort i.val)
      (ids : ∀ u, (dest u).val = (Parallel.portRows k (rows.ports i.val) u).val) :
      TagModels (st.result e q).pack.layout edge dest
        (st.privatePrograms e q old (rows.sites i c q) edge dest (rows.seeds i) (num ∘ pos)) atStage.tags num test := by
    subst nf
    obtain rfl : dest = Parallel.portRows k (rows.ports i.val) := DFunLike.ext _ _ fun u => Fin.ext (ids u)
    exact DenseReplay.stage_tagModels st input e y hy pos num q old (rows.sites i c q) edge
      (rows.ports i.val) (rows.seeds i) (fun j => layout.edges i.val (c j)) (layout.inputCap i c)
      (layout.inputRows i c) pred models
  have h := ports outPort (layout.portCap i) (layout.portRows i)
  have saved := carryPrivatePrograms_tagModels (fin' := portFintype (k := k) (P := P) (b := i.val+1)) (st.result e q) (view (i.val+1) state) edge outPort
    (store.stored i c q) fresh atStage.tags num test h (layout.edges _ state) (layout.savedCap i c q)
    (layout.savedRows i c q)
  dsimp only [test] at saved
  rw [carryPred_trans] at saved
  exact saved

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end
