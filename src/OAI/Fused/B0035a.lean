-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Lex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchRounds
section
/-!
# Simultaneous rounds of planar patch removal

A patch has an injective integer name list, obtained by sorting its vertex names.
In each round, select every candidate strictly preceding all *other* candidates
that meet it. The graph enters through the family of candidates on each
remaining vertex set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*}
variable (key : V ↪ ℕ)

/-- Lexicographic priority in the manuscript's patch rule. -/
def nameList (P : Finset V) : List ℕ := (P.map key).sort (· ≤ ·)

theorem nameList_injective : Function.Injective (nameList key) := by
  intro P Q h
  apply Finset.map_injective key
  simpa [nameList] using congrArg List.toFinset h

variable [DecidableEq V]

/-- The local minima in the intersection graph of the candidates. -/
def selected (C : Finset (Finset V)) : Finset (Finset V) :=
  C.filter fun P => ∀ Q ∈ C, ¬ Disjoint P Q → nameList key P ≤ nameList key Q

@[simp] theorem mem_selected {P : Finset V} {C : Finset (Finset V)} :
    P ∈ selected key C ↔
      P ∈ C ∧ ∀ Q ∈ C, ¬ Disjoint P Q → nameList key P ≤ nameList key Q :=
  Finset.mem_filter

theorem mem_selected_iff_precedes {P : Finset V} {C : Finset (Finset V)} :
    P ∈ selected key C ↔
      P ∈ C ∧ ∀ Q ∈ C, Q ≠ P → ¬ Disjoint P Q → nameList key P < nameList key Q := by
  rw [mem_selected]
  constructor
  · rintro ⟨hP, hmin⟩
    refine ⟨hP, fun Q hQ hne hmeet => lt_of_le_of_ne (hmin Q hQ hmeet) ?_⟩
    exact fun h => hne ((nameList_injective key h).symm)
  · rintro ⟨hP, hmin⟩
    refine ⟨hP, fun Q hQ hmeet => ?_⟩
    by_cases h : Q = P
    · subst Q
      exact le_rfl
    · exact (hmin Q hQ h hmeet).le

theorem selected_nonempty {C : Finset (Finset V)} (hC : C.Nonempty) :
    (selected key C).Nonempty := by
  obtain ⟨P, hP, hmin⟩ := C.exists_min_image (nameList key) hC
  exact ⟨P, (mem_selected key).2 ⟨hP, fun Q hQ _ => hmin Q hQ⟩⟩

theorem selected_disjoint {C : Finset (Finset V)} {P Q : Finset V}
    (hP : P ∈ selected key C) (hQ : Q ∈ selected key C) (hne : P ≠ Q) :
    Disjoint P Q := by
  obtain ⟨hPC, hPmin⟩ := (mem_selected key).1 hP
  obtain ⟨hQC, hQmin⟩ := (mem_selected key).1 hQ
  by_contra hmeet
  have hmeet' : ¬ Disjoint Q P := fun h => hmeet h.symm
  exact hne (nameList_injective key (le_antisymm (hPmin Q hQC hmeet) (hQmin P hPC hmeet')))

/-- Selection of a given candidate only inspects its intersecting candidates. -/
theorem mem_selected_congr {C D : Finset (Finset V)} {P : Finset V}
    (hP : P ∈ C ↔ P ∈ D) (hnear : ∀ Q, ¬ Disjoint P Q → (Q ∈ C ↔ Q ∈ D)) :
    P ∈ selected key C ↔ P ∈ selected key D := by
  simp only [mem_selected]
  exact and_congr hP ⟨fun h Q hQ hmeet => h Q ((hnear Q hmeet).2 hQ) hmeet,
    fun h Q hQ hmeet => h Q ((hnear Q hmeet).1 hQ) hmeet⟩

variable (candidates : Finset V → Finset (Finset V))

/-- The patches chosen on the induced graph on the remaining vertices. -/
def roundSelected (R : Finset V) : Finset (Finset V) := selected key (candidates R)

/-- Delete the union of the selected patches simultaneously. -/
def nextRemaining (R : Finset V) : Finset V := R \ (roundSelected key candidates R).biUnion id

/-- The vertices present after the first `t` rounds. -/
def residual (R : Finset V) : ℕ → Finset V
  | 0 => R
  | t + 1 => nextRemaining key candidates (residual R t)

@[simp] theorem residual_zero (R : Finset V) : residual key candidates R 0 = R := rfl

@[simp] theorem residual_succ (R : Finset V) (t : ℕ) :
    residual key candidates R (t + 1) = nextRemaining key candidates (residual key candidates R t) :=
  rfl

theorem nextRemaining_subset (R : Finset V) : nextRemaining key candidates R ⊆ R :=
  Finset.sdiff_subset

theorem residual_antitone (R : Finset V) : Antitone (residual key candidates R) :=
  antitone_nat_of_succ_le fun _ => nextRemaining_subset key candidates _

/-- The chronologically ordered families of simultaneously removed patches. -/
def patchRounds (R : Finset V) : ℕ → List (Finset (Finset V))
  | 0 => []
  | t + 1 => roundSelected key candidates R :: patchRounds (nextRemaining key candidates R) t

theorem residual_next (R : Finset V) (t : ℕ) :
    residual key candidates (nextRemaining key candidates R) t = residual key candidates R (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (nextRemaining key candidates) ih

@[simp] theorem length_patchRounds (R : Finset V) (n : ℕ) : (patchRounds key candidates R n).length = n := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih => simp [patchRounds, ih]

theorem mem_patchRounds {R : Finset V} {B : Finset (Finset V)} {n : ℕ} :
    B ∈ patchRounds key candidates R n ↔
      ∃ t < n, B = roundSelected key candidates (residual key candidates R t) := by
  induction n generalizing R with
  | zero => simp [patchRounds]
  | succ n ih =>
    simp only [patchRounds, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨t+1, Nat.succ_lt_succ ht, (residual_next key candidates R t) ▸ h⟩
    · rintro ⟨_ | t, ht, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, Nat.lt_of_succ_lt_succ ht, (residual_next key candidates R t).symm ▸ h⟩

variable (hsound : ∀ ⦃R P⦄, P ∈ candidates R → P.Nonempty ∧ P ⊆ R)
    (hexists : ∀ ⦃R⦄, R.Nonempty → (candidates R).Nonempty)

include hsound in
theorem roundSelected_sound {R P : Finset V} (hP : P ∈ roundSelected key candidates R) :
    P.Nonempty ∧ P ⊆ R := hsound ((mem_selected key).1 hP).1

include hsound hexists in
theorem nextRemaining_ssubset {R : Finset V} (hR : R.Nonempty) :
    nextRemaining key candidates R ⊂ R := by
  obtain ⟨P, hP⟩ := selected_nonempty key (hexists hR)
  have ⟨v, hv⟩ := (roundSelected_sound key candidates hsound hP).1
  apply Finset.sdiff_ssubset
  · intro u hu
    obtain ⟨Q, hQ, huQ⟩ := Finset.mem_biUnion.mp hu
    exact (roundSelected_sound key candidates hsound hQ).2 huQ
  · exact ⟨v, Finset.mem_biUnion.mpr ⟨P, hP, hv⟩⟩

include hsound hexists in
theorem residual_card_le (R : Finset V) (t : ℕ) :
    (residual key candidates R t).card ≤ R.card - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : (residual key candidates R t).Nonempty
    · have hd := Finset.card_lt_card (nextRemaining_ssubset key candidates hsound hexists h)
      rw [residual_succ]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, nextRemaining]

include hsound hexists in
/-- The graph is exhausted after at most `|R|` simultaneous rounds. -/
theorem residual_eq_empty {R : Finset V} {N : ℕ} (hN : R.card ≤ N) :
    residual key candidates R N = ∅ := by
  have h := residual_card_le key candidates hsound hexists R N
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.trans (by omega)))

/-- If a patch is selected in an earlier round, it misses every later residual. -/
theorem disjoint_later_residual {R P : Finset V} {t u : ℕ} (htu : t < u)
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) :
    Disjoint P (residual key candidates R u) := by
  refine Finset.disjoint_left.mpr fun v hv hvr => ?_
  have h := residual_antitone key candidates R htu hvr
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨P, hP, hv⟩)

/-- The vertex was removed exactly when some round's selected patch contained it. -/
theorem mem_residual_iff {v : V} (R : Finset V) (n : ℕ) :
    v ∈ residual key candidates R n ↔ v ∈ R ∧
      ∀ t < n, ∀ P ∈ roundSelected key candidates (residual key candidates R t), v ∉ P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [residual_succ, nextRemaining, Finset.mem_sdiff, ih]
    simp only [Finset.mem_biUnion, id_eq, not_exists, not_and]
    constructor
    · rintro ⟨⟨hvr, hold⟩, hnew⟩
      refine ⟨hvr, fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · exact hold t h
      · exact hnew
    · rintro ⟨hvr, h⟩
      exact ⟨⟨hvr, fun t ht => h t (Nat.lt_succ_of_lt ht)⟩, h n (Nat.lt_succ_self n)⟩

include hsound in
/-- A vertex shared by two selected patches identifies both the round and the patch. -/
theorem removal_unique {R P Q : Finset V} {v : V} {t u : ℕ}
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) (hvP : v ∈ P)
    (hQ : Q ∈ roundSelected key candidates (residual key candidates R u)) (hvQ : v ∈ Q) :
    (u, Q) = (t, P) := by
  obtain hlt | rfl | hgt := lt_trichotomy u t
  · have hd := disjoint_later_residual key candidates hlt hQ
    exact (Finset.disjoint_left.mp hd hvQ ((roundSelected_sound key candidates hsound hP).2 hvP)).elim
  · have heq : Q = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (selected_disjoint key hQ hP hne) hvQ hvP
    rw [heq]
  · have hd := disjoint_later_residual key candidates hgt hP
    exact (Finset.disjoint_left.mp hd hvP ((roundSelected_sound key candidates hsound hQ).2 hvQ)).elim

include hsound hexists in
/-- Every original vertex belongs to a unique pair (round, patch), with rounds
numbered from zero. -/
theorem existsUnique_removal {R : Finset V} {v : V} (hv : v ∈ R) :
    ∃! b : ℕ × Finset V, b.1 < R.card ∧
      b.2 ∈ roundSelected key candidates (residual key candidates R b.1) ∧ v ∈ b.2 := by
  classical
  have hn : v ∉ residual key candidates R R.card := by
    rw [residual_eq_empty key candidates hsound hexists le_rfl]
    exact Finset.notMem_empty _
  rw [mem_residual_iff, not_and] at hn
  obtain ⟨t, ht, P, hP, hvP⟩ : ∃ t < R.card,
      ∃ P ∈ roundSelected key candidates (residual key candidates R t), v ∈ P := by
    simpa using hn hv
  refine ⟨(t,P), ⟨ht, hP, hvP⟩, ?_⟩
  rintro ⟨u, Q⟩ ⟨_, hQ, hvQ⟩
  exact removal_unique key candidates hsound hP hvP hQ hvQ

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchPartition
section
/-! # Removing connected patches with small edge boundary

Edges carry distinct identifiers, allowing parallel edges and loops. Boundaries
count identifiers, with both orientations admitted. The existence of candidates
in induced subgraphs is the input supplied by the planar separator argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

/-- The simple graph underlying a list of oriented edge endpoints. -/
def underlying (tail head : E → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)
  symm := by
    constructor
    rintro u v ⟨huv, e, he⟩
    exact ⟨huv.symm, e, he.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectivity is tested within the patch. -/
def Connected (tail head : E → V) (P : Finset V) : Prop :=
  ((underlying tail head).induce (P : Set V)).Connected

variable [DecidableEq V] [Fintype E]

/-- Edges leaving a patch in the graph induced by the remaining vertices. -/
def boundary (tail head : E → V) (R P : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    (tail e ∈ P ∧ head e ∈ R \ P) ∨ (head e ∈ P ∧ tail e ∈ R \ P)

/-- A candidate in one removal round. -/
def Candidate (tail head : E → V) (K : ℕ) (ε : ℝ) (R P : Finset V) : Prop :=
  P.Nonempty ∧ P ⊆ R ∧ Connected tail head P ∧ P.card ≤ K ∧
    ((boundary tail head R P).card : ℝ) ≤ ε * P.card

/-- The edges induced by `R` whose endpoints lie in distinct partition blocks. -/
noncomputable def crossing (tail head : E → V) (R : Finset V)
    (blocks : Finset (Finset V)) : Finset E := by
  classical
  exact Finset.univ.filter fun e =>
    tail e ∈ R ∧ head e ∈ R ∧ ¬ ∃ P ∈ blocks, tail e ∈ P ∧ head e ∈ P

/-- A complete removal history. The index records the resulting family of patches. -/
inductive Peeling (tail head : E → V) (K : ℕ) (ε : ℝ) :
    Finset V → Finset (Finset V) → Prop
  | empty : Peeling tail head K ε ∅ ∅
  | cons {R P blocks} : Candidate tail head K ε R P → Peeling tail head K ε (R \ P) blocks →
      Peeling tail head K ε R (insert P blocks)

/-- The separator consequence needed for repeated removal. -/
theorem exists_peeling (tail head : E → V) (K : ℕ) (ε : ℝ) (vertices : Finset V)
    (hc : ∀ R ⊆ vertices, R.Nonempty → ∃ P, Candidate tail head K ε R P) :
    ∃ blocks, Peeling tail head K ε vertices blocks := by
  suffices h : ∀ R ⊆ vertices, ∃ blocks, Peeling tail head K ε R blocks by
    exact h vertices (Finset.Subset.refl _)
  intro R
  induction R using Finset.strongInductionOn
  rename_i R ih
  intro hR
  rcases R.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, .empty⟩
  obtain ⟨P, hP⟩ := hc R hR hn
  have hstrict : R \ P ⊂ R := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    obtain ⟨v, hv⟩ := hP.1
    intro he
    have : v ∈ R \ P := by rw [he]; exact hP.2.1 hv
    exact (Finset.mem_sdiff.mp this).2 hv
  obtain ⟨blocks, hblocks⟩ := ih _ hstrict (Finset.sdiff_subset.trans hR)
  exact ⟨insert P blocks, .cons hP hblocks⟩

/-- Shrinking the ambient induced subgraph can only discard boundary edges. -/
theorem boundary_mono (tail head : E → V) (P : Finset V) {R S : Finset V} (h : R ⊆ S) :
    boundary tail head R P ⊆ boundary tail head S P := by
  intro e he
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at he ⊢
  exact he.imp (fun ⟨ht, hh, hp⟩ => ⟨ht, h hh, hp⟩) (fun ⟨hh, ht, hp⟩ => ⟨hh, h ht, hp⟩)

/-- A surviving, disjoint candidate still satisfies its removal budget later in that round. -/
theorem Candidate.shrink {tail head : E → V} {K : ℕ} {ε : ℝ} {R S P : Finset V}
    (hP : Candidate tail head K ε R P) (hS : S ⊆ R) (hPS : P ⊆ S) :
    Candidate tail head K ε S P :=
  ⟨hP.1, hPS, hP.2.2.1, hP.2.2.2.1,
    (Nat.cast_le.mpr (Finset.card_le_card (boundary_mono tail head P hS))).trans hP.2.2.2.2⟩

/-- At a removal step, every crossing edge is charged to the new patch or stays
a crossing edge of the remaining induced graph. -/
theorem crossing_insert_subset [DecidableEq E] (tail head : E → V) (R P : Finset V)
    (blocks : Finset (Finset V)) :
    crossing tail head R (insert P blocks) ⊆
      boundary tail head R P ∪ crossing tail head (R \ P) blocks := by
  classical
  intro e he
  simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨htR, hhR, hsep⟩ := he
  by_cases ht : tail e ∈ P
  · have hh : head e ∉ P := fun h => hsep ⟨P, Finset.mem_insert_self .., ht, h⟩
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl ⟨ht, Finset.mem_sdiff.mpr ⟨hhR, hh⟩⟩⟩)
  by_cases hh : head e ∈ P
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr ⟨hh, Finset.mem_sdiff.mpr ⟨htR, ht⟩⟩⟩)
  apply Finset.mem_union_right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨htR, ht⟩, Finset.mem_sdiff.mpr ⟨hhR, hh⟩, ?_⟩
  rintro ⟨Q, hQ, htQ, hhQ⟩
  exact hsep ⟨Q, Finset.mem_insert_of_mem hQ, htQ, hhQ⟩

/-- Every peeling partitions the original vertex set into disjoint, connected,
bounded-size pieces and cuts at most the total edge budget. -/
theorem Peeling.partition {tail head : E → V} {K : ℕ} {ε : ℝ}
    {R : Finset V} {blocks : Finset (Finset V)} (h : Peeling tail head K ε R blocks) :
    blocks.biUnion id = R ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K) ∧
      ((crossing tail head R blocks).card : ℝ) ≤ ε * R.card := by
  classical
  induction h with
  | empty =>
    simp [crossing]
  | @cons R P blocks hP _ ih =>
    rcases ih with ⟨hcover, hdisj, hsize, hbudget⟩
    have hblock : ∀ Q ∈ blocks, Q ⊆ R \ P := by
      intro Q hQ v hv
      rw [← hcover]
      exact Finset.mem_biUnion.mpr ⟨Q, hQ, hv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert, id_eq, hcover, Finset.union_sdiff_of_subset hP.2.1]
    · intro A hA B hB hne
      rw [Finset.mem_coe, Finset.mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun x hx hxB => (Finset.mem_sdiff.mp (hblock _ hB hxB)).2 hx
      · exact Finset.disjoint_left.mpr fun x hx hxP => (Finset.mem_sdiff.mp (hblock _ hA hx)).2 hxP
      · exact hdisj hA hB hne
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨hP.1, hP.2.2.1, hP.2.2.2.1⟩
      · exact hsize Q hQ
    · have hc : (R \ P).card + P.card = R.card := Finset.card_sdiff_add_card_eq_card hP.2.1
      have hcast : ((R \ P).card : ℝ) + (P.card : ℝ) = (R.card : ℝ) := by exact_mod_cast hc
      have hcut := (Finset.card_le_card (crossing_insert_subset tail head R P blocks)).trans
        (Finset.card_union_le _ _)
      calc
        ((crossing tail head R (insert P blocks)).card : ℝ) ≤
          (boundary tail head R P).card + ((crossing tail head (R \ P) blocks).card : ℝ) := by
            exact_mod_cast hcut
        _ ≤ ε * P.card + ε * (R \ P).card := add_le_add hP.2.2.2.2 hbudget
        _ = ε * R.card := by rw [← mul_add, add_comm, hcast]

/-- A family of small-boundary candidates in every nonempty remainder yields
a partition with the global crossing-edge estimate. -/
theorem exists_partition (tail head : E → V) (K : ℕ) (ε : ℝ) (vertices : Finset V)
    (hc : ∀ R ⊆ vertices, R.Nonempty → ∃ P, Candidate tail head K ε R P) :
    ∃ blocks : Finset (Finset V),
      blocks.biUnion id = vertices ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K) ∧
      ((crossing tail head vertices blocks).card : ℝ) ≤ ε * vertices.card := by
  obtain ⟨blocks, h⟩ := exists_peeling tail head K ε vertices hc
  exact ⟨blocks, h.partition⟩

/-- Linearize one simultaneous round. Monotonicity of the edge boundary makes
every other chosen patch remain admissible when the first is removed. -/
theorem Peeling.prependRound {tail head : E → V} {K : ℕ} {ε : ℝ}
    (chosen : Finset (Finset V)) (R : Finset V) {blocks : Finset (Finset V)}
    (hdisj : (chosen : Set (Finset V)).PairwiseDisjoint id)
    (hc : ∀ P ∈ chosen, Candidate tail head K ε R P)
    (hrest : Peeling tail head K ε (R \ chosen.biUnion id) blocks) :
    Peeling tail head K ε R (chosen ∪ blocks) := by
  classical
  induction chosen using Finset.induction_on generalizing R with
  | empty => simpa using hrest
  | @insert P chosen hnot ih =>
    have hP := hc P (Finset.mem_insert_self ..)
    have hpair : (chosen : Set (Finset V)).PairwiseDisjoint id := by
      intro Q hQ T hT hne
      exact hdisj (Finset.mem_insert_of_mem hQ) (Finset.mem_insert_of_mem hT) hne
    have hnext : ∀ Q ∈ chosen, Candidate tail head K ε (R \ P) Q := by
      intro Q hQ
      have hQ' := hc Q (Finset.mem_insert_of_mem hQ)
      apply hQ'.shrink Finset.sdiff_subset
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hQ'.2.1 hx, ?_⟩
      have hd : Disjoint Q P := hdisj (Finset.mem_insert_of_mem hQ)
        (Finset.mem_insert_self ..) (fun h => hnot (h ▸ hQ))
      exact Finset.disjoint_left.mp hd hx
    have hrem : (R \ P) \ chosen.biUnion id = R \ (insert P chosen).biUnion id := by
      ext x
      simp only [Finset.biUnion_insert, id_eq, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [← hrem] at hrest
    rw [Finset.insert_union]
    exact .cons hP (ih _ hpair hnext hrest)

/-- All candidates on an induced vertex set. -/
noncomputable def candidatesOn (tail head : E → V) (K : ℕ) (ε : ℝ) (R : Finset V) :
    Finset (Finset V) := by
  classical
  exact R.powerset.filter (Candidate tail head K ε R)

@[simp] theorem mem_candidatesOn {tail head : E → V} {K : ℕ} {ε : ℝ} {R P : Finset V} :
    P ∈ candidatesOn tail head K ε R ↔ Candidate tail head K ε R P := by
  classical
  simp only [candidatesOn, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

/-- The union of all patch families selected by the deterministic round rule. -/
noncomputable def canonicalBlocks (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)
    (R : Finset V) (n : ℕ) : Finset (Finset V) :=
  ((patchRounds key (candidatesOn tail head K ε) R n).foldr (· ∪ ·) ∅)

/-- The lexicographic round algorithm realizes a complete peeling in at most
the number of vertices many rounds. -/
theorem canonical_peeling (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)
    (vertices : Finset V) (hc : ∀ R ⊆ vertices, R.Nonempty → ∃ P, Candidate tail head K ε R P)
    {n : ℕ} (hn : vertices.card ≤ n) :
    Peeling tail head K ε vertices (canonicalBlocks key tail head K ε vertices n) := by
  classical
  let C := candidatesOn tail head K ε
  have h : ∀ (m : ℕ) (R : Finset V), R ⊆ vertices → R.card ≤ m →
      Peeling tail head K ε R (canonicalBlocks key tail head K ε R m) := by
    intro m
    induction m with
    | zero =>
      intro R _ hcard
      have he : R = ∅ := Finset.card_eq_zero.mp (by omega)
      subst R
      exact .empty
    | succ m ih =>
      intro R hsub hcard
      let selectedR := roundSelected key C R
      let nextR := nextRemaining key C R
      have hsel : ∀ P ∈ selectedR, Candidate tail head K ε R P :=
        fun _ hp => mem_candidatesOn.mp ((mem_selected key).mp hp).1
      have hnext : nextR ⊆ R := Finset.sdiff_subset
      have hcard' : nextR.card ≤ m := by
        rcases R.eq_empty_or_nonempty with rfl | hnR
        · simp [nextR, nextRemaining]
        obtain ⟨P, hp⟩ := hc R hsub hnR
        obtain ⟨Q, hQ⟩ := selected_nonempty key (show (C R).Nonempty from ⟨P, mem_candidatesOn.mpr hp⟩)
        have hstrict : nextR ⊂ R := by
          refine Finset.sdiff_ssubset ?_ ?_
          · intro x hx
            obtain ⟨T, hT, hxt⟩ := Finset.mem_biUnion.mp hx
            exact (hsel _ hT).2.1 hxt
          · obtain ⟨x, hx⟩ := (hsel _ hQ).1
            exact ⟨x, Finset.mem_biUnion.mpr ⟨Q, hQ, hx⟩⟩
        have := Finset.card_lt_card hstrict
        omega
      exact Peeling.prependRound selectedR R (fun _ hP _ hQ hne => selected_disjoint key hP hQ hne)
        hsel (ih nextR (hnext.trans hsub) hcard')
  exact h n vertices (Finset.Subset.refl _) hn

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchCertificates
section
/-!
# Vertex certificates for simultaneous planar patch removal

Each vertex reports its one-based removal round and the least vertex name of
its patch. In round `t + 1` the verifier uses all vertices reporting a round
strictly greater than `t`. The checks force these reported residual sets to
coincide with the true residuals, even before exhaustion is known.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [DecidableEq V]
variable (key : V ↪ ℕ) (candidates : Finset V → Finset (Finset V))

/-- The label carried by all vertices removed in a given patch. -/
def leastName (P : Finset V) : ℕ :=
  if h : P.Nonempty then (P.map key).min' (h.map) else 0

/-- The vertex set that the reported removal times give after `t` rounds. -/
def reportedRemaining (R : Finset V) (record : V → ℕ × ℕ) (t : ℕ) : Finset V :=
  R.filter fun v => t < (record v).1

/-- A vertex performs its membership and minimum-name checks in each round up
to and including the round it reports. -/
def RecordsValid (R : Finset V) (N : ℕ) (record : V → ℕ × ℕ) : Prop :=
  (∀ v ∈ R, 0 < (record v).1 ∧ (record v).1 ≤ N) ∧
  ∀ v ∈ R, ∀ t < (record v).1,
    let B := roundSelected key candidates (reportedRemaining R record t)
    ((record v).1 = t + 1 ↔ ∃ P ∈ B, v ∈ P) ∧
      ∀ P ∈ B, v ∈ P → (record v).2 = leastName key P

variable {R : Finset V} {N : ℕ} {record : V → ℕ × ℕ}

/-- Induction on rounds recovers the actual remaining graph from accepted records. -/
theorem reportedRemaining_eq_of_valid (hc : RecordsValid key candidates R N record) (t : ℕ) :
    reportedRemaining R record t = residual key candidates R t := by
  induction t with
  | zero =>
    ext v
    exact Finset.mem_filter.trans ⟨And.left, fun hv => ⟨hv, (hc.1 v hv).1⟩⟩
  | succ t ih =>
    rw [residual_succ, ← ih, nextRemaining]
    ext v
    simp only [reportedRemaining, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨hv, ht⟩
      have ht' : t < (record v).1 := by omega
      exact ⟨⟨hv, ht'⟩, fun h => (by omega : (record v).1 ≠ t + 1) ((hc.2 v hv t ht').1.2 h)⟩
    · rintro ⟨⟨hv, ht⟩, hm⟩
      have hne : (record v).1 ≠ t + 1 := fun h => hm ((hc.2 v hv t ht).1.1 h)
      exact ⟨hv, by omega⟩

variable (hsound : ∀ ⦃S P⦄, P ∈ candidates S → P.Nonempty ∧ P ⊆ S)
    (hexists : ∀ ⦃S⦄, S.Nonempty → (candidates S).Nonempty)

include hsound in
/-- For every selected patch the checks force the two reported integers at each vertex. -/
theorem record_eq_of_valid (hc : RecordsValid key candidates R N record)
    {t : ℕ} {P : Finset V} {v : V}
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) (hvP : v ∈ P) :
    record v = (t + 1, leastName key P) := by
  have hvr := (roundSelected_sound key candidates hsound hP).2 hvP
  rw [← reportedRemaining_eq_of_valid key candidates hc t] at hP hvr
  obtain ⟨hvR, ht⟩ := Finset.mem_filter.mp hvr
  have h := hc.2 v hvR t ht
  exact Prod.ext (h.1.2 ⟨P,hP,hvP⟩) (h.2 P hP hvP)

include hsound hexists in
/-- Two valid certificates agree on every vertex of the input. -/
theorem recordsValid_unique {a b : V → ℕ × ℕ}
    (ha : RecordsValid key candidates R N a) (hb : RecordsValid key candidates R N b)
    (v : V) (hv : v ∈ R) : a v = b v := by
  obtain ⟨⟨t, P⟩, ⟨_, hP, hvP⟩, _⟩ := existsUnique_removal key candidates hsound hexists hv
  exact (record_eq_of_valid key candidates hsound ha hP hvP).trans
    (record_eq_of_valid key candidates hsound hb hP hvP).symm

include hsound in
private theorem mem_residual_until {v : V} {P : Finset V} {s : ℕ}
    (hP : P ∈ roundSelected key candidates (residual key candidates R s))
    (hvP : v ∈ P) (t : ℕ) : v ∈ residual key candidates R t ↔ t ≤ s := by
  refine ⟨fun hv => le_of_not_gt fun hst => ?_, fun hts => ?_⟩
  · exact Finset.disjoint_left.mp (disjoint_later_residual key candidates hst hP) hvP hv
  · exact residual_antitone key candidates R hts ((roundSelected_sound key candidates hsound hP).2 hvP)

include hsound hexists in
/-- The true removal time and least patch name give a valid certificate whenever
the allowed number of rounds is at least the initial number of vertices. -/
theorem exists_recordsValid (hN : R.card ≤ N) :
    ∃ record : V → ℕ × ℕ, RecordsValid key candidates R N record := by
  classical
  choose b hb using fun v : R => (existsUnique_removal key candidates hsound hexists v.property).exists
  let record (v : V) : ℕ × ℕ :=
    if h : v ∈ R then ((b ⟨v,h⟩).1 + 1, leastName key (b ⟨v,h⟩).2) else (0,0)
  have hrecord (v : V) (hv : v ∈ R) :
      record v = ((b ⟨v,hv⟩).1 + 1, leastName key (b ⟨v,hv⟩).2) := by simp [record, hv]
  have hsets (t : ℕ) : reportedRemaining R record t = residual key candidates R t := by
    ext v
    rw [reportedRemaining, Finset.mem_filter]
    by_cases hv : v ∈ R
    · obtain ⟨_, hP, hvP⟩ := hb ⟨v,hv⟩
      rw [hrecord v hv, mem_residual_until key candidates hsound hP hvP]
      exact (and_iff_right hv).trans Nat.lt_succ_iff
    · simp only [hv, false_and, false_iff]
      exact fun h => hv (residual_antitone key candidates R (Nat.zero_le t) h)
  refine ⟨record, ?_, ?_⟩
  · intro v hv
    rw [hrecord v hv]
    exact ⟨Nat.succ_pos _, (hb ⟨v,hv⟩).1.trans_le hN⟩
  · intro v hv t _
    dsimp only
    rw [hsets, hrecord v hv]
    let i : R := ⟨v,hv⟩
    obtain ⟨_, hP, hvP⟩ := hb i
    constructor
    · constructor
      · intro ht
        have h : (b i).1 = t := Nat.succ.inj ht
        exact ⟨(b i).2, h ▸ hP, hvP⟩
      · rintro ⟨Q, hQ, hvQ⟩
        have h := removal_unique key candidates hsound hP hvP hQ hvQ
        exact congrArg Nat.succ (congrArg Prod.fst h).symm
    · intro Q hQ hvQ
      have h := removal_unique key candidates hsound hP hvP hQ hvQ
      exact congrArg (leastName key) (congrArg Prod.snd h).symm

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchLocality
section
/-! # Locality of planar patch selection

The boundary tests inspect both endpoints of every incident edge, including
edges with the same endpoints. A radius of `2 * K + 1` therefore suffices to
decide whether a specified patch containing the root is selected in a round.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} {tail head : E → V}

/-- Distances between vertices of a connected patch are bounded by a simple
path inside it. -/
theorem Connected.edist_lt_card {P : Finset V} (hP : Connected tail head P)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    (underlying tail head).edist x y < P.card := by
  classical
  let G := underlying tail head
  obtain ⟨p, hp⟩ := SimpleGraph.Connected.exists_isPath hP ⟨x, hx⟩ ⟨y, hy⟩
  have hlen : p.length < P.card := by simpa using hp.length_lt
  have hdist := SimpleGraph.edist_le (p.map (SimpleGraph.Embedding.induce (G := G) (P : Set V)).toHom)
  rw [SimpleGraph.Walk.length_map] at hdist
  exact lt_of_le_of_lt hdist (by exact_mod_cast hlen)

/-- Every edge's two endpoints in the underlying graph have distance at most one. -/
theorem edist_endpoints_le_one (tail head : E → V) (e : E) :
    (underlying tail head).edist (tail e) (head e) ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : tail e = head e
  · exact Or.inr h
  · exact Or.inl ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩

/-- Agreement of two purported remaining vertex sets on a closed graph ball. -/
def AgreeOnBall (G : SimpleGraph V) (x : V) (n : ℕ) (R S : Finset V) : Prop :=
  ∀ y, G.edist x y ≤ n → (y ∈ R ↔ y ∈ S)

theorem AgreeOnBall.symm {G : SimpleGraph V} {x : V} {n : ℕ} {R S : Finset V}
    (h : AgreeOnBall G x n R S) : AgreeOnBall G x n S R :=
  fun y hy => (h y hy).symm

private theorem edist_le_add {G : SimpleGraph V} {x y z : V} {a b : ℕ}
    (hxy : G.edist x y ≤ a) (hyz : G.edist y z ≤ b) : G.edist x z ≤ (↑(a+b) : ℕ∞) := by
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add hxy hyz)

variable [DecidableEq V] [Fintype E]

/-- The edge boundary of a patch is determined by the remaining vertices one
step beyond the ball containing the patch. -/
theorem boundary_eq_of_agreeOnBall {x : V} {r : ℕ} {P R S : Finset V}
    (hP : ∀ y ∈ P, (underlying tail head).edist x y ≤ r)
    (h : AgreeOnBall (underlying tail head) x (r+1) R S) :
    boundary tail head R P = boundary tail head S P := by
  ext e
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hd := edist_endpoints_le_one tail head e
  have hrev := hd
  rw [SimpleGraph.edist_comm] at hrev
  have hh (ht : tail e ∈ P) := h (head e) (edist_le_add (b := 1) (hP _ ht) hd)
  have ht (hh : head e ∈ P) := h (tail e) (edist_le_add (b := 1) (hP _ hh) hrev)
  grind

/-- A candidate lying in the radius-`r` ball transfers to any remainder
agreeing out to radius `r+1`. -/
theorem Candidate.of_agreeOnBall {x : V} {K r : ℕ} {ε : ℝ} {P R S : Finset V}
    (hP : Candidate tail head K ε R P)
    (hball : ∀ y ∈ P, (underlying tail head).edist x y ≤ r)
    (h : AgreeOnBall (underlying tail head) x (r+1) R S) :
    Candidate tail head K ε S P := by
  refine ⟨hP.1, ?_, hP.2.2.1, hP.2.2.2.1, ?_⟩
  · intro y hy
    exact (h y ((hball y hy).trans (by exact_mod_cast Nat.le_succ r))).mp (hP.2.1 hy)
  · rw [← boundary_eq_of_agreeOnBall hball h]
    exact hP.2.2.2.2

/-- A candidate has intrinsic diameter strictly below its cardinality, so its
vertices lie within distance `K` of any one of them. -/
theorem Candidate.edist_le {K : ℕ} {ε : ℝ} {R P : Finset V}
    (hP : Candidate tail head K ε R P) {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    (underlying tail head).edist x y ≤ K :=
  (hP.2.2.1.edist_lt_card hx hy).le.trans (by exact_mod_cast hP.2.2.2.1)

omit [DecidableEq V] in
private theorem nameList_congr {key key' : V ↪ ℕ} {P : Finset V}
    (h : ∀ y ∈ P, key y = key' y) : nameList key P = nameList key' P := by
  have he : P.map key = P.map key' := by
    ext n
    simp only [Finset.mem_map]
    exact ⟨fun ⟨v, hv, hn⟩ => ⟨v, hv, (h v hv).symm.trans hn⟩,
      fun ⟨v, hv, hn⟩ => ⟨v, hv, (h v hv).trans hn⟩⟩
  simp only [nameList, he]

/-- The names used to compare two intersecting candidates lie within radius
`2K` of the vertex being checked. The remaining flags needed to count their
boundary edges lie within radius `2K+1`. -/
theorem roundSelected_congr_of_local_data {key key' : V ↪ ℕ} {K : ℕ} {ε : ℝ}
    {x : V} {P R S : Finset V} (hx : x ∈ P)
    (hnames : ∀ y, (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) → key y = key' y)
    (h : AgreeOnBall (underlying tail head) x (2*K+1) R S) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key' (candidatesOn tail head K ε) S := by
  have transfer {a b : V ↪ ℕ} {A B : Finset V}
      (hab : ∀ y, (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) → a y = b y)
      (hAB : AgreeOnBall (underlying tail head) x (2*K+1) A B)
      (hP : P ∈ roundSelected a (candidatesOn tail head K ε) A) :
      P ∈ roundSelected b (candidatesOn tail head K ε) B := by
    have hPC := mem_candidatesOn.mp ((mem_selected a).mp hP).1
    have hballP (y) (hy : y ∈ P) : (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) :=
      (hPC.edist_le hx hy).trans (by exact_mod_cast (by omega : K ≤ 2*K))
    apply (mem_selected b).mpr
    refine ⟨mem_candidatesOn.mpr (hPC.of_agreeOnBall hballP hAB), ?_⟩
    intro Q hQ hmeet
    have hQC := mem_candidatesOn.mp hQ
    obtain ⟨y, hyP, hyQ⟩ := Finset.not_disjoint_iff.mp hmeet
    have hballQ (z) (hz : z ∈ Q) : (underlying tail head).edist x z ≤ (↑(2*K) : ℕ∞) := by
      rw [two_mul]
      exact edist_le_add (hPC.edist_le hx hyP) (hQC.edist_le hyQ hz)
    rw [← nameList_congr (fun z hz => hab z (hballP z hz)),
      ← nameList_congr (fun z hz => hab z (hballQ z hz))]
    exact ((mem_selected a).mp hP).2 Q (mem_candidatesOn.mpr (hQC.of_agreeOnBall hballQ hAB.symm)) hmeet
  exact ⟨transfer hnames h, transfer (fun y hy => (hnames y hy).symm) h.symm⟩

/-- Agreement of the remaining vertices on the radius-`2K+1` ball preserves
the entire selected patch at the vertex. -/
theorem roundSelected_congr_of_agreeOnBall (key : V ↪ ℕ) {K : ℕ} {ε : ℝ}
    {x : V} {P R S : Finset V} (hx : x ∈ P)
    (h : AgreeOnBall (underlying tail head) x (2*K+1) R S) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key (candidatesOn tail head K ε) S :=
  roundSelected_congr_of_local_data hx (fun _ _ => rfl) h

/-- Running the round on just the observed ball computes the same selection
for every patch containing its center. -/
theorem roundSelected_iff_restrict_to_ball (key : V ↪ ℕ) {K : ℕ} {ε : ℝ}
    {x : V} {P R : Finset V} (hx : x ∈ P) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key (candidatesOn tail head K ε)
        (R.filter fun y => (underlying tail head).edist x y ≤ (↑(2*K+1) : ℕ∞)) := by
  classical
  apply roundSelected_congr_of_agreeOnBall key hx
  intro y hy
  exact ⟨fun hR => Finset.mem_filter.mpr ⟨hR, hy⟩, fun hR => (Finset.mem_filter.mp hR).1⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
section
/-! # Round priorities under injective vertex naming -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [DecidableEq V] (key : V ↪ ℕ)

omit [DecidableEq V] in
theorem nameList_map (P : Finset V) :
    nameList (Function.Embedding.refl ℕ) (P.map key) = nameList key P := by
  simp [nameList]

omit [DecidableEq V] in
theorem leastName_map (P : Finset V) :
    leastName (Function.Embedding.refl ℕ) (P.map key) = leastName key P := by
  classical
  by_cases h : P.Nonempty
  · simp [leastName,h,h.map]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, leastName]

theorem mem_selected_map_iff {C : Finset (Finset V)} {P : Finset V} :
    P.map key ∈ selected (Function.Embedding.refl ℕ) (C.image (Finset.map key)) ↔
      P ∈ selected key C := by
  have hmem {Q : Finset V} : Q.map key ∈ C.image (Finset.map key) ↔ Q ∈ C := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨w,hw,h⟩ => Finset.map_injective key h ▸ hw, fun h => ⟨_,h,rfl⟩⟩
  rw [mem_selected,mem_selected,hmem]
  apply and_congr_right
  intro _
  constructor
  · intro h Q hQ hd
    simpa only [nameList_map] using h (Q.map key) (hmem.mpr hQ)
      (fun hd' => hd ((Finset.disjoint_map key).mp hd'))
  · intro h Q hQ hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hQ
    simpa only [nameList_map] using h q hq (fun hd' => hd ((Finset.disjoint_map key).mpr hd'))

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchPruneAlgebra
section
/-!
# Contractions of one- and two-input tables

These identities implement pruning a labelled tree by summing a constant branch and
absorbing linear maps into a neighbouring vertex. All dimensions may vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

abbrev LinTable (K : Type*) (q i : ℕ) := Fin q → Fin i → K
abbrev TriTable (K : Type*) (q i j : ℕ) := Fin q → Fin i → Fin j → K

variable {K : Type*} [CommSemiring K] {q i j k l p : ℕ}

def linEval (M : LinTable K q i) (v : Fin i → K) (o : Fin q) : K :=
  ∑ a, M o a * v a

def triEval (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) (o : Fin q) : K :=
  ∑ a, ∑ b, B o a b * v a * w b

def linComp (M : LinTable K q i) (N : LinTable K i j) : LinTable K q j :=
  fun o a ↦ ∑ c, M o c * N c a

def linId (q : ℕ) : LinTable K q q :=
  fun o a ↦ if a = o then 1 else 0

def triLeftScalar (B : TriTable K q i j) (v : Fin i → K) : LinTable K q j :=
  fun o b ↦ ∑ a, B o a b * v a

def triRightScalar (B : TriTable K q i j) (w : Fin j → K) : LinTable K q i :=
  fun o a ↦ ∑ b, B o a b * w b

def triPrecomp (B : TriTable K q i j) (M : LinTable K i k) (N : LinTable K j l) :
    TriTable K q k l :=
  fun o a b ↦ ∑ c, ∑ d, B o c d * M c a * N d b

def triPostcomp (M : LinTable K p q) (B : TriTable K q i j) : TriTable K p i j :=
  fun o a b ↦ ∑ t, M o t * B t a b

theorem linEval_comp (M : LinTable K q i) (N : LinTable K i j) (v : Fin j → K) :
    linEval (linComp M N) v = linEval M (linEval N v) := by
  funext o
  simp only [linEval, linComp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[simp] theorem linEval_id (v : Fin q → K) : linEval (linId q) v = v := by
  funext o
  simp [linEval, linId, ite_mul]

theorem triEval_leftScalar (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) :
    linEval (triLeftScalar B v) w = triEval B v w := by
  funext o
  simp only [linEval, triLeftScalar, triEval, Finset.sum_mul]
  exact Finset.sum_comm

theorem triEval_rightScalar (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) :
    linEval (triRightScalar B w) v = triEval B v w := by
  funext o
  simp only [linEval, triRightScalar, triEval, Finset.sum_mul, mul_right_comm]

theorem triEval_precomp (B : TriTable K q i j) (M : LinTable K i k) (N : LinTable K j l)
    (v : Fin k → K) (w : Fin l → K) :
    triEval (triPrecomp B M N) v w = triEval B (linEval M v) (linEval N w) := by
  funext o
  simp only [triEval, triPrecomp, linEval, Finset.sum_mul, Finset.mul_sum]
  let coeff (ab : Fin k × Fin l) (cd : Fin i × Fin j) :=
    B o cd.1 cd.2 * M cd.1 ab.1 * N cd.2 ab.2 * v ab.1 * w ab.2
  calc
    _ = ∑ ab, ∑ cd, coeff ab cd := by simp only [Fintype.sum_prod_type, coeff]
    _ = ∑ cd, ∑ ab, coeff ab cd := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, coeff]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      simp only [mul_comm, mul_left_comm]

theorem triEval_postcomp (M : LinTable K p q) (B : TriTable K q i j)
    (v : Fin i → K) (w : Fin j → K) :
    triEval (triPostcomp M B) v w = linEval M (triEval B v w) := by
  funext o
  simp only [triEval, triPostcomp, linEval, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  let coeff (ab : Fin i × Fin j) (t : Fin q) := M o t * (B t ab.1 ab.2 * (v ab.1 * w ab.2))
  calc
    _ = ∑ ab, ∑ t, coeff ab t := by simp only [Fintype.sum_prod_type, coeff]
    _ = ∑ t, ∑ ab, coeff ab t := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, coeff]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchPrune
section
/-! # Trivalent pruning of ordered patch tensor trees

Rooting at a distinguished boundary stub orders the children at each vertex.
A scalar subtree can be summed out. A unary table can be composed with the
adjacent table. The surviving branches retain their left-to-right boundary
labels, with one trivalent vertex for each binary branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} [CommSemiring K] {d : V → ℕ}

/-- A rooted ordered tensor tree with a free output wire of dimension `q`.
Each named stub exposes an input index of dimension `d v`. -/
inductive OrderedTensorTree (K : Type*) {V : Type*} (d : V → ℕ) : ℕ → Type _
  | scalar {q} (v : Fin q → K) : OrderedTensorTree K d q
  | stub {q} (v : V) (M : LinTable K q (d v)) : OrderedTensorTree K d q
  | unary {q i} (M : LinTable K q i) (left : OrderedTensorTree K d i) : OrderedTensorTree K d q
  | branch {q i j} (B : TriTable K q i j) (left : OrderedTensorTree K d i)
      (right : OrderedTensorTree K d j) : OrderedTensorTree K d q

/-- A stub has no internal table. Every table in the normalized representation has
three ports, including the output port at the root. -/
inductive TrivalentTree (K : Type*) {V : Type*} (d : V → ℕ) : ℕ → Type _
  | port (v : V) : TrivalentTree K d (d v)
  | branch {q i j} (B : TriTable K q i j) (left : TrivalentTree K d i)
      (right : TrivalentTree K d j) : TrivalentTree K d q

def boundaryValue (x : ∀ v, Fin (d v)) (v : V) (i : Fin (d v)) : K :=
  if i = x v then 1 else 0

namespace OrderedTensorTree

def labels : {q : ℕ} → OrderedTensorTree K d q → List V
  | _, .scalar _ => []
  | _, .stub v _ => [v]
  | _, .unary _ t => t.labels
  | _, .branch _ t u => t.labels ++ u.labels

def eval (x : ∀ v, Fin (d v)) : {q : ℕ} → OrderedTensorTree K d q → Fin q → K
  | _, .scalar v => v
  | _, .stub v M => linEval M (boundaryValue x v)
  | _, .unary M t => linEval M (t.eval x)
  | _, .branch B t u => triEval B (t.eval x) (u.eval x)

/-- A common dimension cap on all edge and stub indices. -/
def Bounded (m : ℕ) : {q : ℕ} → OrderedTensorTree K d q → Prop
  | q, .scalar _ => q ≤ m
  | q, .stub v _ => q ≤ m ∧ d v ≤ m
  | q, .unary _ t => q ≤ m ∧ t.Bounded m
  | q, .branch _ t u => q ≤ m ∧ t.Bounded m ∧ u.Bounded m

end OrderedTensorTree

namespace TrivalentTree

def labels : {q : ℕ} → TrivalentTree K d q → List V
  | _, .port v => [v]
  | _, .branch _ t u => t.labels ++ u.labels

def eval (x : ∀ v, Fin (d v)) : {q : ℕ} → TrivalentTree K d q → Fin q → K
  | _, .port v => boundaryValue x v
  | _, .branch B t u => triEval B (t.eval x) (u.eval x)

def vertices : {q : ℕ} → TrivalentTree K d q → ℕ
  | _, .port _ => 0
  | _, .branch _ t u => t.vertices + u.vertices + 1

def Bounded (m : ℕ) : {q : ℕ} → TrivalentTree K d q → Prop
  | _, .port v => d v ≤ m
  | q, .branch _ t u => q ≤ m ∧ t.Bounded m ∧ u.Bounded m

omit [CommSemiring K] in
theorem vertices_add_one_eq_length {q : ℕ} (t : TrivalentTree K d q) :
    t.vertices + 1 = t.labels.length := by
  induction t with
  | port v => rfl
  | branch B t u ht hu => simp only [vertices, labels, List.length_append]; omega

end TrivalentTree

/-- Intermediate normalization with one unapplied matrix at the root. -/
inductive Pruned (K : Type*) {V : Type*} (d : V → ℕ) (q : ℕ) : Type _
  | scalar (v : Fin q → K) : Pruned K d q
  | tree {i} (M : LinTable K q i) (t : TrivalentTree K d i) : Pruned K d q

namespace Pruned

def labels {q : ℕ} : Pruned K d q → List V
  | .scalar _ => []
  | .tree _ t => t.labels

def eval {q : ℕ} (x : ∀ v, Fin (d v)) : Pruned K d q → Fin q → K
  | .scalar v => v
  | .tree M t => linEval M (t.eval x)

def Bounded {q : ℕ} (m : ℕ) : Pruned K d q → Prop
  | .scalar _ => True
  | .tree _ t => t.Bounded m

def post {q i : ℕ} (M : LinTable K q i) : Pruned K d i → Pruned K d q
  | .scalar v => .scalar (linEval M v)
  | .tree A t => .tree (linComp M A) t

def fuse {q i j : ℕ} (B : TriTable K q i j) : Pruned K d i → Pruned K d j → Pruned K d q
  | .scalar v, .scalar w => .scalar (triEval B v w)
  | .scalar v, .tree A u => .tree (linComp (triLeftScalar B v) A) u
  | .tree A t, .scalar w => .tree (linComp (triRightScalar B w) A) t
  | .tree A t, .tree D u => .tree (linId q) (.branch (triPrecomp B A D) t u)

theorem labels_post {q i : ℕ} (M : LinTable K q i) (t : Pruned K d i) :
    (post M t).labels = t.labels := by cases t <;> rfl

theorem labels_fuse {q i j : ℕ} (B : TriTable K q i j) (t : Pruned K d i) (u : Pruned K d j) :
    (fuse B t u).labels = t.labels ++ u.labels := by
  cases t <;> cases u <;> simp [fuse, labels, TrivalentTree.labels]

theorem eval_post {q i : ℕ} (x : ∀ v, Fin (d v)) (M : LinTable K q i) (t : Pruned K d i) :
    (post M t).eval x = linEval M (t.eval x) := by
  cases t <;> simp [post, eval, linEval_comp]

theorem eval_fuse {q i j : ℕ} (x : ∀ v, Fin (d v)) (B : TriTable K q i j)
    (t : Pruned K d i) (u : Pruned K d j) :
    (fuse B t u).eval x = triEval B (t.eval x) (u.eval x) := by
  cases t <;> cases u <;> simp [fuse, eval, TrivalentTree.eval, linEval_comp,
    linEval_id, triEval_leftScalar, triEval_rightScalar, triEval_precomp]

theorem bounded_post {q i m : ℕ} (M : LinTable K q i) (t : Pruned K d i) :
    t.Bounded m → (post M t).Bounded m := by cases t <;> exact id

theorem bounded_fuse {q i j m : ℕ} (B : TriTable K q i j) (t : Pruned K d i) (u : Pruned K d j)
    (hq : q ≤ m) : t.Bounded m → u.Bounded m → (fuse B t u).Bounded m := by
  cases t <;> cases u <;> simp [fuse, Bounded, TrivalentTree.Bounded, hq]
  exact And.intro

end Pruned

namespace OrderedTensorTree

def prune : {q : ℕ} → OrderedTensorTree K d q → Pruned K d q
  | _, .scalar v => .scalar v
  | _, .stub v M => .tree M (.port v)
  | _, .unary M t => Pruned.post M (prune t)
  | _, .branch B t u => Pruned.fuse B (prune t) (prune u)

theorem labels_prune {q : ℕ} (t : OrderedTensorTree K d q) : (prune t).labels = t.labels := by
  induction t with
  | scalar | stub => rfl
  | unary _ _ ih => exact (Pruned.labels_post ..).trans ih
  | branch _ _ _ ih jh => exact (Pruned.labels_fuse ..).trans (congrArg₂ _ ih jh)

theorem eval_prune {q : ℕ} (t : OrderedTensorTree K d q) (x : ∀ v, Fin (d v)) :
    (prune t).eval x = t.eval x := by
  induction t with
  | scalar | stub => rfl
  | unary _ _ ih => exact (Pruned.eval_post ..).trans (congrArg _ ih)
  | branch _ _ _ ih jh => exact (Pruned.eval_fuse ..).trans (congrArg₂ _ ih jh)

theorem bounded_prune {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) :
    (prune t).Bounded m := by
  induction t with
  | scalar => trivial
  | stub v M => exact h.2
  | unary M t ih => exact Pruned.bounded_post _ _ (ih h.2)
  | branch B t u ih jh => exact Pruned.bounded_fuse _ _ _ h.1 (ih h.2.1) (jh h.2.2)

omit [CommSemiring K] in
theorem root_bounded {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) : q ≤ m := by
  cases t with
  | scalar => exact h
  | _ => exact h.1

/-- Contract every inactive subtree and suppress every unary vertex. Including the
distinguished output stub, the number of trivalent vertices is the number of
boundary stubs minus two. The same boundary assignment works before and after pruning. -/
theorem trivalent_pruning {q m : ℕ} (t : OrderedTensorTree K d q)
    (h : t.Bounded m) (hports : 2 ≤ t.labels.length) :
    ∃ u : TrivalentTree K d q, u.labels = t.labels ∧ u.Bounded m ∧
      u.vertices + 2 = t.labels.length + 1 ∧ ∀ x, u.eval x = t.eval x := by
  have hl := t.labels_prune
  have he := t.eval_prune
  have hb := t.bounded_prune h
  cases ht : prune t with
  | scalar v =>
    rw [ht] at hl
    change [] = t.labels at hl
    simp [← hl] at hports
  | tree M u =>
    rw [ht] at hl hb
    cases u with
    | port v =>
      change [v] = t.labels at hl
      simp [← hl] at hports
    | branch B l r =>
      let v := TrivalentTree.branch (triPostcomp M B) l r
      have hv : v.labels = t.labels := hl
      refine ⟨v, hv, ⟨t.root_bounded h, hb.2⟩, ?_, ?_⟩
      · have := v.vertices_add_one_eq_length
        rw [hv] at this
        omega
      · intro x
        specialize he x
        rw [ht] at he
        exact (triEval_postcomp M B _ _).trans he

end OrderedTensorTree
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end
