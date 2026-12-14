-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0119b
import Lemmata.FockCircuits.Families
import OAI.Fused.B0102x1
import Mathlib.Logic.Equiv.Fin.Basic

-- SOURCE OAI.Computability.BorderVNP.CrossingIntegral
section
/-!
# The two-wire identity with integral coefficients

Section 4.1 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses a wire carrying a subset of the modes, together with a wire carrying an element of
`Fin q`. The paper's energy is half the integer `doubledEnergy`. The shared index is a pair
consisting of a mode and an actual occupation state, which can serve as the state wire for
the next application of the identity.

The homogeneous dual family and marked-mode identity come from Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit Lemmata.FockCircuits.Families
open VPVNP.Crossing (cutoffCount IntegralCrossing integralCrossing_of_factors)
open scoped BigOperators

/-- A subset of modes of energy at most `E`, in the manuscript's half-integral units. -/
abbrev EnergyState (E : ℕ) := ↥(fullCutoff E)

/-- Conversion between the cutoffs used by the two papers. -/
theorem energyState_card (E : ℕ) : Fintype.card (EnergyState E) = cutoffCount (2 * E) :=
  (Fintype.card_coe _).trans (card_fullCutoff_eq_sum E)

/-- The wire labels are represented by distinct states of the same positive energy. One
choice works for every incoming state energy bound `E`. -/
structure WireStates (H q : ℕ) where
  /-- Twice the common energy of the states, also the number of mode labels. -/
  weight : ℕ
  /-- Positivity excludes the vacuum slice. -/
  positive : 0 < weight
  /-- The number of modes is at most `2H`. -/
  weight_le : weight ≤ 2 * H
  /-- Distinct wire labels select distinct occupation states. -/
  states : Fin q ↪ EnergyState H
  /-- All chosen states belong to the indicated homogeneous slice. -/
  energy_eq : ∀ i, doubledEnergy (states i).val = weight

/-- Pigeonholing the nonvacuum states into positive half-integral energy levels yields the
choice of states used by the crossing. -/
theorem exists_wireStates (H q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (WireStates H q) := by
  have hcount : stateCount H = cutoffCount (2 * H) := card_fullCutoff_eq_sum H
  obtain ⟨W, S, hW, hWH, hcard, hS⟩ := exists_homogeneous_family H q hH (by omega)
  let e := (Finset.equivFinOfCardEq hcard).symm
  let toState (s : ↥S) : EnergyState H :=
    ⟨s.val, mem_fullCutoff.mpr ((hS s.val s.property).le.trans hWH)⟩
  have inj : Function.Injective toState := fun _ _ h => Subtype.ext (congrArg (fun z : EnergyState H => z.val) h)
  exact ⟨⟨W, hW, hWH, e.toEmbedding.trans ⟨toState, inj⟩, fun i => hS _ (e i).property⟩⟩

namespace WireStates

variable {H q : ℕ} (w : WireStates H q) (E : ℕ)

/-- Regard the input labels as states in the common `E + H`-mode Fock space. -/
def labels : Fin q ↪ Index (E + H) :=
  w.states.trans (cutoffEmbedding (Nat.le_add_left H E))

private abbrev action : EnergyState E ↪ Index (E + H) := cutoffEmbedding (Nat.le_add_right E H)
private abbrev middle : EnergyState (E + H) ↪ Index (E + H) := cutoffEmbedding le_rfl

/-- Coefficients for the two cuts. Each entry is an integral fermionic mode matrix entry.
The reverse-cut sign is included in its left factor. -/
noncomputable def factors (reverse left : Bool) :
    Fin w.weight × EnergyState (E + H) → Fin q → EnergyState E → ℤ :=
  match reverse, left with
  | false, true => coefficientA ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | false, false => coefficientB ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | true, true => fun s i I => -sigma w.weight *
      coefficientC ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E)) s i I
  | true, false => coefficientD ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))

/-- Lemma 4.1 on actual occupation states. Both matrix products in (A.2) have the same
intermediate cutoff. The second product reverses the assignments of the two endpoint states. -/
theorem coefficient_identity (i j : Fin q) (I J : EnergyState E) :
    (∑ k, w.factors E false true k i I * w.factors E false false k j J) +
      (∑ k, w.factors E true true k i J * w.factors E true false k j I) =
      (if i = j then 1 else 0) * (if I = J then 1 else 0) := by
  have h := family_coefficient_identity ℤ (w.labels E) (action E) (middle (E := E)) w.positive
    w.energy_eq (cutoffEmbedding_energy _) (cutoffEmbedding_covers _) (by have := w.weight_le; omega)
    i j I J
  simp only [Int.cast_id] at h
  simp only [factors, mul_assoc, ← Finset.mul_sum]
  rw [neg_mul, ← sub_eq_add_neg, h]
  split_ifs <;> simp

end WireStates

/-- Numbered-wire form of the integral crossing in Section 4.1, ready for iteration.
There are `2H` mode labels after padding and `Q(E+H)` intermediate states on each cut. -/
theorem integralCrossing (H E q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (IntegralCrossing q (cutoffCount (2 * E))
      ((2 * H) * cutoffCount (2 * (E + H))) ((2 * H) * cutoffCount (2 * (E + H)))) := by
  obtain ⟨w⟩ := exists_wireStates H q hH hcap
  have hcard : Fintype.card (Fin w.weight × EnergyState (E + H)) ≤
      2 * H * cutoffCount (2 * (E + H)) := by
    rw [Fintype.card_prod, Fintype.card_fin, energyState_card]
    exact Nat.mul_le_mul_right _ w.weight_le
  exact integralCrossing_of_factors (Fintype.card_fin q) (energyState_card E) hcard hcard
    (w.factors E false true) (w.factors E false false)
    (w.factors E true true) (w.factors E true false) (w.coefficient_identity E)

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingStateIndex
section
/-!
# Indexing the shared occupation state

Section 4.2 numbers the subsets of odd mode weights below a budget. The numbering puts subsets
which omit the largest available mode first. Both directions use the include-or-exclude counts
computed by dynamic programming. `row` stores its counts in an array-backed `Vector`. A call
at `k` modes and budget `b` constructs `k + 1` rows of `b + 1` cells. Each cell needs at most
`k + 1` bits. Ranking or unranking makes at most one such call at each available mode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits
open VPVNP.Crossing (cutoffCount)

/-- The include-or-exclude specification. -/
private def completions : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => completions k b + if 2 * k + 1 ≤ b then completions k (b - (2 * k + 1)) else 0

/-- Counts at all residual budgets up to `B`, after processing modes below `k`. -/
def row (B : ℕ) : ℕ → Vector ℕ (B + 1)
  | 0 => Vector.replicate (B + 1) 1
  | k + 1 =>
    let prev := row B k
    Vector.ofFn fun b => prev[b.val] + if 2 * k + 1 ≤ b.val then
      prev[b.val - (2 * k + 1)]'(by omega) else 0

private theorem row_eq (B k : ℕ) (b : Fin (B + 1)) : (row B k)[b.val] = completions k b.val := by
  induction k generalizing b with
  | zero => simp [row, completions]
  | succ k ih =>
    rw [row, Vector.getElem_ofFn, completions, ih b]
    split_ifs with hb
    · exact congrArg (completions k b.val + ·) (ih ⟨_, by omega⟩)
    · rfl

/-- Number of subsets available at one residual budget, computed by tabulating rows. -/
def count (k b : ℕ) : ℕ := (row b k)[b]

private theorem count_eq (k b : ℕ) : count k b = completions k b := row_eq b k ⟨b, by omega⟩

private theorem count_zero (b : ℕ) : count 0 b = 1 := by rw [count_eq]; rfl

private theorem count_succ (k b : ℕ) : count (k + 1) b = count k b +
    if 2 * k + 1 ≤ b then count k (b - (2 * k + 1)) else 0 := by
  simp only [count_eq, completions]

/-- The count in a cell fits in at most `k + 1` binary digits. -/
theorem count_bound (k b : ℕ) : count k b ≤ 2 ^ k := by
  induction k generalizing b with
  | zero => rw [count_zero, pow_zero]
  | succ k ih =>
    rw [count_succ, pow_succ, Nat.mul_two]
    apply Nat.add_le_add (ih _) _
    split_ifs <;> first | exact ih _ | exact Nat.zero_le _

/-- Rank of a subset among the admissible subsets of the first `k` modes. -/
def rank : ℕ → ℕ → Finset ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, b, S =>
    if k ∈ S then count k b + rank k (b - (2 * k + 1)) (S.erase k) else rank k b S

/-- Decode a rank by testing each mode against the size of the branch which omits it. -/
def unrank : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | k + 1, b, r =>
    let skip := count k b
    if r < skip then unrank k b r else insert k (unrank k (b - (2 * k + 1)) (r - skip))

private def Admissible (k b : ℕ) (S : Finset ℕ) := S ⊆ Finset.range k ∧ doubledEnergy S ≤ b

private theorem pivot_absent {k b : ℕ} {S : Finset ℕ} (h : Admissible k b S) : k ∉ S :=
  fun hmem => Nat.lt_irrefl _ (Finset.mem_range.mp (h.1 hmem))

private theorem admissible_insert {k b : ℕ} {S : Finset ℕ}
    (hb : 2 * k + 1 ≤ b) (h : Admissible k (b - (2 * k + 1)) S) : Admissible (k+1) b (insert k S) := by
  constructor
  · rw [Finset.range_add_one]
    exact Finset.insert_subset_insert _ h.1
  · have he : doubledEnergy (insert k S) = 2*k+1 + doubledEnergy S :=
      Finset.sum_insert (pivot_absent h)
    have := h.2
    omega

private theorem admissible_erase {k b : ℕ} {S : Finset ℕ} (h : Admissible (k+1) b S) (hk : k ∈ S) :
    2 * k + 1 ≤ b ∧ Admissible k (b - (2 * k + 1)) (S.erase k) := by
  have he : doubledEnergy (S.erase k) + (2 * k + 1) = doubledEnergy S := S.sum_erase_add _ hk
  have := h.2
  refine ⟨by omega, ?_, by omega⟩
  intro i hi
  obtain ⟨hi', hiS⟩ := Finset.mem_erase.mp hi
  have := Finset.mem_range.mp (h.1 hiS)
  exact Finset.mem_range.mpr (by omega)

private theorem unrank_spec (k b r : ℕ) (hr : r < count k b) :
    Admissible k b (unrank k b r) ∧ rank k b (unrank k b r) = r := by
  induction k generalizing b r with
  | zero =>
    rw [count_zero] at hr
    simp [Admissible, unrank, rank, doubledEnergy, show r = 0 by omega]
  | succ k ih =>
    rw [unrank]
    by_cases hskip : r < count k b
    · rw [ite_eq_left hskip]
      obtain ⟨h, he⟩ := ih b r hskip
      exact ⟨⟨h.1.trans (Finset.range_mono (by omega)), h.2⟩, by rw [rank, ite_eq_right (pivot_absent h), he]⟩
    · rw [ite_eq_right hskip]
      rw [count_succ] at hr
      have hb : 2 * k + 1 ≤ b := by
        by_contra h
        rw [ite_eq_right h] at hr
        omega
      rw [ite_eq_left hb] at hr
      obtain ⟨h, he⟩ := ih (b - (2 * k + 1)) (r - count k b) (by omega)
      refine ⟨admissible_insert hb h, ?_⟩
      rw [rank, ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert (pivot_absent h), he]
      omega

private theorem rank_spec (k b : ℕ) (S : Finset ℕ) (h : Admissible k b S) :
    rank k b S < count k b ∧ unrank k b (rank k b S) = S := by
  induction k generalizing b S with
  | zero =>
    have hS : S = ∅ := Finset.subset_empty.mp h.1
    simp [rank, unrank, count_zero, hS]
  | succ k ih =>
    rw [rank, count_succ]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk]
      obtain ⟨hb, h'⟩ := admissible_erase h hk
      obtain ⟨hlt, he⟩ := ih _ _ h'
      rw [ite_eq_left hb]
      exact ⟨by omega, by simp [unrank, he, Finset.insert_erase hk]⟩
    · rw [ite_eq_right hk]
      have hs := h.1
      rw [Finset.range_add_one, Finset.subset_insert_iff_of_notMem hk] at hs
      obtain ⟨hlt, he⟩ := ih b S ⟨hs, h.2⟩
      exact ⟨by omega, by simp [unrank, hlt, he]⟩

private theorem state_admissible {E : ℕ} (S : EnergyState E) : Admissible E (2*E) S.val :=
  ⟨Finset.mem_powerset.mp (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property,
    mem_fullCutoff.mp S.property⟩

private def stateEquiv (E : ℕ) : EnergyState E ≃ Fin (count E (2*E)) where
  toFun S := ⟨rank E (2*E) S.val, (rank_spec _ _ _ (state_admissible S)).1⟩
  invFun r := ⟨unrank E (2*E) r.val, mem_fullCutoff.mpr (unrank_spec _ _ _ r.isLt).1.2⟩
  left_inv S := Subtype.ext (rank_spec _ _ _ (state_admissible S)).2
  right_inv r := Fin.ext (unrank_spec _ _ _ r.isLt).2

/-- The dynamic-programming count agrees with the number `Q(E)` in the crossing. -/
theorem count_eq_cutoff (E : ℕ) : count E (2*E) = cutoffCount (2*E) := by
  simpa only [Fintype.card_fin, energyState_card] using (Fintype.card_congr (stateEquiv E)).symm

/-- Executable rank/unrank equivalence for the final shared state wire. -/
def energyStateEquiv (E : ℕ) : EnergyState E ≃ Fin (cutoffCount (2*E)) :=
  (stateEquiv E).trans (finCongr (count_eq_cutoff E))

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusion
section
/-!
# Successively crossing a state wire with fresh equality wires

In §4.2 of *An explicit VNP family requires superpolynomial border circuit
size over every field*, each crossing keeps its orientation and its mode on
the cut. Only the occupation state changes. The two side tables below are
obtained by summing out the old state at each step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- A side receives exactly one terminal from each pair, selected by the
orientation of that crossing. Reversing the two inputs gives the other side. -/
def sideInputs {d q : ℕ} (bits : Fin d → Bool) (x y : Fin d → Fin q) :
    Fin d → Fin q := fun i => if bits i then x i else y i

private def localLeft {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.leftPlus (finProdFinEquiv (j,k)) a i
  else T.rightMinus (finProdFinEquiv (j,k)) a i

private def localRight {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.rightPlus (finProdFinEquiv (j,k)) a i
  else T.leftMinus (finProdFinEquiv (j,k)) a i

private theorem local_identity {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (x y : Fin q) (i h : Fin s) :
    ∑ b : Bool, ∑ j, ∑ k,
      localLeft T b (if b then x else y) j k i *
      localRight T b (if b then y else x) j k h =
      (if x = y then 1 else 0) * (if i = h then 1 else 0) := by
  have sums (f : Fin (M*t) → ℤ) :
      (∑ j, ∑ k, f (finProdFinEquiv (j,k))) = ∑ u, f u := by
    rw [← Fintype.sum_prod_type']
    exact finProdFinEquiv.sum_comp f
  rw [Fintype.sum_bool]
  simp only [localLeft, localRight, Bool.false_eq_true, ↓reduceIte]
  rw [show (∑ j, ∑ k, T.rightMinus (finProdFinEquiv (j,k)) y i *
    T.leftMinus (finProdFinEquiv (j,k)) x h) =
    ∑ k, T.leftMinus k x h * T.rightMinus k y i by
      simpa only [mul_comm] using sums (fun k => T.rightMinus k y i * T.leftMinus k x h)]
  exact congrArg (fun z => z + _) (sums (fun k => T.leftPlus k x i * T.rightPlus k y h))
    |>.trans (T.identity x y i h)

private theorem weight_contraction {q s M t : ℕ}
    (T : IntegralCrossing q s (M*t) (M*t)) (x y : Fin q) (a e : Fin s → ℤ) :
    ∑ b : Bool, ∑ j, ∑ k,
      (∑ i, a i * localLeft T b (if b then x else y) j k i) *
      (∑ h, e h * localRight T b (if b then y else x) j k h) =
      (if x = y then 1 else 0) * ∑ i, a i * e i := by
  let L b j k i := localLeft T b (if b then x else y) j k i
  let R b j k h := localRight T b (if b then y else x) j k h
  have commute {I J U V W : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype W]
      (f : I → J → U → V → W → ℤ) :
      (∑ i, ∑ j, ∑ u, ∑ v, ∑ w, f i j u v w) =
      ∑ v, ∑ w, ∑ i, ∑ j, ∑ u, f i j u v w := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : I × J × U) (z : V × W) => f p.1 p.2.1 p.2.2 z.1 z.2))
  change (∑ b, ∑ j, ∑ k, (∑ i, a i * L b j k i) * ∑ h, e h * R b j k h) = _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [commute]
  have aux b j k i h : a i * L b j k i * (e h * R b j k h) =
      (a i * e h) * (L b j k i * R b j k h) := by ring
  simp_rw [aux, ← Finset.mul_sum]
  dsimp only [L,R]
  simp_rw [local_identity]
  by_cases h : x = y <;> simp [h, mul_ite]

/-- Left or right side of an iterated crossing, with all intermediate states
summed internally. The cut exposes one mode per step and one final state. -/
def fusedSide {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (left : Bool) : (d : ℕ) → (Fin d → Bool) → (Fin d → Fin q) →
      (Fin d → Fin M) → Fin (s d) → ℤ
  | 0, _, _, _, _ => 1
  | d+1, b, x, j, k => ∑ i,
      fusedSide steps left d (Fin.tail b) (Fin.tail x) (Fin.tail j) i *
      (if left then localLeft else localRight) (steps d) (b 0) (x 0) (j 0) k i

private theorem sum_cons {A : Type} [Fintype A] {d : ℕ} (f : (Fin (d+1) → A) → ℤ) :
    (∑ w, f w) = ∑ w : Fin d → A, ∑ a, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => A)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

/-- With the vacuum as initial state, the two side tables give an exact
integer decomposition of the product of all equality tensors. There are
`2^d` choices of sides and `M^d * s d` choices of the cut index. -/
theorem fusedSides_identity {q M : ℕ} {s : ℕ → ℕ} (vacuum : s 0 = 1)
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (d : ℕ) (x y : Fin d → Fin q) :
    (∑ b, ∑ j, ∑ k, fusedSide steps true d b (sideInputs b x y) j k *
      fusedSide steps false d b (sideInputs b y x) j k) =
      ∏ i, if x i = y i then 1 else 0 := by
  induction d with
  | zero => simp [fusedSide, vacuum]
  | succ d ih =>
    rw [sum_cons, Fin.prod_univ_succ]
    simp_rw [sum_cons (A := Fin M)]
    have commute (f : Bool → (Fin d → Fin M) → ℤ) :
        (∑ b, ∑ j, f b j) = ∑ j, ∑ b, f b j := Finset.sum_comm
    simp_rw [commute]
    simp only [fusedSide, ↓reduceIte, Bool.false_eq_true, sideInputs,
      Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
    simp_rw [weight_contraction]
    rw [← ih (fun i => x i.succ) (fun i => y i.succ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    rfl

/-- The local factor at a single vertex on one side. In the reverse cut the
old left state is paired with the new right terminal. -/
def sideFactor {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t) : ℤ :=
  (if left then localLeft else localRight) T b x j k i

/-- Open the local contraction as a single guess of the intermediate states,
followed by a product of independent single-crossing factors. States are in
order of increasing energy budget. The corresponding terminal indices occur
in reverse order because a new pair is added at the head. -/
theorem fusedSide_paths {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ t, IntegralCrossing q (s t) (M * s (t+1)) (M * s (t+1)))
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin q) (j : Fin d → Fin M)
    (k : Fin (s d)) :
    fusedSide steps left d b x j k =
      ∑ z : (i : Fin d) → Fin (s i.val), ∏ i : Fin d,
        sideFactor (steps i.val) left (b i.rev) (x i.rev) (j i.rev)
          (z i) (Fin.snoc (α := fun i : Fin (d+1) => Fin (s i.val)) z k i.succ) := by
  induction d with
  | zero => simp [fusedSide]
  | succ d ih =>
    rw [fusedSide, ← (Fin.snocEquiv (fun i : Fin (d+1) => Fin (s i.val))).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro old _
    rw [ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.rev_last, Fin.succ_last, Fin.rev_castSucc, Fin.tail_def]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (sideFactor (steps i.val) left (b i.rev.succ) (x i.rev.succ)
      (j i.rev.succ) (z i)) (Fin.snoc_castSucc (α := fun t : Fin (d+2) => Fin (s t.val)) k
        (fun t => Fin.snoc (α := fun t : Fin (d+1) => Fin (s t.val)) z old t) i.succ).symm

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionTables
section
/-!
# The integral side tables of the fused cut

Only the occupation-state numbering is supplied as an argument. A mode-state
pair, a sequence of modes, and the padded bridge word are all numbered by
mixed-radix arithmetic. Out-of-range mode or bridge codes give zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- Numbering of the states at each integral energy cutoff. -/
abbrev StateNumbering := ∀ E : ℕ, Fin (stateCountAt E) ≃ EnergyState E

private def extendByZero {r t : ℕ} (f : Fin r → ℤ) (k : Fin t) : ℤ :=
  if h : k.val < r then f ⟨k.val,h⟩ else 0

private theorem sum_extendByZero {r t : ℕ} (h : r ≤ t) (f g : Fin r → ℤ) :
    ∑ k : Fin t, extendByZero f k * extendByZero g k = ∑ k, f k * g k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_trunc (hf := fun k => by simp [extendByZero, Fin.natAdd])]
  simp [extendByZero]

/-- Section 4.1 coefficient with the `2H` mode padding and explicit
numbering of the state coordinates on the two adjacent cuts. -/
noncomputable def numberedFactor {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (reverse left : Bool) (u : Fin ((2*H)*stateCountAt (E+H)))
    (x : Fin q) (i : Fin (stateCountAt E)) : ℤ :=
  let jk := finProdFinEquiv.symm u
  extendByZero (fun j => w.factors E reverse left (j, num _ jk.2) x (num E i)) jk.1

private theorem numbered_contraction {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (r : Bool) (x y : Fin q) (i h : Fin (stateCountAt E)) :
    (∑ u, numberedFactor w num E r true u x i * numberedFactor w num E r false u y h) =
    ∑ jk, w.factors E r true jk x (num E i) * w.factors E r false jk y (num E h) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [numberedFactor, Equiv.symm_apply_apply]
  simp_rw [sum_extendByZero w.weight_le]
  exact (num (E+H)).sum_comp (fun K => ∑ j,
    w.factors E r true (j,K) x (num E i) * w.factors E r false (j,K) y (num E h))

private noncomputable def stepAt {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (E : ℕ) :
    IntegralCrossing q (stateCountAt E) ((2*H)*stateCountAt (E+H)) ((2*H)*stateCountAt (E+H)) := by
  refine ⟨numberedFactor w num _ false true, numberedFactor w num _ false false,
    numberedFactor w num _ true true, numberedFactor w num _ true false, ?_⟩
  intro x y i h
  rw [numbered_contraction, numbered_contraction, w.coefficient_identity]
  simp

private def transportStep {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t)) :
    IntegralCrossing q s (M*t') (M*t') := h ▸ T

private theorem sideFactor_transport {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t') :
    sideFactor (transportStep h T) left b x j i k = sideFactor T left b x j i (Fin.cast h.symm k) := by
  cases h
  rfl

/-- One numbered step uses the same wire-label slice at every incoming
energy. Its four arrays retain the actual coefficients from Appendix A. -/
noncomputable def numberedStep {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (d : ℕ) :
    IntegralCrossing q (stateCountAt (d*H)) ((2*H)*stateCountAt ((d+1)*H))
      ((2*H)*stateCountAt ((d+1)*H)) :=
  transportStep (congrArg stateCountAt (Nat.succ_mul d H).symm) (stepAt w num (d*H))

/-- Numbered next state interpreted at the cutoff used by the operator. -/
def nextState (num : StateNumbering) (d H : ℕ) (k : Fin (stateCountAt ((d+1)*H))) :
    EnergyState (d*H+H) := num _ (Fin.cast (congrArg stateCountAt (Nat.succ_mul d H)) k)

/-- Each factor in the opened state-path expansion is exactly one of the
four signed coefficient tables, with zero at unused mode codes. -/
theorem sideFactor_numbered {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (d : ℕ) (left b : Bool) (x : Fin q) (j : Fin (2*H))
    (i : Fin (stateCountAt (d*H))) (k : Fin (stateCountAt ((d+1)*H))) :
    sideFactor (numberedStep w num d) left b x j i k =
      if h : j.val < w.weight then w.factors (d*H) (!b) (if b then left else !left)
        (⟨j.val,h⟩, nextState num d H k) x (num _ i) else 0 := by
  rw [numberedStep, sideFactor_transport]
  cases left <;> cases b <;>
    change numberedFactor w num _ _ _ (finProdFinEquiv (j,_)) x i = _ <;>
    simp [numberedFactor, extendByZero, nextState]

private def cutNumbering (d M s : ℕ) :
    (Fin d → Fin M) × Fin s ≃ Fin (M^d*s) :=
  (finFunctionFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The ceiling in the manuscript accommodates every mixed-radix bridge code. -/
theorem cut_capacity (m d : ℕ) (hm : 0 < m) :
    (2*leastEnergy m)^d * stateCountAt (d*leastEnergy m) ≤ (2^m)^(bridgePorts m d) := by
  let H := leastEnergy m
  have hH : (0:ℝ) < H := by exact_mod_cast (leastEnergy_spec m).1
  have hq : (0:ℝ) < stateCountAt (d*H) := by exact_mod_cast cutoffCount_pos _
  have h := Nat.le_ceil ((d * Real.logb 2 (2*(H:ℝ)) + Real.logb 2 (stateCountAt (d*H))) / m)
  have hlog : Real.logb 2 (((2*H)^d * stateCountAt (d*H) : ℕ):ℝ) ≤ (m * bridgePorts m d : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.logb_mul (by positivity) hq.ne', Real.logb_pow, Nat.cast_mul, mul_comm (m:ℝ)]
    exact (div_le_iff₀ (by exact_mod_cast hm)).mp h
  have hp : (0:ℝ) < (((2*H)^d * stateCountAt (d*H):ℕ):ℝ) := by push_cast; positivity
  have hc := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mp hlog
  rw [Real.rpow_natCast] at hc
  rw [← pow_mul]
  exact_mod_cast hc

/-- The side tensor as a function of `d` terminal ports and `p₀` bridge ports.
The bridge word decodes to the old modes and final state, with unused words
sent to zero. -/
noncomputable def sideTable {m : ℕ} (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering)
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin (2^m))
    (u : Fin (bridgePorts m d) → Fin (2^m)) : ℤ :=
  extendByZero (fun i =>
    let jk := (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).symm i
    fusedSide (numberedStep w num) left d b x jk.1 jk.2) (finFunctionFinEquiv u)

/-- Section 4.2's antipodal tensor with the full cut padded to base-`2^m`
ports. Every one of the `2^d` summands uses the same port count. -/
theorem sideTable_identity {m : ℕ} (hm : 0 < m)
    (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering) (d : ℕ)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, sideTable w num true d b (sideInputs b x y) u *
      sideTable w num false d b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w num)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [sideTable]
  rw [finFunctionFinEquiv.sum_comp (fun i => _ * _), sum_extendByZero (cut_capacity m d hm)]
  rw [← (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

end Crossing

end BorderVNP
end Computability
end OAI
end
