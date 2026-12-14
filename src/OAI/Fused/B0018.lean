-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fintype

-- SOURCE OAI.Computability.BorderVNP.CrossingSelectorProfile
section
/-!
# Histogram wiring for a sum of network tensors

For a fixed histogram, each term has its own bank of copies. Within that
bank both ends of each cable use the increasing order of occurrences.
A binary selector specifies the word once and is copied on every spoke
from the origin. This section verifies the contraction of this wiring
in Definition 3.1 and Lemma 3.3 of the border-circuit manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- Copies assigned to the selected term. -/
def positions (w : Fin j → Fin A) (a : Fin A) : Finset (Fin j) :=
  Finset.univ.filter fun i => w i = a

/-- Multiplicity of each term in the selector word. -/
def histogram (w : Fin j → Fin A) (a : Fin A) : ℕ := (positions w a).card

/-- The external slots for term `a`, indexed in increasing occurrence order.
All internal ports of this term use the same ordinal indices. -/
def slots (w : Fin j → Fin A) (a : Fin A) {p : Fin A → ℕ} (h : histogram w = p) :
    Fin (p a) ≃o positions w a :=
  (positions w a).orderIsoOfFin (congrFun h a)

/-- The total width of any family of term cables is an integral linear
function of the specified histogram. -/
theorem cableWidth (w : Fin j → Fin A) {p : Fin A → ℕ} (h : histogram w = p)
    (width : Fin A → ℕ) :
    ∑ i, width (w i) = ∑ a, p a * width a := by
  subst p
  simpa [histogram, positions, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ w width).symm

/-- A fixed-width selector code using ordinary binary digits. -/
def encode (a : Fin A) : Fin (Nat.clog 2 A) → Fin 2 :=
  finFunctionFinEquiv.symm (a.castLE (Nat.le_pow_clog (by decide : 1 < 2) A))

/-- Reject a word if any block decodes to an unused term number. -/
def decode (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) : Option (Fin j → Fin A) :=
  if h : ∀ i, (finFunctionFinEquiv (s i)).val < A then
    some (fun i => ⟨_, h i⟩)
  else none

/-- Each word has a unique valid fixed-width bit encoding. -/
theorem decode_eq_some_iff (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    decode s = some w ↔ s = fun i => encode (w i) := by
  constructor
  · intro hs
    unfold decode at hs
    split at hs
    next h =>
      have heq := Option.some.inj hs
      funext i
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [encode] using congrArg Fin.val (congrFun heq i)
    next => contradiction
  · rintro rfl
    simp [decode, encode]

/-- Broadcast the same valid bit word from the origin to every terminal. -/
def broadcast (w : Fin j → Fin A) : P → Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun _ i => encode (w i)

/-- The origin checks equality of the selector spokes and decodes one of them. -/
def readSpokes [Fintype P] (first : P) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Option (Fin j → Fin A) :=
  if ∀ u, s u = s first then decode (s first) else none

/-- The origin accepts precisely one assignment of selector bits per word. -/
theorem readSpokes_eq_some_iff [Fintype P] (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    readSpokes first s = some w ↔ s = broadcast w := by
  constructor
  · intro h
    unfold readSpokes at h
    split at h
    next hs => exact funext fun u => (hs u).trans ((decode_eq_some_iff _ _).mp h)
    next => contradiction
  · rintro rfl
    rw [readSpokes, ite_eq_left (show ∀ u, broadcast w u = broadcast w first from fun _ => rfl)]
    exact (decode_eq_some_iff _ _).mpr rfl

open scoped Classical in
/-- Contraction over all binary spokes sums each word once, even when
some field-valued local weights cancel. Unused codes contribute zero. -/
theorem sum_readSpokes [Fintype P] {R : Type*} [AddCommMonoid R] (first : P)
    (weight : (Fin j → Fin A) → R) :
    (∑ s, (readSpokes first s).elim 0 weight) = ∑ w, weight w := by
  classical
  have heq (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
      (readSpokes first s).elim 0 weight =
        ∑ w : Fin j → Fin A, if s = broadcast w then weight w else 0 := by
    cases h : readSpokes first s with
    | none =>
      have hn (w : Fin j → Fin A) : s ≠ broadcast w := fun hs =>
        (by simpa [h] using (readSpokes_eq_some_iff first s w).2 hs)
      simp [hn]
    | some w =>
      have htest (u : Fin j → Fin A) : s = broadcast u ↔ w = u := by
        rw [← readSpokes_eq_some_iff first, h, Option.some.injEq]
      simp [htest]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

variable {X R : Type*} [CommSemiring R]

/-- With a fixed histogram each bank contracts its own internal assignments
using the external slots selected by the ordered occurrences. -/
def bankContraction {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) : R :=
  if h : histogram w = p then
    ∑ z : ∀ a, Fin (p a) → I a, ∏ a, ∏ i, table a (x (slots w a h i)) (z a i)
  else 0

/-- The contraction equals the ordinary product of the `j` selected
network tensors on their original external slots. -/
theorem bankContraction_eq {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) :
    bankContraction p x table w =
      if histogram w = p then ∏ i, ∑ z, table (w i) (x i) z else 0 := by
  classical
  unfold bankContraction
  split
  next h =>
    rw [← Fintype.prod_sum (fun (a : Fin A) (z : Fin (p a) → I a) =>
      ∏ i, table a (x (slots w a h i)) (z i))]
    calc
      _ = ∏ a, ∏ i, ∑ z, table a (x (slots w a h i)) z := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Fintype.prod_sum _).symm
      _ = ∏ a, ∏ i ∈ (positions w a), ∑ z, table (w i) (x i) z := by
        apply Finset.prod_congr rfl
        intro a _
        rw [← Finset.prod_coe_sort (positions w a) (fun i => ∑ z, table (w i) (x i) z)]
        apply Fintype.prod_equiv (slots w a h).toEquiv
        intro i
        have hw : w (slots w a h i) = a := (Finset.mem_filter.mp (slots w a h i).property).2
        exact congrArg (fun b => ∑ z, table b (x (slots w a h i)) z) hw.symm
      _ = _ := Finset.prod_fiberwise Finset.univ w _
  next => rfl

open scoped Classical in
/-- The histogram network, including all binary selector spokes and the
ordinal banks of internal assignments, realizes the profile tensor of
Definition 3.1 with no multiplicity factors. -/
theorem profileContraction [Fintype P] {I : Fin A → Type*} [∀ a, Fintype (I a)]
    (first : P) (p : Fin A → ℕ) (x : Fin j → X) (table : ∀ a, X → I a → R) :
    (∑ s, (readSpokes first s).elim 0 (bankContraction p x table)) =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, ∑ z, table (w i) (x i) z := by
  rw [sum_readSpokes]
  simp_rw [bankContraction_eq]
  rw [Finset.sum_filter]

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSelector
section
/-!
# Selector costs for the shortening from a border identity

In Lemma 3.3 the same fixed-width selector is sent from the center to each
of the `2 * D` terminals. A polynomial number of basis tensors, followed by
expansion of each tensor into at most `L ^ t` words, contributes only a
vanishing overhead per copy beyond the cost `2 * D * log₂ L`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- The stars-and-bars bound for degree-`t` basis terms is polynomial in `t`
for fixed positive coordinate dimension. -/
theorem basisCount_le_polynomial (t v : ℕ) (hv : 0 < v) :
    (t + v - 1).choose (v - 1) ≤ (t + 1) ^ v := by
  calc
    _ ≤ (t + v - 1 + 1 - (v - 1)) ^ (v - 1) := Nat.choose_le_sub_pow _ _
    _ = (t + 1) ^ (v - 1) := by congr 1; omega
    _ ≤ (t + 1) ^ v := Nat.pow_le_pow_right (by omega) (by omega)

/-- The equivalent degree-first count supplied by the span of tensor powers. -/
theorem powersCount_le_polynomial (v t : ℕ) (hv : 0 < v) :
    (v + t - 1).choose t ≤ (t + 1) ^ v := by
  rw [← Nat.choose_symm (show t ≤ v + t - 1 by omega),
    show v + t - 1 - t = v - 1 by omega, Nat.add_comm v t]
  exact basisCount_le_polynomial t v hv

/-- Number of selector bits for the expanded words, including the final
rounding to an integral cable width. -/
theorem selectorWidth_le (t v L : ℕ) (hL : 0 < L) :
    (Nat.clog 2 ((t + 1) ^ v * L ^ t) : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
  let A := (t + 1) ^ v * L ^ t
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by dsimp [A]; positivity)
  have hceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ))
    (show 1 ≤ (A : ℝ) by exact_mod_cast hA))).le
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natCeil_logb_natCast] at hceil
  simpa [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_mul
    (by positivity : (((t : ℝ) + 1) ^ v) ≠ 0) (by positivity : ((L : ℝ) ^ t) ≠ 0),
    Real.logb_pow] using hceil

/-- Per-copy logarithmic and rounding overhead tends to zero even with a
selector running separately to every terminal. -/
theorem selectorOverhead_tendsto (D v : ℕ) :
    Tendsto (fun t : ℕ => (2 * D * (v * Real.logb 2 ((t : ℝ) + 1) + 1)) / t)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℕ => Real.logb 2 t / t) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hshift := (Real.tendsto_logb_nat_add_one_sub_logb (b := 2)).mul hinv
  have hshifted : Tendsto (fun t : ℕ => Real.logb 2 ((t : ℝ) + 1) / t) atTop (𝓝 0) := by
    convert hshift.add hlog using 1
    · ext t
      ring
    · norm_num
  convert ((hshifted.const_mul (v : ℝ)).add hinv).const_mul (2 * (D : ℝ)) using 1
  · ext t
    ring
  · simp

/-- Inequality (3.1) pays for the data cables and all selector cables at
every sufficiently large tensor power, for any number of terms up to the
polynomial-times-exponential expansion bound. -/
theorem eventually_selector_strict_saving (D m L v : ℕ) (w : ℝ) (hL : 0 < L)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∀ᶠ t : ℕ in atTop, ∀ A ≤ (t + 1) ^ v * L ^ t,
      (t : ℝ) * w + 2 * D * (Nat.clog 2 A : ℝ) < t * (2 * D * m) := by
  have hgap : 0 < 2 * (D : ℝ) * m - (w + 2 * D * Real.logb 2 L) := sub_pos.mpr hsave
  filter_upwards [(selectorOverhead_tendsto D v).eventually_lt_const hgap,
    eventually_gt_atTop (0 : ℕ)] with t hbudget ht
  intro A hA
  have hwidth : (Nat.clog 2 A : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
    apply le_trans _ (selectorWidth_le t v L hL)
    exact_mod_cast Nat.clog_mono_right 2 hA
  have hdata := mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ 2 * (D : ℝ))
  have hbudget' := (div_lt_iff₀ (Nat.cast_pos.mpr ht : 0 < (t : ℝ))).mp hbudget
  linarith only [hdata, hbudget']

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingGeometry
section
/-!
# Displacing a junction on one side of a crossing

Section 4.4 moves a junction in the direction of the sum of its signed, orthogonal
terminals. The unchanged wires have unit length. Each bridge leaving the moved
junction, including the cut rank, now has length equal to the displacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped RealInnerProductSpace

variable {s D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Picking either antipode on each of a set of distinct coordinate axes gives orthonormal terminals. -/
theorem orthonormal_signed_terminals (axis : Fin s ↪ Fin D) (negative : Fin s → Bool) :
    Orthonormal ℝ fun i ↦ if negative i then -EuclideanSpace.single (axis i) (1 : ℝ)
      else EuclideanSpace.single (axis i) (1 : ℝ) := by
  have hbase : Orthonormal ℝ (fun i : Fin D ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  apply (hbase.comp axis axis.injective).orthonormal_of_forall_eq_or_eq_neg
  intro i
  cases negative i <;> simp

/-- Unit direction from the origin toward the selected terminals. -/
noncomputable def junctionDirection (u : Fin s → E) : E :=
  (Real.sqrt s)⁻¹ • ∑ i, u i

private theorem terminal_inner_sum (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, ∑ j, u j⟫ = 1 := by
  simpa only [one_smul] using hu.inner_right_fintype (fun _ ↦ (1 : ℝ)) i

/-- Each selected terminal has the same projection onto the displacement direction. -/
theorem terminal_inner_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, junctionDirection u⟫ = (Real.sqrt s)⁻¹ := by
  rw [junctionDirection, real_inner_smul_right, terminal_inner_sum u hu, mul_one]

/-- The orthonormality of the chosen terminals normalizes their sum by the square root of their count. -/
theorem norm_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s) :
    ‖junctionDirection u‖ = 1 := by
  have hsq : ‖∑ i, u i‖ ^ 2 = (s : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp [terminal_inner_sum u hu]
  have hnorm : ‖∑ i, u i‖ = Real.sqrt s :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg s)).symm)
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  rw [junctionDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hroot), hnorm,
    inv_mul_cancel₀ hroot.ne']

/-- Squared length of the wire from a terminal to the displaced junction. -/
theorem terminal_dist_displaced_sq (u : Fin s → E) (hu : Orthonormal ℝ u) (t : ℝ) (i : Fin s) :
    dist (u i) (t • junctionDirection u) ^ 2 = 1 - 2 * t / Real.sqrt s + t ^ 2 := by
  have hs : 0 < s := Fin.pos i
  rw [dist_eq_norm, norm_sub_sq_real, hu.1, real_inner_smul_right, terminal_inner_junctionDirection u hu,
    norm_smul, norm_junctionDirection u hu hs, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Total wire length after the selected junction moves. The first term counts the unchanged
terminal wires. The last term counts the moved bridges and the single rank index. -/
noncomputable def displacedCost (D : ℕ) (u : Fin s → E) (m b rankWidth t : ℝ) : ℝ :=
  ((2 * (D : ℝ) - s) * m) + m * ∑ i, dist (u i) (t • junctionDirection u) +
    (m * b + rankWidth) * dist (t • junctionDirection u) 0

/-- With the favorable choice of side from (4.4), moving its junction by
`0.04 / √D` saves at least `0.002 m` even after the rounded rank width is charged. -/
theorem displacedCost_le (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s)
    (hsD : s ≤ D) {m b rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : Real.sqrt D / 10 ≤ Real.sqrt s - b)
    (hrank : rankWidth ≤ 3 / 100 * m * Real.sqrt D) :
    displacedCost D u m b rankWidth (1 / (25 * Real.sqrt D)) ≤ 2 * D * m - m / 500 := by
  let t : ℝ := 1 / (25 * Real.sqrt D)
  have hD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hs.trans_le hsD)
  have hS : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  have ht : 0 < t := by dsimp [t]; positivity
  have hunit : t * Real.sqrt D = 1 / 25 := by dsimp [t]; field_simp
  have hsqrt : (s : ℝ) / Real.sqrt s = Real.sqrt s :=
    (div_eq_iff hS.ne').mpr (by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg s)])
  have hsq : t ^ 2 * (D : ℝ) = (1 / 25 : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg D), ← mul_pow, hunit]
  have hlen (i : Fin s) : dist (u i) (t • junctionDirection u) ≤
      1 - t / Real.sqrt s + t ^ 2 / 2 := by
    have he := terminal_dist_displaced_sq u hu t i
    rw [mul_div_assoc] at he
    nlinarith only [he, sq_nonneg (dist (u i) (t • junctionDirection u) - 1)]
  have htotal : ∑ i, dist (u i) (t • junctionDirection u) ≤
      (s : ℝ) * (1 - t / Real.sqrt s + t ^ 2 / 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (fun (i : Fin s) (_ : i ∈ Finset.univ) ↦ hlen i)
  have hquad : t ^ 2 * (s : ℝ) ≤ (1 / 25 : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hsD) (sq_nonneg t)).trans_eq hsq
  have hcost : (m * b + rankWidth) * t ≤ m * (Real.sqrt s - 7 / 100 * Real.sqrt D) * t := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    nlinarith only [hrank, mul_le_mul_of_nonneg_left hgap hm]
  have hmain : (s : ℝ) * (t / Real.sqrt s) = t * Real.sqrt s := by
    calc
      _ = t * ((s : ℝ) / Real.sqrt s) := by ring
      _ = _ := by rw [hsqrt]
  rw [displacedCost, show 1 / (25 * Real.sqrt D) = t from rfl, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, norm_junctionDirection u hu hs, mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left htotal hm, hcost,
    mul_le_mul_of_nonneg_left hquad hm, congrArg (m * ·) hmain, congrArg (m * ·) hunit]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingBudget
section
/-!
# Balanced cuts and the selector cost

In Section 4.4 the first crossing tensor has (D) terminal indices and (p)
bridge indices. A balanced cut splits these into two groups. Once (D ≥ 441),
the bound (p ≤ 1.05 √D) ensures that one group can pay for its bridge wires
after the junction moves. The final estimate also pays for broadcasting the
choice of a summand to all (2D) terminals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

private theorem bridge_le_twentieth {D p : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) : (p : ℝ) ≤ D / 20 := by
  have h : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  nlinarith only [hp, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (D : ℝ)),
    Real.mul_self_sqrt (Nat.cast_nonneg D)]

/-- Both groups in a balanced cut contain between thirty and seventy percent of the terminals. -/
theorem balanced_terminal_range {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    3 / 10 * (D : ℝ) ≤ s ∧ (s : ℝ) ≤ 7 / 10 * D := by
  have hlo' : (D : ℝ) + p ≤ 3 * (s + (b : ℝ)) := by exact_mod_cast hlo
  have hhi' : 3 * ((s : ℝ) + b) ≤ 2 * ((D : ℝ) + p) := by exact_mod_cast hhi
  have hb' : (b : ℝ) ≤ p := by exact_mod_cast hb
  have h := bridge_le_twentieth hD hp
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem balanced_sqrt_sum {D s r : ℝ} (hD : 0 < D) (h : s + r = D)
    (hs : 3 / 10 * D ≤ s) (hr : 3 / 10 * D ≤ r) :
    13 / 10 * Real.sqrt D < Real.sqrt s + Real.sqrt r := by
  have hs₀ : 0 ≤ s := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hprod : 2 / 5 * D ≤ Real.sqrt s * Real.sqrt r := by
    rw [← Real.sqrt_mul hs₀]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr),
      congrArg (D * ·) h, sq_nonneg D]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [hD, h, hprod, Real.sq_sqrt hD.le, Real.sq_sqrt hs₀, Real.sq_sqrt hr₀]

/-- Either a balanced group or its complement satisfies the displacement margin (4.4). -/
theorem balanced_cut_side {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hs : s ≤ D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    1 / 10 * Real.sqrt D ≤ Real.sqrt s - b ∨
      1 / 10 * Real.sqrt D ≤ Real.sqrt (D - s : ℕ) - (p - b : ℕ) := by
  obtain ⟨hlo', hhi'⟩ := balanced_terminal_range hD hp hb hlo hhi
  rw [Nat.cast_sub hs, Nat.cast_sub hb]
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h := balanced_sqrt_sum hd (show (s : ℝ) + (D - s) = D by ring) hlo' (by linarith)
  by_cases hside : 1 / 10 * Real.sqrt D ≤ Real.sqrt s - b
  · exact Or.inl hside
  · right
    linarith [Real.sqrt_nonneg (D : ℝ)]

/-- Rounding the rank index in (4.3) to an integral bit width costs at most one bit. -/
theorem rankBits_le {R m D : ℕ} (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    (Nat.clog 2 R : ℝ) ≤ 3 / 100 * m * Real.sqrt D := by
  rcases R with _ | R
  · simp
    positivity
  have hpos : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hrank
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  rw [← Real.natCeil_logb_natCast]
  have hr : 0 ≤ Real.logb 2 ((R + 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le R))
  have hc := Nat.ceil_lt_add_one hr
  linarith

/-- The term word broadcast in (3.1) costs less than the displacement saves. The
bound on the number of terms counts both the crossing choices and the balanced cuts. -/
theorem strict_selector_budget {m D p L : ℕ} {c₀ w : ℝ} (hm : 0 < m) (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D)
    (hc : 6 * c₀ ^ 2 < 1 / 500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m)
    (hL : L ≤ 2 ^ (D + (D + p))) (hLpos : 0 < L)
    (hw : w ≤ 2 * D * m - m / 500) :
    w + 2 * D * Real.logb 2 L < 2 * D * m := by
  have hpm : p ≤ D := by
    have h : (p : ℝ) ≤ D := by linarith [bridge_le_twentieth hD hp, Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  have hpow : (L : ℝ) ≤ (2 : ℝ) ^ (3 * D) := by
    exact_mod_cast hL.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show D + (D + p) ≤ 3 * D by omega))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < L by exact_mod_cast hLpos) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) hdir 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
  have hbudget := mul_lt_mul_of_pos_right hc (show (0 : ℝ) < m by exact_mod_cast hm)
  nlinarith only [hw, hbudget, hsq, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) D)]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingLayout
section
/-!
# A shortening layout for each balanced summand

The side containing the selected junction is a subset of the disjoint union of the
terminal and bridge indices. The wire length below counts both antipodes separately,
the crossing bridges incident to the moved junction, and the rank cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Terminal on the first side of a crossing with the prescribed orientation. Its
partner on the opposite side is the negative vector. -/
noncomputable def crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    EuclideanSpace ℝ (Fin D) :=
  if negative i then -EuclideanSpace.single i 1 else EuclideanSpace.single i 1

private theorem norm_crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    ‖crossingTerminal negative i‖ = 1 := by
  exact (orthonormal_signed_terminals (Function.Embedding.refl (Fin D)) negative).1 i

/-- Wire cost for a junction displaced to `z`. All other junctions are at the origin. -/
noncomputable def layoutCost (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (z : EuclideanSpace ℝ (Fin D)) (m rankWidth : ℝ) : ℝ :=
  m * ((∑ i, dist (-crossingTerminal negative i) 0) +
    (∑ i ∈ I.toLeftᶜ, dist (crossingTerminal negative i) 0) +
    ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z) +
    m * (∑ _ ∈ I.toRight, dist z 0) + rankWidth * dist z 0

private theorem layout_favorable_side (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (hD : 0 < D) {m rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : 1/10 * Real.sqrt D ≤ Real.sqrt I.toLeft.card - I.toRight.card)
    (hrank : rankWidth ≤ 3/100 * m * Real.sqrt D) :
    ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative I z m rankWidth ≤ 2 * D * m - m/500 := by
  let e := I.toLeft.orderIsoOfFin rfl
  let axis := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let u (i : Fin I.toLeft.card) := crossingTerminal negative (axis i)
  have hu : Orthonormal ℝ u := orthonormal_signed_terminals axis (negative ∘ axis)
  have hsD : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hs : 0 < I.toLeft.card := by
    by_contra! hn
    rw [show I.toLeft.card = 0 by omega, Nat.cast_zero, Real.sqrt_zero] at hgap
    have : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    linarith [Nat.cast_nonneg (α := ℝ) I.toRight.card]
  let t : ℝ := 1 / (25 * Real.sqrt D)
  let z := t • junctionDirection u
  refine ⟨z, ?_, ?_⟩
  · have hd : 1 ≤ Real.sqrt D := by
      exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt (show (1 : ℝ) ≤ D by exact_mod_cast hD))
    rw [show z = t • junctionDirection u from rfl, norm_smul, norm_junctionDirection u hu hs,
      Real.norm_eq_abs, abs_of_nonneg (by dsimp [t]; positivity), mul_one]
    exact (div_le_one (by positivity : 0 < 25 * Real.sqrt D)).mpr (by linarith)
  have hsave := displacedCost_le u hu hs hsD (b := I.toRight.card) hm (show Real.sqrt D / 10 ≤ _ by linarith) hrank
  have hsum : ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z = ∑ i, dist (u i) z := by
    rw [← Finset.sum_coe_sort]
    exact (e.toEquiv.sum_comp fun i ↦ dist (crossingTerminal negative i) z).symm
  have hc : ((I.toLeftᶜ.card : ℕ) : ℝ) = (D : ℝ) - I.toLeft.card := by
    simp [Finset.card_compl, Nat.cast_sub hsD]
  calc
    _ = displacedCost D u m I.toRight.card rankWidth t := by
      unfold layoutCost displacedCost
      rw [hsum]
      simp only [dist_zero_right, norm_neg, norm_crossingTerminal, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hc]
      change _ = (2 * D - I.toLeft.card) * m + m * (∑ i, dist (u i) z) + _ * ‖z‖
      ring
    _ ≤ _ := hsave

/-- For every balanced group cut in a crossing summand, one of the two groups can be
moved so that the complete layout saves `m/500` in wire length. Its rank cable
uses the integer number of bits needed to encode `R` possible states. -/
theorem balanced_layout_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ S : Finset (Fin D ⊕ Fin p), (S = I ∨ S = Iᶜ) ∧
      ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative S z m (Nat.clog 2 R) ≤
        2 * D * m - m/500 := by
  have hs : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hb : I.toRight.card ≤ p := by simpa using I.toRight.card_le_univ
  have hnum := balanced_cut_side hD hp hs hb
    (I.card_toLeft_add_card_toRight ▸ hlo) (I.card_toLeft_add_card_toRight ▸ hhi)
  have hwidth := rankBits_le hlarge hrank
  rcases hnum with h | h
  · exact ⟨I, Or.inl rfl, layout_favorable_side negative I (by omega) (Nat.cast_nonneg m) h hwidth⟩
  · have hl : Iᶜ.toLeft = I.toLeftᶜ := by ext i; simp
    have hr : Iᶜ.toRight = I.toRightᶜ := by ext i; simp
    rw [← show Iᶜ.toLeft.card = D - I.toLeft.card by simp [hl, Finset.card_compl],
      ← show Iᶜ.toRight.card = p - I.toRight.card by simp [hr, Finset.card_compl]] at h
    exact ⟨Iᶜ, Or.inr rfl, layout_favorable_side negative Iᶜ (by omega) (Nat.cast_nonneg m) h hwidth⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingNetwork
section
/-!
# Placed bit-cable networks with external ports

Each cable carries a word of a fixed integral width. Both endpoint tables
read the same word, and the contraction sums once over all cable words.
A vertex table can read only its incident cables and its own external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators

/-- A finite network layout in a Euclidean unit ball. Each external port is a bit bundle. -/
structure Network (D : ℕ) (P : Type*) (bits : P → ℕ) where
  /-- Local tensor sites. -/
  Site : Type
  /-- Internal cables. -/
  Edge : Type
  finiteSite : Fintype Site
  finiteEdge : Fintype Edge
  /-- Initial endpoint of an internal cable. -/
  src : Edge → Site
  /-- Final endpoint of an internal cable. -/
  dst : Edge → Site
  /-- Integral width of each internal cable. -/
  width : Edge → ℕ
  /-- Site at which an external port is attached. -/
  attach : P → Site
  /-- Euclidean position of each site. -/
  position : Site → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ v, ‖position v‖ ≤ 1

attribute [instance] Network.finiteSite Network.finiteEdge

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- The bit strings on all external ports. -/
abbrev Ports (bits : P → ℕ) := ∀ p, Fin (bits p) → Bool

/-- The internal indices of a contraction, shared by the two endpoints. -/
abbrev Network.Assignment (N : Network D P bits) := ∀ e : N.Edge, Fin (N.width e) → Bool

/-- Exactly the internal and external indices visible to each local tensor. -/
abbrev Network.Tables (N : Network D P bits) (K : Type*) :=
  ∀ v : N.Site,
    (∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool) →
    (∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) → K

/-- Restrict a whole assignment to the local table at a site. -/
def Network.read {K : Type*} (N : Network D P bits) (table : N.Tables K)
    (a : N.Assignment) (x : Ports bits) (v : N.Site) : K :=
  table v (fun e => a e.val) (fun p => x p.val)

/-- The tensor computed on the external ports by summing all internal words. -/
noncomputable def Network.value {K : Type*} [CommSemiring K] (N : Network D P bits)
    (table : N.Tables K) (x : Ports bits) : K := by
  classical
  exact ∑ a : N.Assignment, ∏ v : N.Site, N.read table a x v

/-- Total width-weighted Euclidean length of the internal cables. -/
noncomputable def Network.cost (N : Network D P bits) : ℝ :=
  ∑ e : N.Edge, (N.width e : ℝ) * dist (N.position (N.src e)) (N.position (N.dst e))

/-- Fixed placements of the external ports may coincide. -/
def Network.PlacedAt (N : Network D P bits) (place : P → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ p, N.position (N.attach p) = place p

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfileNetwork
section
/-!
# The fixed profile network

A selector cable runs from the origin to every terminal. Each terminal
sends the selected external blocks to the banks on zero-length cables.
The remaining cables are copies of the term cables, scaled by the term's
histogram entry. Sites, edge endpoints and positions are independent of
the word length and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Split a concatenation of equally long bit strings into its consecutive blocks. -/
def blocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Bool) where
  toFun x i q := x (finProdFinEquiv (i, q))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i q; simp

/-- Unpack a whole word of binary selectors into `j` fixed-width codes. -/
def spokeBlocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Fin 2) where
  toFun x i q := finTwoEquiv.symm (blocks x i q)
  invFun y := blocks.symm (fun i q => finTwoEquiv (y i q))
  left_inv x := by simp
  right_inv y := by simp

/-- External input for the `i`-th copy. -/
def externalBlock (x : Ports (fun p => j * bits p)) (i : Fin j) : Ports bits :=
  fun u => blocks (x u) i

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Physical layout of the histogram network. Only cable widths and the
external bundle size depend on the number of copies and histogram. -/
def network (j : ℕ) (p : Fin A → ℕ) : Network D P (fun u => j * bits u) where
  Site := Unit ⊕ P ⊕ (Σ a, (N a).Site)
  Edge := P ⊕ ((Fin A × P) ⊕ (Σ a, (N a).Edge))
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl _ => .inl ()
    | .inr (.inl (_, u)) => .inr (.inl u)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).src e⟩)
  dst
    | .inl u => .inr (.inl u)
    | .inr (.inl (a, u)) => .inr (.inr ⟨a, (N a).attach u⟩)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).dst e⟩)
  width
    | .inl _ => j * Nat.clog 2 A
    | .inr (.inl (a, u)) => p a * bits u
    | .inr (.inr ⟨a, e⟩) => p a * (N a).width e
  attach u := .inr (.inl u)
  position
    | .inl () => 0
    | .inr (.inl u) => place u
    | .inr (.inr ⟨a, v⟩) => (N a).position v
  in_ball
    | .inl () => by simp
    | .inr (.inl u) => hball u
    | .inr (.inr ⟨a, v⟩) => (N a).in_ball v

/-- All external ports occupy their prescribed locations. -/
theorem network_placedAt (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).PlacedAt place := fun _ => rfl

/-- Exact cost of the physical profile network, including the selector
spokes. The feeder cables have zero length. -/
theorem network_cost (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).cost =
      (j * Nat.clog 2 A : ℝ) * (∑ u, ‖place u‖) + ∑ a, (p a : ℝ) * (N a).cost := by
  classical
  have hplace (a : Fin A) (u : P) : (N a).position ((N a).attach u) = place u := hp a u
  unfold Network.cost
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp [hplace, Nat.cast_mul, ← Finset.mul_sum, mul_assoc]

/-- Cost bound using the paper's per-term cap and the unit-ball placement
of the terminals. -/
theorem network_cost_le (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ)
    (htotal : ∑ a, p a = j) (c : ℝ) (hc : ∀ a, (N a).cost ≤ c) :
    (network N place hball j p).cost ≤ j * (c + Fintype.card P * Nat.clog 2 A) := by
  rw [network_cost N place hball hp]
  have hnorm : ∑ u, ‖place u‖ ≤ (Fintype.card P : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => hball u)
  have hbank : ∑ a, (p a : ℝ) * (N a).cost ≤ (j : ℝ) * c := by
    calc
      _ ≤ ∑ a, (p a : ℝ) * c := by gcongr with a; exact hc a
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, htotal]
  have hsel := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (j : ℝ) * Nat.clog 2 A)
  linarith only [hsel, hbank]

/-- Classify every assignment of the layout into selector spokes, feeders
at the terminals, and copies of the original internal cable assignments. -/
def assignmentEquiv (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).Assignment ≃
      ((P → Fin j → Fin (Nat.clog 2 A) → Fin 2) ×
        (∀ a, Fin (p a) → Ports bits) × (∀ a, Fin (p a) → (N a).Assignment)) where
  toFun y := (fun u => spokeBlocks (y (.inl u)),
    (fun a i u => blocks (y (.inr (.inl (a, u)))) i,
     fun a i e => blocks (y (.inr (.inr ⟨a, e⟩))) i))
  invFun z
    | .inl u => spokeBlocks.symm (z.1 u)
    | .inr (.inl (a, u)) => blocks.symm (fun i => z.2.1 a i u)
    | .inr (.inr ⟨a, e⟩) => blocks.symm (fun i => z.2.2 a i e)
  left_inv y := by
    funext e
    rcases e with u | ⟨a, u⟩ | ⟨a, e⟩
    · exact spokeBlocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
  right_inv := by
    rintro ⟨s, f, z⟩
    simp

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingParallel
section
/-!
# Parallel products of placed networks

The indexed disjoint union of networks contracts to their ordinary tensor
product on separate external ports. Its length is the sum of the lengths of
the constituents. Multiplication by a scalar changes only one local table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators
variable {D : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Disjoint union of the sites, cables and external slots of the factors. -/
def parallel (N : I → Network D P bits) : Network D (I × P) (fun ip => bits ip.2) where
  Site := Σ i, (N i).Site
  Edge := Σ i, (N i).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (N e.1).src e.2⟩
  dst e := ⟨e.1, (N e.1).dst e.2⟩
  width e := (N e.1).width e.2
  attach ip := ⟨ip.1, (N ip.1).attach ip.2⟩
  position v := (N v.1).position v.2
  in_ball v := (N v.1).in_ball v.2

/-- Each constituent reads its own tagged cables and ports in the union. -/
def parallelTables (N : I → Network D P bits) (T : ∀ i, (N i).Tables K) :
    (parallel N).Tables K := fun v a x =>
  T v.1 v.2 (fun e => a ⟨⟨v.1, e.val⟩, e.property.imp
    (congrArg (Sigma.mk v.1)) (congrArg (Sigma.mk v.1))⟩)
    (fun p => x ⟨(v.1, p.val), congrArg (Sigma.mk v.1) p.property⟩)

/-- Independent tensor contraction is multiplication on disjoint external slots. -/
theorem parallel_value (N : I → Network D P bits) (T : ∀ i, (N i).Tables K)
    (x : Ports (fun ip : I × P => bits ip.2)) :
    (parallel N).value (parallelTables N T) x = ∏ i, (N i).value (T i) (fun p => x (i,p)) := by
  classical
  let e : (parallel N).Assignment ≃ (∀ i, (N i).Assignment) := Equiv.piCurry fun i (b : (N i).Edge) => Fin ((N i).width b) → Bool
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.prod_sigma

/-- Length is additive under independent parallel use of the cables. -/
theorem parallel_cost (N : I → Network D P bits) : (parallel N).cost = ∑ i, (N i).cost :=
  Fintype.sum_sigma _

/-- Parallel factors retain the locations of their external slots. -/
theorem parallel_placedAt (N : I → Network D P bits) {p : P → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ i, (N i).PlacedAt p) : (parallel N).PlacedAt (fun ip => p ip.2) := fun ip =>
  hp ip.1 ip.2

/-- Put the scalar at one local site without changing any cable. -/
noncomputable def scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K) :
    N.Tables K := by
  classical
  exact fun u a x => (if u = v then c else 1) * T u a x

/-- Scaling a single local table multiplies the whole tensor by that scalar. -/
theorem value_scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K)
    (x : Ports bits) : N.value (N.scaleTable v c T) x = c * N.value T x := by
  classical
  simp only [value, read, scaleTable, Finset.prod_mul_distrib, Finset.mul_sum]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingRebundle
section
/-!
# Combining the external bit strings of a parallel network

At each terminal, a local table reads the combined external port and forwards each block to
its original site. Every feeder has length zero when the copies share the terminal placement.
The sum over its words introduces no multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators

variable {D t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Network D (Fin t × P) (fun ip => bits ip.2))

/-- Add one terminal site per port and one internal feeder from it to each old port.
The reference copy supplies the terminal's position in the unit ball. -/
def rebundle (base : Fin t) : Network D P (fun p => t * bits p) where
  Site := N.Site ⊕ P
  Edge := N.Edge ⊕ (Fin t × P)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (Sum.inl ∘ N.src) (Sum.inr ∘ Prod.snd)
  dst := Sum.elim (Sum.inl ∘ N.dst) (Sum.inl ∘ N.attach)
  width := Sum.elim N.width (fun ip => bits ip.2)
  attach := Sum.inr
  position := Sum.elim N.position (fun p => N.position (N.attach (base, p)))
  in_ball := by rintro (v | p); exact N.in_ball v; exact N.in_ball (N.attach (base, p))

/-- The input to each of the old ports is its contiguous slice of the terminal word. -/
def portSlices (x : Ports (fun p => t * bits p)) : Ports (fun ip : Fin t × P => bits ip.2) :=
  fun ip k => x ip.2 (finProdFinEquiv (ip.1, k))

/-- The original sites read their old external input from their new feeders. Each new terminal
checks that all its feeder words agree with the respective slices of its external word. -/
noncomputable def rebundleTables {K : Type*} [Zero K] [One K] (base : Fin t)
    (table : N.Tables K) : (N.rebundle base).Tables K := by
  classical
  intro v
  cases v with
  | inl v =>
    exact fun e _ => table v
      (fun f => e ⟨Sum.inl f.val, f.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p => e ⟨Sum.inr p.val, Or.inr (congrArg Sum.inl p.property)⟩)
  | inr p =>
    exact fun e x => if ∀ i : Fin t, e ⟨Sum.inr (i, p), Or.inl rfl⟩ =
        fun k => x ⟨p, rfl⟩ (finProdFinEquiv (i, k)) then 1 else 0

/-- The rebundled network is attached to the same terminals. -/
theorem rebundle_placedAt (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).PlacedAt place :=
  fun p => hp (base, p)

/-- Feeder cables have coincident endpoints and contribute zero total length. -/
theorem rebundle_cost (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).cost = N.cost := by
  classical
  rw [cost]
  change (∑ e : N.Edge ⊕ (Fin t × P), _) = N.cost
  rw [Fintype.sum_sum_type]
  have h (ip) : N.position (N.attach ip) = place ip.2 := hp ip
  simp [rebundle, h, cost]

private def assignmentEquiv (base : Fin t) :
    (N.rebundle base).Assignment ≃ N.Assignment × Ports (fun ip : Fin t × P => bits ip.2) :=
  Equiv.sumPiEquivProdPi (fun e => Fin ((N.rebundle base).width e) → Bool)

private theorem rebundle_product {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) (a : N.Assignment) (z : Ports (fun ip : Fin t × P => bits ip.2)) :
    (∏ v, (N.rebundle base).read (N.rebundleTables base table)
      ((assignmentEquiv N base).symm (a, z)) x v) =
      if z = portSlices x then ∏ v, N.read table a z v else 0 := by
  classical
  change (∏ v : N.Site ⊕ P, _) = _
  erw [Fintype.prod_sum_type]
  have hin (v : N.Site) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inl v) = N.read table a z v := rfl
  have hout (p : P) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inr p) =
          if ∀ i : Fin t, z (i, p) = portSlices x (i, p) then (1 : K) else 0 := by
    unfold read rebundleTables
    dsimp only
    split <;> split <;> first | rfl | contradiction
  simp_rw [hin, hout]
  rw [Fintype.prod_boole]
  have h : (∀ p, ∀ i : Fin t, z (i, p) = portSlices x (i, p)) ↔ z = portSlices x :=
    ⟨fun hall => funext (fun ip => hall ip.2 ip.1), fun he _ _ => congrFun he _⟩
  by_cases he : z = portSlices x
  · simp [he]
  · simp [he, h.not.mpr he]

/-- Summing all feeder assignments forces the unique assignment of terminal slices,
so the contraction computes exactly the original tensor on those slices. -/
theorem rebundle_value {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) :
    (N.rebundle base).value (N.rebundleTables base table) x = N.value table (portSlices x) := by
  classical
  unfold value
  rw [← (assignmentEquiv N base).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [rebundle_product]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingJunctionSites
section
/-!
# Three-junction networks for the balanced crossing terms

There is one external site at each signed coordinate vector. The two factors
on the first side have separate junctions; the opposite side is a third
junction. The rank cable joins the first two and the padded state bridges
join their respective factors to the opposite side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Physical position of an antipodal external port. The second coordinate records its sign. -/
noncomputable def antipodalPosition (port : Fin D × Bool) : EuclideanSpace ℝ (Fin D) :=
  if port.2 then -EuclideanSpace.single port.1 1 else EuclideanSpace.single port.1 1

private theorem norm_antipodalPosition (port : Fin D × Bool) : ‖antipodalPosition port‖ = 1 := by
  cases port with | mk i sign => cases sign <;> simp [antipodalPosition]

/-- The first cut factor is identified by `true`, its complement by `false`.
`moveLeft` selects which of the two is placed at `z`. The opposite junction is at the origin. -/
noncomputable def junctionNetwork (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    Network D (Fin D × Bool) (fun _ ↦ m) where
  Site := (Fin D × Bool) ⊕ (Unit ⊕ Bool)
  Edge := (Fin D × Bool) ⊕ (Fin p ⊕ Unit)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl port => .inl port
    | .inr (.inl _) => .inr (.inl ())
    | .inr (.inr ()) => .inr (.inr true)
  dst
    | .inl (i,sign) => if sign = negative i then .inr (.inr (decide (.inl i ∈ I))) else .inr (.inl ())
    | .inr (.inl j) => .inr (.inr (decide (.inr j ∈ I)))
    | .inr (.inr ()) => .inr (.inr false)
  width
    | .inl _ => m
    | .inr (.inl _) => m
    | .inr (.inr ()) => Nat.clog 2 R
  attach port := .inl port
  position
    | .inl port => antipodalPosition port
    | .inr (.inl ()) => 0
    | .inr (.inr side) => if side = moveLeft then z else 0
  in_ball site := by
    rcases site with port | ⟨⟨⟩ | side⟩
    · exact (norm_antipodalPosition port).le
    · simp
    · change ‖if side = moveLeft then z else 0‖ ≤ 1
      split <;> simp_all

/-- Each external port remains at its prescribed signed coordinate, independent of the split and move. -/
theorem junctionNetwork_placedAt (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).PlacedAt antipodalPosition := fun _ ↦ rfl

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkSew
section
/-!
# Replacing subnetworks with arbitrary exterior factors

The cables between a subnetwork and its exterior become ordinary shared edges
when the two are sewn together. Every external index of the subnetwork is summed
once, even if several ports are attached at the same site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {I : Type} [Fintype I] {free : P → ℕ} {join : I → ℕ}

/-- Attach a network with ports `I` to the corresponding ports in an exterior
network. Every join gets its own shared cable, retaining both attachment sites. -/
def sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    Network D P free where
  Site := O.Site ⊕ G.Site
  Edge := I ⊕ (O.Edge ⊕ G.Edge)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun i => .inl (O.attach (.inr i))) <|
    Sum.elim (fun e => .inl (O.src e)) (fun e => .inr (G.src e))
  dst := Sum.elim (fun i => .inr (G.attach i)) <|
    Sum.elim (fun e => .inl (O.dst e)) (fun e => .inr (G.dst e))
  width := Sum.elim join (Sum.elim O.width G.width)
  attach p := .inl (O.attach (.inl p))
  position := Sum.elim O.position G.position
  in_ball := by rintro (v | v); exact O.in_ball v; exact G.in_ball v

/-- Combine the free indices of the exterior with the common joined indices. -/
def joinedPorts (x : Ports free) (s : Ports join) : Ports (Sum.elim free join)
  | .inl p => x p
  | .inr i => s i

variable {R : Type*} [CommSemiring R]

/-- Transport each local table to the sewn network by reading a joined port
from the shared cable at the appropriate endpoint. -/
def sewTables (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) : (O.sew G).Tables R := by
  intro v a x
  cases v with
  | inl v =>
    apply outer v
    · intro e
      exact a ⟨.inr (.inl e.val), e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · rintro ⟨p | i, hp⟩
      · exact x ⟨p, congrArg Sum.inl hp⟩
      · exact a ⟨.inl i, Or.inl (congrArg Sum.inl hp)⟩
  | inr v =>
    apply inner v
    · intro e
      exact a ⟨.inr (.inr e.val), e.property.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
    · intro i
      exact a ⟨.inl i.val, Or.inr (congrArg Sum.inr i.property)⟩

private def assignSplit (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).Assignment ≃ Ports join × (O.Assignment × G.Assignment) :=
  (Equiv.sumPiEquivProdPi _).trans <| Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi _)

/-- The contraction of the actual glued network factors into the two
subcontractions conditional on a single assignment to all joined ports. -/
theorem value_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ s : Ports join, O.value outer (joinedPorts x s) * G.value inner s := by
  classical
  let block := fun (z : Ports join × (O.Assignment × G.Assignment)) =>
    (∏ v, O.read outer z.2.1 (joinedPorts x z.1) v) * ∏ v, G.read inner z.2.2 z.1 v
  calc
    _ = ∑ z, block z := by
      apply Fintype.sum_equiv (assignSplit O G) _ _
      intro a
      change (∏ v : O.Site ⊕ G.Site, (O.sew G).read (O.sewTables G outer inner) a x v) = _
      refine (Fintype.prod_sum_type (fun v : O.Site ⊕ G.Site =>
        (O.sew G).read (O.sewTables G outer inner) a x v)).trans ?_
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        apply congrArg (outer v _)
        funext p
        rcases p with ⟨p | i, h⟩ <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      simp only [block, Network.value, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Substituting a finite sum of profile tensors under arbitrary external
connections is exact on every remaining free input. -/
theorem value_sew_sum {J : Type*} [Fintype J]
    (O : Network D (P ⊕ I) (Sum.elim free join)) (outer : O.Tables R)
    (G : Network D I join) (inner : G.Tables R)
    (profile : J → Network D I join) (table : ∀ j, (profile j).Tables R)
    (hid : ∀ s, G.value inner s = ∑ j, (profile j).value (table j) s)
    (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ j, (O.sew (profile j)).value (O.sewTables (profile j) outer (table j)) x := by
  classical
  simp only [value_sew, hid, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Cable cost is additive under attachment, including the widths and
distances of the hooks at the matching ports. -/
theorem cost_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).cost = (∑ i, (join i : ℝ) *
      dist (O.position (O.attach (.inr i))) (G.position (G.attach i))) + (O.cost + G.cost) := by
  unfold Network.cost
  change (∑ e : I ⊕ (O.Edge ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivision
section
/-!
# Subdividing ordinary wires and pinning padding in Proposition 7.2

Each hop of a chosen route has its own internal cable index. An equality table at each
intermediate position compares the words on the two adjacent hops. The new zero-padded
cables have unary zero pins at both endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Ordered interior positions on every chosen route, including routes with no interior site. -/
structure WireRoutes (N : Network D P bits) where
  /-- Number of inserted equality sites on each internal edge. -/
  interior : N.Edge → ℕ
  /-- Location of each equality site in the specified unit ball. -/
  place : (e : N.Edge) → Fin (interior e) → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- Distinct hops of the same original wire have distinct shared indices. -/
def subdivide : Network D P bits where
  Site := N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e))
  Edge := (e : N.Edge) × Fin (routes.interior e + 1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src j := Fin.cases (.inl (N.src j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  dst j := Fin.lastCases (.inl (N.dst j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  width j := N.width j.1
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun j ↦ (routes.place j.1 j.2).val)
  in_ball := by rintro (v | j); exact N.in_ball v; exact (routes.place j.1 j.2).property

/-- Extend an ordinary wire assignment by copying its word to every hop. -/
def hopLift (a : N.Assignment) : (N.subdivide routes).Assignment := fun j ↦ a j.1

/-- The first hop recovers the original wire's word. -/
def firstHop (z : (N.subdivide routes).Assignment) : N.Assignment := fun e ↦ z ⟨e, 0⟩

/-- Adjacent hop words agree at every inserted equality site. -/
def HopsAgree (z : (N.subdivide routes).Assignment) : Prop :=
  ∀ j : (e : N.Edge) × Fin (routes.interior e), z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩

/-- The local comparisons determine every hop from the first one. -/
theorem hopsAgree_iff (z : (N.subdivide routes).Assignment) :
    N.HopsAgree routes z ↔ z = N.hopLift routes (N.firstHop routes z) := by
  constructor
  · intro hz
    funext j
    rcases j with ⟨e, i⟩
    change z ⟨e, i⟩ = z ⟨e, 0⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz ⟨e, i⟩).symm.trans ih
  · intro hz j
    have h₁ := congrFun hz ⟨j.1, j.2.castSucc⟩
    have h₂ := congrFun hz ⟨j.1, j.2.succ⟩
    exact h₁.trans h₂.symm

/-- There is exactly one hop assignment above every original wire assignment. -/
theorem unique_hop_extension (a : N.Assignment) :
    ∃! z, N.HopsAgree routes z ∧ N.firstHop routes z = a := by
  refine ⟨N.hopLift routes a, ⟨fun _ ↦ rfl, rfl⟩, ?_⟩
  intro z hz
  exact ((N.hopsAgree_iff routes z).mp hz.1).trans (congrArg (N.hopLift routes) hz.2)

/-- Old sites read from their incident endpoint hop. Each inserted site is a binary equality
factor on consecutive hop words. A loop can read its source hop. -/
noncomputable def subdivideTables {K : Type*} [Zero K] [One K] (table : N.Tables K) :
    (N.subdivide routes).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    apply table v
    · intro e
      if h : N.src e.val = v then
        exact a ⟨⟨e.val, 0⟩, Or.inl (congrArg Sum.inl h)⟩
      else
        have hd := e.property.resolve_left h
        exact a ⟨⟨e.val, Fin.last _⟩, Or.inr (by simp [subdivide, hd])⟩
    · exact fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩
  | inr j =>
    exact if a ⟨⟨j.1, j.2.castSucc⟩, Or.inr (by simp [subdivide])⟩ =
      a ⟨⟨j.1, j.2.succ⟩, Or.inl (by simp [subdivide])⟩ then 1 else 0

variable {K : Type*} [CommSemiring K]

private theorem lifted_read (table : N.Tables K) (a : N.Assignment) (x : Ports bits) (v : N.Site) :
    (N.subdivide routes).read (N.subdivideTables routes table) (N.hopLift routes a) x (.inl v) =
      N.read table a x v := by
  change table v _ _ = table v _ _
  congr 1
  funext e
  by_cases he : N.src e.val = v <;> simp [he, hopLift]

private theorem hop_product (table : N.Tables K) (z : (N.subdivide routes).Assignment) (x : Ports bits) :
    (∏ v, (N.subdivide routes).read (N.subdivideTables routes table) z x v) =
      if N.HopsAgree routes z then ∏ v, N.read table (N.firstHop routes z) x v else 0 := by
  change (∏ v : N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e)), _) = _
  erw [Fintype.prod_sum_type]
  change _ * (∏ j : (e : N.Edge) × Fin (routes.interior e),
    if z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩ then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  by_cases hz : N.HopsAgree routes z
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_left hz, mul_one]
    apply Finset.prod_congr rfl
    intro v _
    conv_lhs => rw [(N.hopsAgree_iff routes z).mp hz]
    exact lifted_read N routes table _ x v
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_right hz, mul_zero]

/-- The routed network computes exactly the original tensor on every external port assignment,
over any commutative semiring, including a polynomial ring in the private entries. -/
theorem value_subdivide (table : N.Tables K) (x : Ports bits) :
    (N.subdivide routes).value (N.subdivideTables routes table) x = N.value table x := by
  classical
  unfold value
  simp_rw [hop_product]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (N.HopsAgree routes) = Finset.univ.image (N.hopLift routes) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨N.firstHop routes z, ((N.hopsAgree_iff routes z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact fun _ ↦ rfl
  have inj : Function.Injective (N.hopLift routes) :=
    fun _ _ he ↦ congrArg (N.firstHop routes) he
  rw [himg, Finset.sum_image inj.injOn]
  rfl

/-- Add the unused portions of directed cables. Every added word has two unary endpoint
factors at the requested locations, which may coincide with any other site positions. -/
def padCables {Q : Type} [Fintype Q] (extra : Q → ℕ)
    (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) : Network D P bits where
  Site := N.Site ⊕ (Q × Bool)
  Edge := N.Edge ⊕ Q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (.inl ∘ N.src) (fun q ↦ .inr (q, false))
  dst := Sum.elim (.inl ∘ N.dst) (fun q ↦ .inr (q, true))
  width := Sum.elim N.width extra
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun p ↦ (place p.1 p.2).val)
  in_ball := by rintro (v | p); exact N.in_ball v; exact (place p.1 p.2).property

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

/-- The original tables use their original words. A pad at either endpoint contributes one
precisely when the whole extra word is zero. -/
noncomputable def padTables (table : N.Tables K) : (N.padCables extra place).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    exact table v (fun e ↦ a ⟨.inl e.val, e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩)
  | inr p =>
    have incident : (N.padCables extra place).src (.inr p.1) = .inr p ∨
        (N.padCables extra place).dst (.inr p.1) = .inr p := by
      rcases p with ⟨p, b⟩; cases b; exact Or.inl rfl; exact Or.inr rfl
    exact if a ⟨.inr p.1, incident⟩ = fun _ ↦ false then 1 else 0

private def padAssignments : (N.padCables extra place).Assignment ≃ N.Assignment × Ports extra :=
  Equiv.sumPiEquivProdPi _

private theorem pad_product (table : N.Tables K) (a : N.Assignment) (pad : Ports extra)
    (x : Ports bits) : (∏ v, (N.padCables extra place).read (N.padTables extra place table)
      ((padAssignments N extra place).symm (a, pad)) x v) =
    if pad = (fun _ _ ↦ false) then ∏ v, N.read table a x v else 0 := by
  change (∏ v : N.Site ⊕ (Q × Bool), _) = _
  erw [Fintype.prod_sum_type]
  change (∏ v, N.read table a x v) * (∏ p : Q × Bool,
    if pad p.1 = fun _ ↦ false then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  have hc : (∀ p : Q × Bool, pad p.1 = fun _ ↦ false) ↔ pad = fun _ _ ↦ false :=
    ⟨fun h ↦ funext fun q ↦ h (q, false), fun h p ↦ congrFun h p.1⟩
  by_cases h : pad = fun _ _ ↦ false
  · simp only [ite_eq_left (hc.mpr h), ite_eq_left h, mul_one]
  · simp only [ite_eq_right (h ∘ hc.mp), ite_eq_right h, mul_zero]

/-- Both zero pins force exactly one possible word on each padding cable. Summing those
words preserves the network value even in positive characteristic. -/
theorem value_padCables (table : N.Tables K) (x : Ports bits) :
    (N.padCables extra place).value (N.padTables extra place table) x = N.value table x := by
  classical
  unfold value
  rw [← (padAssignments N extra place).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [pad_product]
  simp

/-- The complete layout with separate hop words, adjacent equality tests and zero padding
computes the original contraction on the same external input. -/
theorem value_routed_padded (table : N.Tables K) (x : Ports bits) :
    ((N.subdivide routes).padCables extra place).value
      ((N.subdivide routes).padTables extra place (N.subdivideTables routes table)) x =
      N.value table x :=
  (value_padCables ..).trans (N.value_subdivide routes table x)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCells
section
/-! # Contracting site boxes on a public grid

Proposition 7.2 retains every connection inside one cell in its private box. The only cable
records visible at other cells are the original edges joining distinct cells. This construction
realizes that operation for arbitrary bit widths and over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell)
variable (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Cross-cell cables have both of their ends in the public directory. -/
abbrev CrossingEdge := {e : N.Edge // cell (N.src e) ≠ cell (N.dst e)}

/-- A private cable lives in exactly one local box. -/
abbrev InsideEdge (c : Cell) := {e : N.Edge // cell (N.src e) = c ∧ cell (N.dst e) = c}

/-- Replace the fine sites by their cells, leaving just cross-cell cables exposed. -/
abbrev cellNetwork : Network D P bits where
  Site := Cell
  Edge := N.CrossingEdge cell
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := cell (N.src e.val)
  dst e := cell (N.dst e.val)
  width e := N.width e.val
  attach p := cell (N.attach p)
  position c := (position c).val
  in_ball c := (position c).property

/-- The bit assignments private to a particular cell. -/
abbrev InsideAssignment (c : Cell) := ∀ e : N.InsideEdge cell c, Fin (N.width e.val) → Bool

omit [Fintype Cell] [DecidableEq Cell] in
private theorem bothEnds {v : N.Site} {e : N.Edge} (c : Cell) (hv : cell v = c)
    (he : N.src e = v ∨ N.dst e = v) (same : cell (N.src e) = cell (N.dst e)) :
    cell (N.src e) = c ∧ cell (N.dst e) = c := by
  cases he with
  | inl h => exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  | inr h => exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

variable {R : Type*} [CommSemiring R]

/-- Inside a cell, sum all its private cable words once and read all exposed words at their
public endpoints. Only the tables of the fine vertices lying in this cell are used. -/
noncomputable def cellTables (table : N.Tables R) : (N.cellNetwork cell position).Tables R :=
  fun c boundary x =>
    ∑ localBits : N.InsideAssignment cell c,
    ∏ v : {v : N.Site // cell v = c},
      table v.val (fun e =>
        if same : cell (N.src e.val) = cell (N.dst e.val) then
          localBits ⟨e.val, N.bothEnds cell c v.property e.property same⟩
        else
          boundary ⟨⟨e.val, same⟩, by
            rcases e.property with h | h
            · exact Or.inl ((congrArg cell h).trans v.property)
            · exact Or.inr ((congrArg cell h).trans v.property)⟩)
        (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Assignments on the wires that remain exposed in the cell network. -/
abbrev CrossingAssignment := ∀ e : N.CrossingEdge cell, Fin (N.width e.val) → Bool

/-- Splitting all cable assignments into the public cables and the private cables of each
cell is a bijection, including loops and zero-width cables. -/
noncomputable def cellAssignmentEquiv :
    N.Assignment ≃ N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun pair e :=
    if h : cell (N.src e) = cell (N.dst e) then pair.2 _ ⟨e, rfl, h.symm⟩ else pair.1 ⟨e,h⟩
  left_inv a := by
    funext e
    dsimp only
    split <;> rfl
  right_inv pair := by
    apply Prod.ext
    · funext e; simp only [dite_eq_right e.property]
    · funext c e
      have he := e.property.1.trans e.property.2.symm
      dsimp only
      rw [dite_eq_left he]
      obtain ⟨e, hsrc, hdst⟩ := e
      subst c
      rfl

private theorem univ_same {α : Type*} (f g : Fintype α) :
    @Finset.univ α f = @Finset.univ α g := congrArg (@Finset.univ α) (Subsingleton.elim f g)

omit [Fintype Cell] [DecidableEq Cell] in
private theorem read_private_eq (localBits : ∀ c, N.InsideAssignment cell c)
    (edge : N.Edge) {c d : Cell} (h : c = d)
    (hc : cell (N.src edge) = c ∧ cell (N.dst edge) = c)
    (hd : cell (N.src edge) = d ∧ cell (N.dst edge) = d) :
    localBits c ⟨edge, hc⟩ = localBits d ⟨edge, hd⟩ := by subst d; rfl

set_option maxHeartbeats 1000000 in
/-- Grouping the actual local tensors by cells leaves the entire contraction equal for each
setting of its external ports, including when the entries are polynomials in parameters. -/
theorem value_cellNetwork (table : N.Tables R) (x : Ports bits) :
    (N.cellNetwork cell position).value (N.cellTables cell position table) x = N.value table x := by
  classical
  symm
  let e := N.cellAssignmentEquiv cell
  let block (pair : N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c)) :=
    ∏ c : Cell, ∏ v : {v : N.Site // cell v = c}, N.read table (e.symm pair) x v.val
  calc
    _ = ∑ pair, block pair := by
      apply Fintype.sum_equiv e
      intro a
      simp only [block, Equiv.symm_apply_apply]
      exact (Fintype.prod_fiberwise cell (fun v => N.read table a x v)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold value
      apply Finset.sum_congr
      · exact univ_same _ _
      intro boundary _
      dsimp only [read, cellTables]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr
      · exact univ_same _ _
      intro localBits _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro c _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro v _
      apply congrArg (fun s => table v.val s (fun p => x p.val))
      funext j
      by_cases hj : cell (N.src j.val) = cell (N.dst j.val)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left hj, dite_eq_left hj]
        exact N.read_private_eq cell localBits j.val (N.bothEnds cell c v.property j.property hj).1
          ⟨rfl, hj.symm⟩ (N.bothEnds cell c v.property j.property hj)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_right hj, dite_eq_right hj]

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseFanout
section
/-! # Splitting shared Boolean variables into bit wires

A constraint can refer to the same Boolean variable as many other constraints.
For each variable make a chain of ternary equality tensors, one for each use.
An external variable is pinned at its first endpoint. The first bit of a private
chain is summed freely. Every choice of private variables extends uniquely to
an assignment of nonzero equality factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open scoped BigOperators Classical
open Crossing

/-- Incidence list of local factors on visible and private variables.
The slots of the factors are listed exactly once among the uses of their variables. -/
structure Layout (X W T : Type) where
  /-- Number of bit arguments to each local factor. -/
  arity : T → ℕ
  /-- Number of occurrences of each variable, possibly zero. -/
  fanout : X ⊕ W → ℕ
  /-- Assignment of variable occurrences to the slots of factors. -/
  slots : (Σ u, Fin (fanout u)) ≃ (Σ t, Fin (arity t))

namespace Layout

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]
variable (L : Layout X W T)

/-- A junction that distributes a variable to one occurrence in a local factor. -/
abbrev Use := Σ u, Fin (L.fanout u)

/-- Successive wires that carry a variable past its junctions. -/
abbrev Spine := Σ u, Fin (L.fanout u + 1)

/-- The factor vertices, initial endpoints, junctions and final endpoints. -/
abbrev Site := T ⊕ ((X ⊕ W) ⊕ (L.Use ⊕ (X ⊕ W)))

/-- The chain wires and the separate wires from junctions to factor occurrences. -/
abbrev Edge := L.Spine ⊕ L.Use

private abbrev start (u : X ⊕ W) : L.Site := .inr (.inl u)
private abbrev junction (j : L.Use) : L.Site := .inr (.inr (.inl j))
private abbrev finish (u : X ⊕ W) : L.Site := .inr (.inr (.inr u))

/-- The graph with one bit per internal wire and per external port. -/
noncomputable abbrev network : Crossing.Network 0 X (fun _ => 1) where
  Site := L.Site
  Edge := L.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun j => Fin.cases (L.start j.1) (fun i => L.junction ⟨j.1, i⟩) j.2) L.junction
  dst := Sum.elim (fun j => Fin.lastCases (L.finish j.1) (fun i => L.junction ⟨j.1, i⟩) j.2)
    (fun j => .inl (L.slots j).1)
  width _ := 1
  attach x := L.start (.inl x)
  position _ := 0
  in_ball _ := by simp

variable {R : Type*} [CommSemiring R]

/-- Original factor values before splitting variables into wire occurrences. -/
abbrev Factors (R : Type*) := (t : T) → (Fin (L.arity t) → Bool) → R

/-- The original contraction, summed over the private variables only. -/
noncomputable def contract (f : L.Factors R) (x : X → Bool) : R :=
  ∑ w : W → Bool, ∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1

private theorem wire_dst_factor (t : T) (i : Fin (L.arity t)) :
    L.network.dst (.inr (L.slots.symm ⟨t,i⟩)) = .inl t := by simp [network]

/-- Tables for the original factors and the new unary, binary and ternary copy sites. -/
noncomputable def tables (f : L.Factors R) : L.network.Tables R
  | .inl t => fun a _ => f t fun i =>
    a ⟨.inr (L.slots.symm ⟨t,i⟩), Or.inr (L.wire_dst_factor t i)⟩ 0
  | .inr (.inl (.inl x)) => fun a ports =>
    if a ⟨.inl ⟨.inl x,0⟩, Or.inl (by simp [network])⟩ 0 = ports ⟨x,rfl⟩ 0 then 1 else 0
  | .inr (.inl (.inr _)) => fun _ _ => 1
  | .inr (.inr (.inl ⟨u,i⟩)) => fun a _ =>
    let prev := a ⟨.inl ⟨u,i.castSucc⟩, Or.inr (by simp [network])⟩ 0
    let next := a ⟨.inl ⟨u,i.succ⟩, Or.inl (by simp [network])⟩ 0
    let leaf := a ⟨.inr ⟨u,i⟩, Or.inl rfl⟩ 0
    if prev = next ∧ prev = leaf then 1 else 0
  | .inr (.inr (.inr _)) => fun _ _ => 1

/-- The unique wire assignment induced by the original variable values. -/
def wires (x : X → Bool) (w : W → Bool) : L.network.Assignment :=
  fun e _ => Sum.elim (fun j : L.Spine => Sum.elim x w j.1)
    (fun j : L.Use => Sum.elim x w j.1) e

private noncomputable def extract (a : L.network.Assignment) (j : W) : Bool :=
  a (.inl ⟨.inr j, 0⟩) 0

private def Consistent (x : X → Bool) (a : L.network.Assignment) : Prop :=
  (∀ i : X, a (.inl ⟨.inl i,0⟩) 0 = x i) ∧ ∀ j : L.Use,
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inl ⟨j.1,j.2.succ⟩) 0 ∧
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inr j) 0

private theorem consistent_wires (x : X → Bool) (w : W → Bool) :
    L.Consistent x (L.wires x w) := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem wires_extract (x : X → Bool) (a : L.network.Assignment)
    (h : L.Consistent x a) : L.wires x (L.extract a) = a := by
  have hc (u : X ⊕ W) (i : Fin (L.fanout u + 1)) :
      Sum.elim x (L.extract a) u = a (.inl ⟨u,i⟩) 0 := by
    induction i using Fin.induction with
    | zero => cases u with
      | inl j => exact (h.1 j).symm
      | inr j => rfl
    | succ i ih => exact ih.trans (h.2 ⟨u,i⟩).1
  funext e b
  have hb : b = 0 := Subsingleton.elim ..
  subst b
  cases e with
  | inl j => exact hc j.1 j.2
  | inr j => exact (hc j.1 j.2.castSucc).trans (h.2 j).2

private theorem product_read (f : L.Factors R) (x : X → Bool) (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if L.Consistent x a then ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0 := by
  classical
  simp only [network, Network.read, Fintype.prod_sum_type, tables, Finset.prod_const_one,
    mul_one, Consistent]
  simp [Finset.prod_boole, ← ite_and, mul_ite]
  congr 1
  exact propext and_comm

/-- Summing the network wires gives exactly the original contraction, over any commutative
semiring. Copying a variable adds no multiplicity. -/
theorem network_value (f : L.Factors R) (x : X → Bool) :
    L.network.value (L.tables f) (fun i _ => x i) = L.contract f x := by
  classical
  trans ∑ a : L.network.Assignment, if L.Consistent x a then
    ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0
  · unfold Network.value
    apply Finset.sum_congr _ fun a _ => L.product_read f x a
    ext
    simp
  unfold contract
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun a _ => L.extract a) (fun w _ => L.wires x w)
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.consistent_wires ..⟩
  · intro a h; exact L.wires_extract x a (Finset.mem_filter.mp h).2
  · intro _ _; rfl
  · intro a h
    have hw := L.wires_extract x a (Finset.mem_filter.mp h).2
    apply Finset.prod_congr rfl
    intro t _
    apply congrArg (f t)
    funext i
    exact (congrFun (congrFun hw (.inr (L.slots.symm ⟨t,i⟩))) 0).symm

/-- If the original factor tests force one private assignment, splitting all occurrences
preserves its coefficient and forces the corresponding internal wire assignment. This
identity also applies when the distinguished coefficient is zero. -/
theorem product_read_of_unique (f : L.Factors R) (x : X → Bool) (w₀ : W → Bool) (c : R)
    (hf : ∀ w : W → Bool,
      (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = if w = w₀ then c else 0)
    (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if a = L.wires x w₀ then c else 0 := by
  classical
  rw [L.product_read]
  by_cases ha : L.Consistent x a
  · rw [ite_eq_left ha]
    let w := L.extract a
    have hw : L.wires x w = a := L.wires_extract x a ha
    rw [← hw]
    change (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = _
    rw [hf]
    by_cases he : w = w₀
    · simp [he]
    · have hne : L.wires x w ≠ L.wires x w₀ := fun h => he (congrArg L.extract h)
      simp [he, hne]
  · have hne : a ≠ L.wires x w₀ := fun h => ha (h ▸ L.consistent_wires x w₀)
    simp [ha, hne]

end Layout
end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchScalarExtension
section
/-! # Specialization of a network over the integer parameter ring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open Crossing

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Apply a coefficient map to each local table entry, preserving the physical wiring. -/
def mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) : N.Tables S :=
  fun v a x => f (t v a x)

/-- The equality of formal query polynomials from Lemma 2.3 specializes in every
characteristic. Scalar extensions and parameter substitutions commute with the
full finite contraction, including shared-index summation. -/
theorem value_mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) (x : Ports bits) :
    N.value (N.mapTables f t) x = f (N.value t x) := by
  classical
  simp only [Network.value, Network.read, mapTables, map_sum, map_prod]

end Crossing.Network

end BorderVNP
end Computability
end OAI
end
