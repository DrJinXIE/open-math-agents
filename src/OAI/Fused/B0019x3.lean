-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

-- SOURCE OAI.Computability.VPVNP.Normalization
section
/-!
# Additivity under subparty normalization

The direct-sum expansion on a subset of parties in Lemma 2.3 of *VP and VNP
differ over every field* has `m + 1` binomial groups. Bounding each group by
the whole expansion and the whole expansion by the sum of group values
suffices to recover exact additivity after normalizing by the diagonal
exponent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The number of binomial groups has exponential growth rate one. -/
private theorem tendsto_binomialGroupCount_root :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have lim := (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp
    (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, one_mul, add_neg_cancel_right, one_div] using lim

/-- A factor `m + 1` in a comparison of all powers disappears in the growth rate. -/
private theorem le_of_binomialGroupCount_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, 0 < m → x ^ m ≤ ((m : ℝ) + 1) * y ^ m) : x ≤ y := by
  have lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹ * y) atTop (𝓝 y) := by
    simpa only [one_mul] using tendsto_binomialGroupCount_root.mul_const y
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have := Real.rpow_le_rpow (pow_nonneg hx m) (h m hm) (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  simpa only [Real.mul_rpow (show 0 ≤ (m : ℝ) + 1 by positivity) (pow_nonneg hy m),
    Real.pow_rpow_inv_natCast hx hm.ne', Real.pow_rpow_inv_natCast hy hm.ne'] using this

/-- Lemma 2.3's binomial-group bounds imply additivity of the normalized
value. `h` is the positive exponent of the embedded local diagonal, `a` and
`b` are the normalized values of two tensors, and `z` is the normalized
value of their direct sum. -/
theorem normalizedAdditivity_of_binomialBounds {a b z h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hh : 0 < h)
    (group_le : ∀ m j : ℕ, 0 < m → j ≤ m →
      (a ^ j * b ^ (m - j) * m.choose j) ^ h ≤ (z ^ m) ^ h)
    (expansion_le : ∀ m : ℕ, 0 < m → (z ^ m) ^ h ≤
      ∑ j ∈ Finset.range (m + 1), (a ^ j * b ^ (m - j) * m.choose j) ^ h) :
    z = a + b := by
  let A (m j : ℕ) := a ^ j * b ^ (m - j) * m.choose j
  have hA (m j : ℕ) : 0 ≤ A m j := by dsimp [A]; positivity
  have sumA (m : ℕ) : ∑ j ∈ Finset.range (m + 1), A m j = (a + b)^m := (add_pow a b m).symm
  have constSum (m : ℕ) (c : ℝ) :
      ∑ _j ∈ Finset.range (m + 1), c = ((m : ℝ) + 1) * c := by simp
  apply le_antisymm
  · apply (Real.rpow_le_rpow_iff hz (add_nonneg ha hb) hh).mp
    apply le_of_binomialGroupCount_pow_le (Real.rpow_nonneg hz _)
      (Real.rpow_nonneg (add_nonneg ha hb) _)
    intro m hm
    calc
      (z ^ h) ^ m = (z ^ m) ^ h := by
        rw [← Real.rpow_natCast_mul hz, mul_comm (m : ℝ), Real.rpow_mul_natCast hz]
      _ ≤ ∑ j ∈ Finset.range (m + 1), A m j ^ h := expansion_le m hm
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ((a + b)^m) ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.rpow_le_rpow (hA m j) _ hh.le
        rw [← sumA m]
        exact Finset.single_le_sum (fun k _ ↦ hA m k) hj
      _ = ((m : ℝ) + 1) * ((a + b) ^ h) ^ m := by
        rw [constSum, ← Real.rpow_natCast_mul (add_nonneg ha hb), mul_comm (m : ℝ),
          Real.rpow_mul_natCast (add_nonneg ha hb)]
  · apply le_of_binomialGroupCount_pow_le (add_nonneg ha hb) hz
    intro m hm
    rw [← sumA, ← constSum]
    apply Finset.sum_le_sum
    intro j hj
    exact (Real.rpow_le_rpow_iff (hA m j) (pow_nonneg hz _) hh).mp
      (group_le m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

private theorem subadditive_sum_le {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {ι : Type*} (s : Finset ι) (t : ι → S) :
    f (∑ i ∈ s, t i) ≤ ∑ i ∈ s, f (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add_right ih _)

/-- The numerical bounds of Lemma 2.3 follow from the semiring binomial
expansion. The embedded tensor value is multiplicative, subadditive on
direct sums, and monotone under projection onto either direct summand. -/
theorem normalized_multiplicative_value_add {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsummand : ∀ x y, f x ≤ f (x + y))
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {h : ℝ} (hh : 0 < h)
    (hdiag : ∀ n : ℕ, f n = (n : ℝ) ^ h) (x y : S) :
    f (x + y) ^ h⁻¹ = f x ^ h⁻¹ + f y ^ h⁻¹ := by
  let term (m j : ℕ) := x ^ j * y ^ (m - j) * m.choose j
  have hx := hf x
  have hy := hf y
  have groupValue (m j : ℕ) :
      ((f x ^ h⁻¹) ^ j * (f y ^ h⁻¹) ^ (m - j) * m.choose j) ^ h = f (term m j) := by
    dsimp only [term]
    rw [map_mul, map_mul, map_pow, map_pow, hdiag]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_mul (hf x), ← Real.rpow_mul (hf y)]
    have cancel (n : ℕ) : h⁻¹ * ((n : ℝ) * h) = n := by field_simp
    rw [cancel, cancel, Real.rpow_natCast, Real.rpow_natCast]
  have totalValue (m : ℕ) : ((f (x + y) ^ h⁻¹) ^ m) ^ h = f ((x + y) ^ m) := by
    rw [map_pow, ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _), ← Real.rpow_mul (hf _),
      show h⁻¹ * ((m : ℝ) * h) = m by field_simp, Real.rpow_natCast]
  apply normalizedAdditivity_of_binomialBounds (Real.rpow_nonneg (hf x) _)
    (Real.rpow_nonneg (hf y) _) (Real.rpow_nonneg (hf _) _) hh
  · intro m j _ hj
    rw [groupValue, totalValue, add_pow]
    change f (term m j) ≤ f (∑ i ∈ Finset.range (m + 1), term m i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    exact hsummand _ _
  · intro m _
    simp only [groupValue, totalValue, add_pow]
    exact subadditive_sum_le f hadd _ _

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExtensionAmplification
section
/-!
# Finite amplification for exact spectral extension

In Theorem 2.4 of *VP and VNP differ over every field*, a uniform multiplicative
discrepancy on a finite list of generators is amplified by doubling or removing
one exponent of a balanced product. Positive integer coefficients make the
resulting variants dominate the balanced product at every competing spectral
point, while their total target value is less than half its scaled target.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- Either double or remove one exponent of the balanced product. -/
def amplificationExponent {ι : Type*} [DecidableEq ι] (e : ℕ) (j : ι × Bool) (i : ι) : ℕ :=
  if i = j.1 then (if j.2 then 2 * e else 0) else e

private noncomputable def variantFactor {ι : Type*} (e : ℕ) (j : ι × Bool) (f : ι → ℝ) : ℝ :=
  if j.2 then f j.1 ^ e else (f j.1 ^ e)⁻¹

private theorem variantFactor_pos {ι : Type*} (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : 0 < variantFactor e j f := by
  dsimp [variantFactor]
  split
  · exact pow_pos (hf _) _
  · exact inv_pos.mpr (pow_pos (hf _) _)

private theorem variantProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (∏ i, f i ^ amplificationExponent e j i) = (∏ i, f i ^ e) * variantFactor e j f := by
  calc
    _ = ∏ i, f i ^ e * (if i = j.1 then variantFactor e j f else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j.1
      · subst i
        cases hj : j.2 <;> simp [amplificationExponent, variantFactor, hj, two_mul, pow_add,
          (hf j.1).ne']
      · simp [amplificationExponent, hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

private theorem variantFactor_gap {ι : Type*} (f v : ι → ℝ)
    (hf : ∀ i, 0 < f i)
    (δ : ℝ) (hδ : 0 < δ) (e : ℕ) (B : ℝ) (he : B < (1 + δ) ^ e)
    (i : ι) (hi : 1 + δ ≤ v i / f i ∨ 1 + δ ≤ f i / v i) :
    ∃ j : ι × Bool, B * variantFactor e j f < variantFactor e j v := by
  rcases hi with hi | hi
  · refine ⟨(i, true), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    exact (lt_div_iff₀ (pow_pos (hf i) e)).mp h
  · refine ⟨(i, false), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    change B * (f i ^ e)⁻¹ < (v i ^ e)⁻¹
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos (hf i) e), inv_mul_eq_div]
    exact h

/-- Integer amplification multiplicities with a common scale for finitely many positive weights. -/
theorem amplificationWeights {J : Type*} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (t : ℝ) (ht : 0 < t) :
    ∃ L : ℕ, ∃ c : J → ℕ, 0 < L ∧ (∀ j, 0 < c j) ∧
      ∀ j, (L : ℝ) * t < (c j : ℝ) * a j ∧ (c j : ℝ) * a j < (L : ℝ) * (2 * t) := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt ((∑ j, a j) / t)
  have hsum : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => (ha j).le
  have hLpos : 0 < (L : ℝ) := (div_nonneg hsum ht.le).trans_lt hL
  have hscale : ∑ j, a j < (L : ℝ) * t := (div_lt_iff₀ ht).mp hL
  refine ⟨L, fun j => ⌊(L : ℝ) * t / a j⌋₊ + 1, by exact_mod_cast hLpos,
    fun j => Nat.succ_pos _, fun j => ?_⟩
  push_cast
  have hj : a j < (L : ℝ) * t :=
    (Finset.single_le_sum (fun k _ => (ha k).le) (Finset.mem_univ j)).trans_lt hscale
  constructor
  · exact (div_lt_iff₀ (ha j)).mp (Nat.lt_floor_add_one _)
  · have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hLpos.le ht.le) (ha j).le)
    have hprod := (le_div_iff₀ (ha j)).mp hfloor
    linarith

/-- A single balanced monomial and positive integer multiples of its variants
separate the target profile from every profile with a uniform multiplicative gap. -/
theorem finiteProfileAmplification {ι H : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (f : ι → ℝ) (v : H → ι → ℝ) (hf : ∀ i, 0 < f i) (hv : ∀ h i, 0 < v h i)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ h, ∃ i, 1 + δ ≤ v h i / f i ∨ 1 + δ ≤ f i / v h i) :
    ∃ e L : ℕ, ∃ c : ι × Bool → ℕ, 0 < e ∧ 0 < L ∧ (∀ j, 0 < c j) ∧
      (∀ h, ∃ j, (L : ℝ) * (∏ i, v h i ^ e) <
        (c j : ℝ) * (∏ i, v h i ^ amplificationExponent e j i)) ∧
      (∑ j, (c j : ℝ) * (∏ i, f i ^ amplificationExponent e j i)) <
        (L : ℝ) * (∏ i, f i ^ e) / 2 := by
  let B : ℝ := 8 * Fintype.card ι
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hs : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B (by linarith : 1 < 1 + δ)
  have hep : 0 < e := Nat.pos_of_ne_zero fun h => by
    subst e
    exact (not_lt_of_ge hB) (by simpa using he)
  obtain ⟨L, c, hL, hc, hscale⟩ := amplificationWeights (fun j : ι × Bool => variantFactor e j f)
    (fun j => variantFactor_pos e j f hf) B⁻¹ (inv_pos.mpr hBpos)
  refine ⟨e, L, c, hep, hL, hc, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := hgap h
    obtain ⟨j, hj⟩ := variantFactor_gap f (v h) hf δ hδ e B he i hi
    refine ⟨j, ?_⟩
    have hcj : (0 : ℝ) < c j := by exact_mod_cast hc j
    have hfactor : (L : ℝ) < (c j : ℝ) * variantFactor e j (v h) :=
      calc
        (L : ℝ) = ((L : ℝ) * B⁻¹) * B := by simp [hBpos.ne']
        _ < ((c j : ℝ) * variantFactor e j f) * B := mul_lt_mul_of_pos_right (hscale j).1 hBpos
        _ = (c j : ℝ) * (B * variantFactor e j f) := by ring
        _ < _ := mul_lt_mul_of_pos_left hj hcj
    rw [variantProduct e j (v h) (hv h), mul_left_comm (c j : ℝ)]
    simpa only [mul_comm (L : ℝ)] using
      mul_lt_mul_of_pos_left hfactor (Finset.prod_pos fun i _ => pow_pos (hv h i) e)
  · have hsum : (∑ j, (c j : ℝ) * variantFactor e j f) < (L : ℝ) / 2 := calc
      _ < ∑ _j : ι × Bool, (L : ℝ) * (2 * B⁻¹) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => (hscale j).2
      _ = (L : ℝ) / 2 := by
        simp [Fintype.card_prod, B, nsmul_eq_mul]
        field_simp
        norm_num
    calc
      _ = (∑ j, (c j : ℝ) * variantFactor e j f) * (∏ i, f i ^ e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [variantProduct e j f hf]
        ring
      _ < ((L : ℝ) / 2) * (∏ i, f i ^ e) :=
        mul_lt_mul_of_pos_right hsum (Finset.prod_pos fun i _ => pow_pos (hf i) e)
      _ = _ := by ring

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StarGrowth
section
/-!
# Growth of contractions of a powered star

Section 2.3 of *VP and VNP differ over every field* computes the exponential
rate of the supremum of the values of contractions at a new party. A tensor
with local widths indexed by `h` fits into `u*m` copies of the width profile
exactly `u*m/h` times, using natural-number division.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The fraction of the power occupied by copies of a fixed witness has the
limit used in the star construction. -/
private theorem packedCopyRatio_tendsto (u h : ℕ) :
    Tendsto (fun m : ℕ ↦ ((u * m / h : ℕ) : ℝ) / m) atTop (𝓝 ((u : ℝ) / h)) := by
  have lim := (tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ (u : ℝ) / h by positivity)).comp tendsto_natCast_atTop_atTop
  apply lim.congr
  intro m
  change (⌊(u : ℝ) / h * m⌋₊ : ℝ) / m = _
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]

/-- Taking roots in the value of a single packed witness. -/
private theorem packedStarRoot_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (u h : ℕ) :
    Tendsto (fun m : ℕ ↦ (a ^ m * b ^ (u*m/h)) ^ (m⁻¹ : ℝ)) atTop
      (𝓝 (a * b ^ ((u : ℝ) / h))) := by
  have lim := ((Real.continuousAt_const_rpow hb.ne').tendsto.comp
    (packedCopyRatio_tendsto u h)).const_mul a
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change a * b ^ (((u * m / h : ℕ) : ℝ) / m) = _
  rw [Real.mul_rpow (pow_nonneg ha m) (pow_nonneg hb.le _),
    Real.pow_rpow_inv_natCast ha hm.ne', ← Real.rpow_natCast b (u*m/h),
    ← Real.rpow_mul hb.le, div_eq_mul_inv]

/-- In the star case of Theorem 2.4, `I` indexes the pairs of a positive
width parameter and a nonzero old tensor of that width. `g` is the supremum
of their normalized log values, `a` is the old factor's value, and `C m` is
the supremum of the contracted values of the monomial's `m`-th power.
The packing and contraction inequalities imply the claimed root limit, even
for zero star multiplicity. -/
theorem starContractionRoot_tendsto {I : Type*} [Nonempty I] (height : I → ℕ)
    (value : I → ℝ) (u : ℕ) {a g : ℝ} (C : ℕ → ℝ)
    (ha : 0 ≤ a) (hv : ∀ i, 0 < value i)
    (hg : IsLUB (Set.range (fun i ↦ Real.logb 2 (value i) / height i)) g)
    (pack : ∀ i m, 0 < m → a ^ m * value i ^ (u * m / height i) ≤ C m)
    (bound : ∀ m, 0 < m → C m ≤ (a * (2 : ℝ) ^ ((u : ℝ) * g)) ^ m) :
    Tendsto (fun m : ℕ ↦ C m ^ (m⁻¹ : ℝ)) atTop (𝓝 (a * (2 : ℝ) ^ ((u : ℝ) * g))) := by
  obtain ⟨r, _, _, hr, hmem⟩ := hg.exists_seq_monotone_tendsto (Set.range_nonempty _)
  have htarget : Tendsto (fun n : ℕ ↦ a * (2 : ℝ) ^ ((u : ℝ) * r n)) atTop
      (𝓝 (a * (2 : ℝ) ^ ((u : ℝ) * g))) :=
    ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
      (hr.const_mul (u : ℝ))).const_mul a
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := (htarget.eventually (lt_mem_nhds hx)).exists
    obtain ⟨i, hi⟩ := hmem n
    change x < a * (2 : ℝ) ^ ((u : ℝ) * r n) at hn
    rw [← hi, show (u : ℝ) * (Real.logb 2 (value i) / height i) =
      Real.logb 2 (value i) * ((u : ℝ) / height i) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (hv i)] at hn
    filter_upwards [(packedStarRoot_tendsto ha (hv i) u (height i)).eventually (lt_mem_nhds hn),
      eventually_gt_atTop (0 : ℕ)] with m hx hm
    exact hx.trans_le (Real.rpow_le_rpow (mul_nonneg (pow_nonneg ha _) (pow_nonneg (hv i).le _))
      (pack i m hm) (by positivity))
  · intro x hx
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have i := Classical.choice ‹Nonempty I›
    have hc : 0 ≤ C m := (mul_nonneg (pow_nonneg ha _) (pow_nonneg (hv i).le _)).trans
      (pack i m hm)
    have h := Real.rpow_le_rpow hc (bound m hm) (show 0 ≤ (m⁻¹ : ℝ) by positivity)
    rw [Real.pow_rpow_inv_natCast (mul_nonneg ha (by positivity)) hm.ne'] at h
    exact h.trans_lt hx

/-- A positive contraction supremum admits a contraction strictly above half its value. -/
theorem exists_gt_half_of_isLUB {S : Set ℝ} {c : ℝ} (h : IsLUB S c) (hc : 0 < c) :
    ∃ d ∈ S, c / 2 < d ∧ d ≤ c :=
  h.exists_between (by linarith)

/-- Any fixed multiplicative loss disappears after taking the `m`-th root. It is
sufficient for the power estimate to hold on an unbounded set of integers. -/
theorem limit_le_of_half_power_bound {C : ℕ → ℝ} {L B K f : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 < K)
    (hC : ∀ᶠ m in atTop, 0 ≤ C m)
    (hlim : Tendsto (fun m : ℕ ↦ C m ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hbound : ∃ᶠ m in atTop, L ^ m * (C m / 2) ≤ K * B ^ m) : L * f ≤ B := by
  have hrec : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2K : 0 < 2 * K := by positivity
  have hscale : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using tendsto_const_nhds.rpow hrec (Or.inl h2K.ne')
  have hright : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹ * B) atTop (𝓝 B) := by
    simpa only [one_mul] using hscale.mul_const B
  apply le_of_tendsto_of_tendsto_of_frequently (hlim.const_mul L) hright
  apply (hbound.and_eventually (hC.and (eventually_gt_atTop (0 : ℕ)))).mono
  rintro m ⟨hm, hCm, hpos⟩
  have hprod : L ^ m * C m ≤ (2 * K) * B ^ m := by linarith
  have hroot := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hL m) hCm) hprod
    (inv_nonneg.mpr (Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
  simpa only [Real.mul_rpow (pow_nonneg hL m) hCm,
    Real.mul_rpow h2K.le (pow_nonneg hB m), Real.pow_rpow_inv_natCast hL hpos.ne',
    Real.pow_rpow_inv_natCast hB hpos.ne'] using hroot

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifGrid
section
/-!
# Rational width grids for a fixed wire motif

In Theorem 6.1 of *VP and VNP differ over every field*, the spectral distances
on the demand and supply edges obey a weighted quadratic inequality. The
width grids below work simultaneously for every distance pattern satisfying
that inequality. All entries have one common denominator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifGrid

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Width norm for edges with positive masses `p`. -/
noncomputable def widthNorm (p x : I → ℝ) : ℝ := √(∑ i, x i ^ 2 / p i)

/-- Squared distance in the dual weighted norm. -/
noncomputable def distanceEnergy (p d : I → ℝ) : ℝ := ∑ i, p i * d i ^ 2

/-- Logarithmic spectral value of a collection of wires. -/
noncomputable def wireValue (x d : I → ℝ) : ℝ := ∑ i, x i * d i

/-- Weighted Cauchy–Schwarz for the primal width norm and dual distance norm. -/
theorem wireValue_le (p x d : I → ℝ) (hp : ∀ i, 0 < p i) :
    wireValue x d ≤ widthNorm p x * √(distanceEnergy p d) := by
  have hroot (i : I) : 0 < √(p i) := Real.sqrt_pos.mpr (hp i)
  have cross (i : I) : x i / √(p i) * (√(p i) * d i) = x i * d i := by
    field_simp [(hroot i).ne']
  have left (i : I) : (x i / √(p i)) ^ 2 = x i ^ 2 / p i := by
    rw [div_pow, Real.sq_sqrt (hp i).le]
  have right (i : I) : (√(p i) * d i) ^ 2 = p i * d i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  simpa only [wireValue, widthNorm, distanceEnergy, cross, left, right] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ x i / √(p i)) (fun i ↦ √(p i) * d i)

/-- Squaring the width norm recovers its weighted energy. -/
theorem norm_sq (p x : I → ℝ) (hp : ∀ i, 0 < p i) :
    widthNorm p x ^ 2 = ∑ i, x i ^ 2 / p i :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le)

/-- A single edge contributes at most the full width norm. -/
theorem coordinate_le (p x : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    x i ≤ √(p i) * widthNorm p x := by
  have h := Finset.single_le_sum (f := fun j ↦ x j ^ 2 / p j)
    (fun j _ ↦ div_nonneg (sq_nonneg _) (hp j).le) (Finset.mem_univ i)
  rw [← norm_sq _ _ hp] at h
  have hle := (div_le_iff₀ (hp i)).mp h
  have hsq : (√(p i) * widthNorm p x) ^ 2 = p i * widthNorm p x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  by_contra! hlt
  have hpos : 0 ≤ √(p i) * widthNorm p x := mul_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg _)
  nlinarith only [hsq, hle, mul_self_lt_mul_self hpos hlt]

private theorem wireValue_mono (x y d : I → ℝ) (hxy : ∀ i, x i ≤ y i)
    (hd : ∀ i, 0 ≤ d i) : wireValue x d ≤ wireValue y d :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hxy i) (hd i)

/-- The width norm is monotone on nonnegative widths. -/
theorem norm_mono (p x y : I → ℝ) (hp : ∀ i, 0 < p i)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : widthNorm p x ≤ widthNorm p y :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (hx i) (hxy i) _) (hp i).le)

private theorem add_error_value (x d : I → ℝ) (ε : ℝ) :
    wireValue (fun i ↦ x i + ε) d = wireValue x d + ε * wireValue (fun _ ↦ 1) d := by
  simp [wireValue, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- Coordinatewise upward rounding by at most `ε` increases the norm by at most
`ε` times the width norm of the all-ones vector. -/
theorem widthNorm_round_le (p x z : I → ℝ) (hp : ∀ i, 0 < p i) {ε : ℝ} (hε : 0 ≤ ε)
    (hz : ∀ i, 0 ≤ z i) (hxz : ∀ i, z i ≤ x i + ε) :
    widthNorm p z ≤ widthNorm p x + ε * widthNorm p (fun _ ↦ 1) := by
  let d := fun i ↦ z i / p i
  have hd i : 0 ≤ d i := div_nonneg (hz i) (hp i).le
  have henergy : √(distanceEnergy p d) = widthNorm p z := by
    unfold distanceEnergy widthNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    field_simp [(hp i).ne']
  have hval : wireValue z d = widthNorm p z ^ 2 := by
    rw [norm_sq _ _ hp]
    unfold wireValue
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    ring
  have hr := wireValue_mono z (fun i ↦ x i + ε) d hxz hd
  rw [hval, add_error_value] at hr
  have hx := wireValue_le p x d hp
  have h1 := wireValue_le p (fun _ ↦ 1) d hp
  rw [henergy] at hx h1
  by_cases hzero : widthNorm p z = 0
  · rw [hzero]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε (Real.sqrt_nonneg _))
  · have hpos : 0 < widthNorm p z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    apply (le_of_mul_le_mul_right _ hpos)
    nlinarith only [hr, hx, mul_le_mul_of_nonneg_left h1 hε]

/-- One finite box of vectors on a common rational mesh. -/
private noncomputable def boxGrid (B : ℕ) (K : I → ℝ) : Finset (I → ℚ) := by
  classical
  exact Finset.univ.image (fun f : (i : I) → Fin (⌈(B : ℝ) * K i⌉₊ + 1) ↦
    fun i ↦ (f i).val / (B : ℚ))

private theorem zero_mem_boxGrid (B : ℕ) (K : I → ℝ) : (fun _ ↦ 0) ∈ boxGrid B K := by
  classical
  refine Finset.mem_image.mpr ⟨fun _ ↦ 0, Finset.mem_univ _, ?_⟩
  ext i
  simp

private theorem boxGrid_nonneg {B : ℕ} {K : I → ℝ} {r : I → ℚ} (hr : r ∈ boxGrid B K) :
    ∀ i, 0 ≤ r i := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
  intro i
  dsimp
  positivity

private theorem boxGrid_integral {B : ℕ} {K : I → ℝ} {r : I → ℚ} (hr : r ∈ boxGrid B K) :
    ∃ k : I → ℕ, ∀ i, r i = (k i : ℚ) / B := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨fun i ↦ (f i).val, fun _ ↦ rfl⟩

private theorem round_box {B : ℕ} (hB : (0 : ℝ) < B) (K x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hK : ∀ i, x i ≤ K i) :
    ∃ u ∈ boxGrid B K, ∃ l ∈ boxGrid B K, ∀ i,
      (x i ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ x i + 1 / B) ∧
      ((l i : ℝ) ≤ x i ∧ x i ≤ (l i : ℝ) + 1 / B) := by
  classical
  let k := fun i ↦ (B : ℝ) * x i
  have hcap i : ⌈k i⌉₊ ≤ ⌈(B : ℝ) * K i⌉₊ := Nat.ceil_mono (mul_le_mul_of_nonneg_left (hK i) hB.le)
  let u := fun i ↦ (⟨⌈k i⌉₊, Nat.lt_succ_of_le (hcap i)⟩ : Fin (⌈(B : ℝ) * K i⌉₊ + 1))
  let l := fun i ↦ (⟨⌊k i⌋₊, Nat.lt_succ_of_le ((Nat.floor_le_ceil _).trans (hcap i))⟩ :
    Fin (⌈(B : ℝ) * K i⌉₊ + 1))
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u),
    _, Finset.mem_image_of_mem _ (Finset.mem_univ l), ?_⟩
  intro i
  have hk : 0 ≤ k i := mul_nonneg hB.le (hx i)
  simp only [u, l, Rat.cast_div, Rat.cast_natCast, ← add_div]
  constructor
  · constructor
    · exact (le_div_iff₀ hB).mpr (by simpa [k, mul_comm] using Nat.le_ceil (k i))
    · apply (div_le_iff₀ hB).mpr
      have := Nat.ceil_lt_add_one hk
      dsimp [k] at this ⊢
      rw [add_mul, div_mul_cancel₀ _ hB.ne']
      linarith
  · constructor
    · exact (div_le_iff₀ hB).mpr (by simpa [k, mul_comm] using Nat.floor_le hk)
    · exact (le_div_iff₀ hB).mpr (by simpa [k, mul_comm] using (Nat.lt_floor_add_one (k i)).le)

/-- Optimal supply widths at dual distances `d`. -/
private noncomputable def maximizer (q d : I → ℝ) (R : ℝ) : I → ℝ :=
  fun i ↦ (R / √(distanceEnergy q d)) * (q i * d i)

private theorem maximizer_value (q d : I → ℝ) (R : ℝ) (hE : 0 < distanceEnergy q d) :
    wireValue (maximizer q d R) d = R * √(distanceEnergy q d) := by
  have he := Real.sq_sqrt hE.le
  have hs := (Real.sqrt_pos.mpr hE).ne'
  calc
    _ = R / √(distanceEnergy q d) * distanceEnergy q d := by
      unfold wireValue maximizer distanceEnergy
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = R / √(distanceEnergy q d) * (√(distanceEnergy q d)) ^ 2 := by rw [he]
    _ = _ := by field_simp [hs]

private theorem maximizer_norm (q d : I → ℝ) (hq : ∀ i, 0 < q i) {R : ℝ} (hR : 0 ≤ R)
    (hE : 0 < distanceEnergy q d) : widthNorm q (maximizer q d R) = R := by
  have hsq : widthNorm q (maximizer q d R) ^ 2 = R ^ 2 := by
    rw [norm_sq _ _ hq]
    calc
      _ = (R / √(distanceEnergy q d)) ^ 2 * distanceEnergy q d := by
        rw [show (R / √(distanceEnergy q d)) ^ 2 * distanceEnergy q d =
          ∑ i, (R / √(distanceEnergy q d)) ^ 2 * (q i * d i ^ 2) by
            unfold distanceEnergy; rw [Finset.mul_sum]]
        apply Finset.sum_congr rfl
        intro i _
        unfold maximizer
        rw [mul_pow, mul_pow]
        field_simp [(hq i).ne']
      _ = _ := by rw [div_pow, Real.sq_sqrt hE.le, div_mul_cancel₀ _ hE.ne']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact heq
  · have hnorm : 0 ≤ widthNorm q (maximizer q d R) := Real.sqrt_nonneg _
    linarith

/-- Cast a rational width vector into the real weighted space. -/
def realWidths (z : I → ℚ) : I → ℝ := fun i ↦ z i

private theorem zero_norm (m : I → ℝ) : widthNorm m (realWidths (fun _ ↦ 0)) = 0 :=
  by simp [realWidths, widthNorm]

variable {D S : Type*} [Fintype D] [Fintype S]

/-- The two finite grids, their common denominator, and their approximation and
comparison properties. The supply witness may depend on the spectral point. -/
structure StrictGrids (p : D → ℝ) (q : S → ℝ) (H R : ℝ) where
  /-- Positive integer giving the common mesh size through its reciprocal on both rational
  grids. -/
  denominator : ℕ
  denominator_pos : 0 < denominator
  /-- Finite rational demand-width vectors that cover every nonnegative demand of weighted norm
  at most one by coordinatewise rounding up. -/
  demands : Finset (D → ℚ)
  /-- Finite rational supply-width vectors of weighted norm at most the supply radius, among
  which strict domination is witnessed. -/
  supplies : Finset (S → ℚ)
  zero_mem_demands : (fun _ ↦ 0) ∈ demands
  zero_mem_supplies : (fun _ ↦ 0) ∈ supplies
  demand_integral : ∀ z ∈ demands, ∃ k : D → ℕ, ∀ i, z i = (k i : ℚ) / denominator
  supply_integral : ∀ w ∈ supplies, ∃ k : S → ℕ, ∀ i, w i = (k i : ℚ) / denominator
  slack : (1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)) * √H +
    (1 / denominator : ℝ) * widthNorm q (fun _ ↦ 1) < R
  demand_norm : ∀ z ∈ demands, widthNorm p (realWidths z) ≤
    1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)
  supply_norm : ∀ w ∈ supplies, widthNorm q (realWidths w) ≤ R
  cover : ∀ x : D → ℝ, (∀ i, 0 ≤ x i) → widthNorm p x ≤ 1 →
    ∃ z ∈ demands, ∀ i, x i ≤ z i ∧ (z i : ℝ) ≤ x i + 1 / denominator
  strict : ∀ z ∈ demands, ∀ (d : D → ℝ) (e : S → ℝ), (∀ i, 0 ≤ e i) →
    0 < distanceEnergy q e → distanceEnergy p d ≤ H * distanceEnergy q e →
    ∃ w ∈ supplies, wireValue (realWidths z) d < wireValue (realWidths w) e

/-- Uniform finite rational approximation in the first part of Theorem 6.1.
The grid is independent of the demand widths and of the spectral point. -/
theorem exists_strict_grids (p : D → ℝ) (q : S → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {H R : ℝ} (hH : 0 ≤ H) (hR : √H < R) : Nonempty (StrictGrids p q H R) := by
  classical
  let P := widthNorm p (fun _ ↦ 1)
  let Q := widthNorm q (fun _ ↦ 1)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hgap : 0 < R - √H := sub_pos.mpr hR
  obtain ⟨B, hB⟩ := exists_nat_gt ((√H * P + Q) / (R - √H))
  have hpos : (0 : ℝ) < B := (div_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hP) hQ)
    hgap.le).trans_lt hB
  let ε : ℝ := 1 / B
  have hε : 0 ≤ ε := div_nonneg zero_le_one hpos.le
  have hslack : (1 + ε * P) * √H + ε * Q < R := by
    have ht : (√H * P + Q) / B < R - √H := (div_lt_iff₀ hpos).mpr (by
      linarith only [(div_lt_iff₀ hgap).mp hB])
    dsimp [ε]
    rw [show (1 + 1 / (B : ℝ) * P) * √H + 1 / B * Q = √H + (√H * P + Q) / B by ring]
    linarith
  let Z := (boxGrid B (fun i ↦ √(p i))).filter fun z ↦ widthNorm p (realWidths z) ≤ 1 + ε * P
  let W := (boxGrid B (fun i ↦ √(q i) * R)).filter fun w ↦ widthNorm q (realWidths w) ≤ R
  refine ⟨⟨B, Nat.cast_pos.mp hpos, Z, W,
    Finset.mem_filter.mpr ⟨zero_mem_boxGrid _ _, (zero_norm _).trans_le
      (add_nonneg zero_le_one (mul_nonneg hε hP))⟩,
    Finset.mem_filter.mpr ⟨zero_mem_boxGrid _ _,
      (zero_norm _).trans_le ((Real.sqrt_nonneg H).trans hR.le)⟩,
    fun _ hz ↦ boxGrid_integral (Finset.mem_filter.mp hz).1,
    fun _ hw ↦ boxGrid_integral (Finset.mem_filter.mp hw).1, hslack,
    fun _ hz ↦ (Finset.mem_filter.mp hz).2, fun _ hw ↦ (Finset.mem_filter.mp hw).2, ?_, ?_⟩⟩
  · intro x hx hnorm
    have hcap i : x i ≤ √(p i) := (coordinate_le p x hp i).trans <| by
      simpa using mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg (p i))
    obtain ⟨z, hz, _, _, happrox⟩ := round_box hpos _ x hx hcap
    refine ⟨z, Finset.mem_filter.mpr ⟨hz, ?_⟩, fun i ↦ (happrox i).1⟩
    have hz0 i : 0 ≤ realWidths z i := Rat.cast_nonneg.mpr (boxGrid_nonneg hz i)
    exact (widthNorm_round_le p x _ hp hε hz0 (fun i ↦ (happrox i).1.2)).trans
      (add_le_add_left hnorm _)
  · intro z hz d e he hE hcomp
    let wstar := maximizer q e R
    have hR0 := (Real.sqrt_nonneg H).trans hR.le
    have hw i : 0 ≤ wstar i := mul_nonneg (div_nonneg hR0 (Real.sqrt_nonneg _))
      (mul_nonneg (hq i).le (he i))
    have hnorm : widthNorm q wstar = R := maximizer_norm q e hq hR0 hE
    have hcap i : wstar i ≤ √(q i) * R := by simpa [hnorm] using coordinate_le q wstar hq i
    obtain ⟨_, _, w, hwmem, happrox⟩ := round_box hpos _ wstar hw hcap
    have hw0 i : 0 ≤ realWidths w i := Rat.cast_nonneg.mpr (boxGrid_nonneg hwmem i)
    refine ⟨w, Finset.mem_filter.mpr ⟨hwmem, (norm_mono q _ _ hq hw0
      (fun i ↦ (happrox i).2.1)).trans hnorm.le⟩, ?_⟩
    let L := √(distanceEnergy q e)
    have hL : 0 < L := Real.sqrt_pos.mpr hE
    have hdual : √(distanceEnergy p d) ≤ √H * L := by
      rw [← Real.sqrt_mul hH]; exact Real.sqrt_le_sqrt hcomp
    have hzbound : widthNorm p (realWidths z) ≤ 1 + ε * P := (Finset.mem_filter.mp hz).2
    have hzvalue : wireValue (realWidths z) d ≤ (1 + ε * P) * (√H * L) :=
      (wireValue_le _ _ _ hp).trans (mul_le_mul hzbound hdual (Real.sqrt_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg hε hP)))
    have hwvalue := wireValue_mono wstar (fun i ↦ realWidths w i + ε) e
      (fun i ↦ (happrox i).2.2) he
    rw [add_error_value, show wireValue wstar e = R * L from maximizer_value q e R hE] at hwvalue
    have hones := wireValue_le q (fun _ ↦ 1) e hq
    change wireValue (fun _ ↦ 1) e ≤ Q * L at hones
    nlinarith only [hzvalue, hwvalue, mul_le_mul_of_nonneg_left hones hε,
      mul_lt_mul_of_pos_right hslack hL]

/-- Scaling all widths by a nonnegative factor scales their norm by that factor. -/
theorem widthNorm_scale (p x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    widthNorm p (fun i ↦ a * x i) = a * widthNorm p x := by
  unfold widthNorm
  simp_rw [mul_pow, mul_div_assoc]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Scaling all widths scales the logarithmic wire value. -/
theorem wireValue_scale (x d : I → ℝ) (a : ℝ) :
    wireValue (fun i ↦ a * x i) d = a * wireValue x d := by
  simp [wireValue, Finset.mul_sum, mul_assoc]

namespace StrictGrids

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ} (G : StrictGrids p q H R)

/-- Demand bit widths when the base scale is `t * G.denominator`. -/
noncomputable def demandWidths (t : ℕ) (z : G.demands) (i : D) : ℕ :=
  t * (G.demand_integral _ z.property).choose i

/-- Supply bit widths on the same base scale. -/
noncomputable def supplyWidths (t : ℕ) (w : G.supplies) (i : S) : ℕ :=
  t * (G.supply_integral _ w.property).choose i

@[simp] theorem cast_demandWidths (t : ℕ) (z : G.demands) (i : D) :
    (G.demandWidths t z i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (z.val i : ℝ) := by
  rw [(G.demand_integral _ z.property).choose_spec i]
  unfold demandWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

@[simp] theorem cast_supplyWidths (t : ℕ) (w : G.supplies) (i : S) :
    (G.supplyWidths t w i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (w.val i : ℝ) := by
  rw [(G.supply_integral _ w.property).choose_spec i]
  unfold supplyWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

/-- The finite supply list has the required integral norm bound at every multiple. -/
theorem supplyWidths_norm_le (t : ℕ) (w : G.supplies) :
    widthNorm q (fun i ↦ (G.supplyWidths t w i : ℝ)) ≤ (t * G.denominator : ℕ) * R := by
  simp_rw [cast_supplyWidths]
  rw [widthNorm_scale _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (G.supply_norm _ w.property) (by positivity)

/-- At any positive multiple of the mesh denominator the integer widths retain
strict comparison. The supply index is chosen after the two distance patterns. -/
theorem integer_strict {t : ℕ} (ht : 0 < t) (z : G.demands) (d : D → ℝ) (e : S → ℝ)
    (he : ∀ i, 0 ≤ e i) (hE : 0 < distanceEnergy q e)
    (hcomp : distanceEnergy p d ≤ H * distanceEnergy q e) :
    ∃ w : G.supplies, wireValue (fun i ↦ (G.demandWidths t z i : ℝ)) d <
      wireValue (fun i ↦ (G.supplyWidths t w i : ℝ)) e := by
  obtain ⟨w, hw, hval⟩ := G.strict z z.property d e he hE hcomp
  refine ⟨⟨w, hw⟩, ?_⟩
  simp_rw [cast_demandWidths, cast_supplyWidths, wireValue_scale]
  exact mul_lt_mul_of_pos_left hval (Nat.cast_pos.mpr (Nat.mul_pos ht G.denominator_pos))

/-- Multiples of the common denominator can exceed any prescribed base size. -/
theorem exists_large_scale (b : ℕ) : ∃ t : ℕ, 0 < t ∧ b < t * G.denominator := by
  refine ⟨b + 1, Nat.succ_pos _, (Nat.lt_succ_self _).trans_le ?_⟩
  simpa using Nat.mul_le_mul_left (b + 1) G.denominator_pos

end StrictGrids

end MotifGrid

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifWidths
section
/-!
# Selector and payload widths in a fixed motif

Theorem 6.1 of *VP and VNP differ over every field* first fixes a denominator
multiple and then a power of the base identity. This order matters because the
number of direct-sum copies can depend on the chosen multiple. Every subsequent
input uses repetitions of that single base block. Its selector overhead can
be made arbitrarily small, and its padding costs a constant in squared width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifWidths

open MotifGrid

/-- The least number of bits for a base selector, indexing a direct-sum
copy and the `h` independent choices of supply grid point. -/
def selectorBits (K n h : ℕ) : ℕ := Nat.clog 2 (K * n ^ h)

theorem selector_capacity (K n h : ℕ) : K * n ^ h ≤ 2 ^ selectorBits K n h :=
  Nat.le_pow_clog (by decide) _

private theorem selectorBits_le (K n h : ℕ) :
    selectorBits K n h ≤ Nat.clog 2 K + h * Nat.clog 2 n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add, Nat.mul_comm h, pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

/-- Arbitrarily small selector fraction, with an arbitrary dependence of the
number `K t` of direct-sum copies on the denominator multiple `t`. -/
theorem exists_selector_block (den n : ℕ) (hd : 0 < den) (K : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t h : ℕ, 0 < t ∧ 0 < h ∧
      (selectorBits (K t) n h : ℝ) / (h * (t * den) : ℝ) < δ := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * (Nat.clog 2 n : ℝ) / δ)
  have ht0 : 0 < t := Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 n : ℝ) / δ).trans_lt ht)
  obtain ⟨h, hh⟩ := exists_nat_gt (2 * (Nat.clog 2 (K t) : ℝ) / δ)
  have hh0 : 0 < h :=
    Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 (K t) : ℝ) / δ).trans_lt hh)
  let B : ℝ := t * den
  have htB : (t : ℝ) ≤ B := by
    change (t : ℝ) ≤ t * den
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have hB1 : 1 ≤ B := (show (1 : ℝ) ≤ t by exact_mod_cast ht0).trans htB
  have hn : 2 * (Nat.clog 2 n : ℝ) < B * δ :=
    ((div_lt_iff₀ hδ).mp ht).trans_le (mul_le_mul_of_nonneg_right htB hδ.le)
  have hK := (div_lt_iff₀ hδ).mp hh
  have hs : (selectorBits (K t) n h : ℝ) ≤ (Nat.clog 2 (K t) : ℝ) + h * (Nat.clog 2 n : ℝ) :=
    by exact_mod_cast selectorBits_le (K t) n h
  have hhB : 0 < (h : ℝ) * B := mul_pos (Nat.cast_pos.mpr hh0) (zero_lt_one.trans_le hB1)
  refine ⟨t, h, ht0, hh0, (div_lt_iff₀ hhB).mpr ?_⟩
  have hK' := hK.trans_le (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg h) hδ.le) hB1)
  nlinarith only [hs, hK', mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hh0)]

/-- A single strictly positive tolerance leaves room for the selector bits
inside the prescribed squared energy coefficient. -/
theorem exists_selector_tolerance (R Q H' : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hR' : R < √H') : ∃ δ > 0, ∀ x : ℝ, 0 ≤ x → x < δ → (R + x * Q) ^ 2 < H' := by
  have hq1 : 0 < Q + 1 := by linarith only [hQ]
  refine ⟨(√H' - R) / (Q + 1), div_pos (sub_pos.mpr hR') hq1, fun x hx hxt => ?_⟩
  have hlt := (lt_div_iff₀ hq1).mp hxt
  have hsq := (sq_lt_sq₀ (add_nonneg hR (mul_nonneg hx hQ)) (Real.sqrt_nonneg H')).mpr
    (show R + x * Q < √H' by linarith only [hx, hlt])
  rwa [Real.sq_sqrt (Real.sqrt_pos.mp (hR.trans_lt hR')).le] at hsq

variable {I : Type*} [Fintype I]

/-- Triangle inequality for the aggregate payload over any finite selector list. -/
theorem widthNorm_sum_le {T : Type*} [Fintype T] (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (x : T → I → ℝ) :
    widthNorm p (fun i => ∑ t, x t i) ≤ ∑ t, widthNorm p (x t) := by
  let y := fun i => ∑ t, x t i
  let d := fun i => y i / p i
  have he : √(distanceEnergy p d) = widthNorm p y := by
    unfold distanceEnergy widthNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    field_simp [(hp i).ne']
  have hy : wireValue y d = widthNorm p y ^ 2 := by
    rw [norm_sq _ _ hp]
    unfold wireValue
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    ring
  have hval : wireValue y d = ∑ t, wireValue (x t) d := by
    unfold wireValue y
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun t _ => wireValue_le p (x t) d hp)
  rw [he, ← Finset.sum_mul, ← hval, hy, sq] at hn
  rcases (Real.sqrt_nonneg (∑ i, y i ^ 2 / p i)).eq_or_lt with h0 | hpos
  · change widthNorm p y ≤ _
    rw [show widthNorm p y = 0 from h0.symm]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · exact le_of_mul_le_mul_right hn hpos

/-- Number of repetitions of a block of width scale `L`. -/
noncomputable def copies (t : ℝ) (L : ℕ) : ℕ := ⌈t / L⌉₊

theorem copies_spec {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 0 < L) :
    t ≤ (copies t L : ℝ) * L ∧ (copies t L : ℝ) * L ≤ t + L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  constructor
  · exact (div_le_iff₀ hL').mp (Nat.le_ceil _)
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hL'.le)).le hL'.le
    rwa [add_mul, div_mul_cancel₀ _ hL'.ne', one_mul] at h

/-- The surplus demand bits can be fixed at both endpoints. -/
theorem copies_dominate (p : I → ℝ) (b base : I → ℕ) {L : ℕ} (hL : 0 < L)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hcover : ∀ i, (b i : ℝ) ≤ widthNorm p (fun j => b j) * z i)
    (hbase : ∀ i, (base i : ℝ) = L * z i) :
    ∀ i, b i ≤ copies (widthNorm p (fun j => b j)) L * base i := by
  intro i
  have hn : 0 ≤ widthNorm p (fun j => b j) := Real.sqrt_nonneg _
  have h := mul_le_mul_of_nonneg_right (copies_spec hn hL).1 (hz i)
  exact_mod_cast (show (b i : ℝ) ≤ (copies (widthNorm p (fun j => b j)) L : ℝ) * base i by
    rw [hbase, ← mul_assoc]; exact (hcover i).trans h)

/-- Given any admitted total payload vector, add the selector bits on every
supply edge. The linear term from rounding the number of blocks is absorbed
by the strict margin in the quadratic coefficient. -/
theorem padded_energy_le (q : I → ℝ) (hq : ∀ i, 0 < q i) {L s : ℕ} (hL : 0 < L)
    {R H' : ℝ} (hR : 0 ≤ R)
    (hgap : (R + s / (L : ℝ) * widthNorm q (fun _ => 1)) ^ 2 < H') :
    ∃ C : ℝ, ∀ (t : ℝ) (v : I → ℕ), 0 ≤ t →
      widthNorm q (fun i => v i) ≤ (copies t L : ℝ) * L * R →
      widthNorm q (fun i => (v i + copies t L * s : ℕ)) ^ 2 ≤ H' * t ^ 2 + C := by
  let A := R + s / (L : ℝ) * widthNorm q (fun _ => 1)
  have hA : 0 ≤ A := add_nonneg hR (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hg : 0 < H' - A ^ 2 := sub_pos.mpr hgap
  refine ⟨H' * A ^ 2 * L ^ 2 / (H' - A ^ 2), fun t v ht hv => ?_⟩
  let u := copies t L
  let c := fun i => ((v i + u * s : ℕ) : ℝ)
  have hnorm : widthNorm q c ≤
      widthNorm q (fun i => v i) + (u * s : ℝ) * widthNorm q (fun _ => 1) :=
    widthNorm_round_le q _ c hq (by positivity) (fun i => Nat.cast_nonneg _) (fun i => by simp [c])
  have hpad : widthNorm q c ≤ (t + L) * A := by
    calc
      _ ≤ (u : ℝ) * L * R + (u * s : ℝ) * widthNorm q (fun _ => 1) :=
        hnorm.trans (add_le_add hv le_rfl)
      _ = ((u : ℝ) * L) * A := by unfold A; field_simp [Nat.cast_ne_zero.mpr hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (copies_spec ht hL).2 hA
  have hpadded : 0 ≤ (t + L) * A := mul_nonneg (add_nonneg ht (Nat.cast_nonneg L)) hA
  apply ((sq_le_sq₀ (Real.sqrt_nonneg _) hpadded).mpr hpad).trans
  rw [← sub_le_iff_le_add']
  apply (le_div_iff₀ hg).mpr
  nlinarith only [sq_nonneg ((H' - A ^ 2) * t - A ^ 2 * L)]

variable {D S : Type*} [Fintype D] [Fintype S]
variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

/-- Choosing the upper demand grid point makes the repeated integer base
widths large enough at every edge, including when all demand widths vanish. -/
theorem exists_padded_grid (G : StrictGrids p q H R) (hp : ∀ i, 0 < p i)
    (t h : ℕ) (ht : 0 < t) (hh : 0 < h) (b : D → ℕ) :
    ∃ z : G.demands, ∀ i,
      b i ≤ copies (widthNorm p (fun j => b j)) (h * (t * G.denominator)) *
        (h * G.demandWidths t z i) := by
  let N := widthNorm p (fun j => (b j : ℝ))
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  let x := fun i => N⁻¹ * (b i : ℝ)
  have hx i : 0 ≤ x i := mul_nonneg (inv_nonneg.mpr hn) (Nat.cast_nonneg _)
  have hnorm : widthNorm p x ≤ 1 := by
    rw [show x = (fun i => N⁻¹ * (b i : ℝ)) from rfl, widthNorm_scale _ _ (inv_nonneg.mpr hn)]
    change N⁻¹ * N ≤ 1
    rcases eq_or_ne N 0 with he | he <;> simp [he]
  obtain ⟨z, hz, hcover⟩ := G.cover x hx hnorm
  refine ⟨⟨z, hz⟩, copies_dominate p b _ (Nat.mul_pos hh (Nat.mul_pos ht G.denominator_pos))
    (realWidths z) (fun i => (hx i).trans (hcover i).1) ?_ ?_⟩
  · intro i
    rcases hn.eq_or_lt with hn0 | hn0
    · have h := coordinate_le p (fun j => (b j : ℝ)) hp i
      change (b i : ℝ) ≤ √(p i) * N at h
      change (b i : ℝ) ≤ N * _
      simpa [← hn0] using h
    · have h := mul_le_mul_of_nonneg_left (hcover i).1 hn
      dsimp only [x] at h
      rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at h
  · intro i
    simp [realWidths, mul_assoc]

/-- Adding the `h` supply grid points for a base selector costs at most `hBR`. -/
theorem base_payload_bound (G : StrictGrids p q H R) (hq : ∀ i, 0 < q i)
    (t h : ℕ) (w : Fin h → G.supplies) :
    widthNorm q (fun i => ((∑ j, G.supplyWidths t (w j) i : ℕ) : ℝ)) ≤
      (h * (t * G.denominator) : ℕ) * R := by
  push_cast
  calc
    _ ≤ ∑ j, widthNorm q (fun i => (G.supplyWidths t (w j) i : ℝ)) := widthNorm_sum_le _ hq _
    _ ≤ ∑ _j : Fin h, ((t * G.denominator : ℕ) : ℝ) * R :=
      Finset.sum_le_sum fun j _ => G.supplyWidths_norm_le t (w j)
    _ = _ := by simp [mul_assoc]

/-- The number of base copies and every coordinate of every admitted outer
payload are bounded linearly in the largest input width. -/
theorem outer_indices_linear (p : D → ℝ) (q : S → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ (M : ℕ) (b : D → ℕ) (v : S → ℕ), (∀ i, b i ≤ M) →
      widthNorm q (fun i => v i) ≤ (copies (widthNorm p (fun i => b i)) L : ℝ) * L * R →
      (copies (widthNorm p (fun i => b i)) L : ℝ) ≤ C * (M + 1) ∧
      ∀ i, (v i : ℝ) ≤ C * (M + 1) := by
  let P := widthNorm p (fun _ => 1)
  let Q := ∑ i, √(q i)
  let C := max (P + L) (Q * R * (P + L))
  refine ⟨C, fun M b v hb hv => ?_⟩
  let N := widthNorm p (fun i => (b i : ℝ))
  let u := copies N L
  have hN : N ≤ M * P := by
    calc
      N ≤ widthNorm p (fun _ => (M : ℝ) * 1) := norm_mono p _ _ hp
        (fun i => Nat.cast_nonneg _) (fun i => by simpa using hb i)
      _ = M * P := widthNorm_scale _ _ (Nat.cast_nonneg _)
  have hp0 : 0 ≤ P := Real.sqrt_nonneg _
  have hu : (u : ℝ) * L ≤ (P + L) * (M + 1) := by
    have h := (copies_spec (show 0 ≤ N from Real.sqrt_nonneg _) hL).2
    change (u : ℝ) * L ≤ N + L at h
    nlinarith only [h, hN, hp0, mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) (Nat.cast_nonneg L)]
  constructor
  · have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact (le_mul_of_one_le_right (Nat.cast_nonneg u) h1).trans
      (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro i
    have hi : √(q i) ≤ Q := Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (q j))
      (Finset.mem_univ i)
    have hq0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    calc
      (v i : ℝ) ≤ √(q i) * widthNorm q (fun j => v j) := coordinate_le q (fun j => (v j : ℝ)) hq i
      _ ≤ Q * ((u : ℝ) * L * R) := mul_le_mul hi hv (Real.sqrt_nonneg _) hq0
      _ = Q * R * ((u : ℝ) * L) := by ring
      _ ≤ Q * R * ((P + L) * (M + 1)) := mul_le_mul_of_nonneg_left hu (mul_nonneg hq0 hR)
      _ ≤ C * (M + 1) := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

end MotifWidths

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.FlatteningBlockRank
section
/-!
# Rank of a block diagonal flattening

The linear map of a block diagonal matrix acts independently on the two
coordinate blocks, so its range is isomorphic to the product of their ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks add under direct sums of rectangular matrices over any field. -/
theorem rank_fromBlocks_zero {k m n i j : Type*} [Field k]
    [Fintype n] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let f := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let g := A.mulVecLin.prodMap B.mulVecLin
  let e := LinearEquiv.sumArrowLequivProdArrow m i k k
  let d := LinearEquiv.sumArrowLequivProdArrow n j k k
  have h : e.toLinearMap.comp f = g.comp d.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inl y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inr y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
  have he : f.range.map e.toLinearMap = g.range := by
    rw [← LinearMap.range_comp, h, d.range_comp]
  calc
    _ = Module.finrank k g.range := (e.ofSubmodules f.range g.range he).finrank_eq
    _ = Module.finrank k (A.mulVecLin.range × B.mulVecLin.range) := by
      rw [show g.range = A.mulVecLin.range.prod B.mulVecLin.range from LinearMap.range_prodMap _ _]
      exact (Submodule.prodEquiv _ _).finrank_eq
    _ = _ := Module.finrank_prod

end WireTensor

end VPVNP
end Computability
end OAI
end
