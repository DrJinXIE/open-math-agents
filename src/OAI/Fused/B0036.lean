-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Card
import OAI.LinearAlgebra.SpectralBooks.PolynomialOverhead
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import OAI.LinearAlgebra.SpectralBooks.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation
import OAI.LinearAlgebra.SpectralBooks.Crossing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log

-- SOURCE OAI.LinearAlgebra.SpectralBooks.MultinomialExpansion
section
/-! # Counting exponent vectors in a multinomial expansion

The degree-`m` terms in a power of a finite sum are indexed by the functions
in `Finset.piAntidiag univ m`. The number of such profiles grows polynomially
in `m`, and each coefficient is bounded by the total number of words.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Placing every letter at a single index gives a degree profile. -/
theorem degreeProfiles_nonempty [Nonempty ι] (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).Nonempty := by
  let i := Classical.arbitrary ι
  refine ⟨fun j ↦ if j = i then m else 0, ?_⟩
  simp

/-- Each entry of a degree profile lies between zero and its total degree. -/
theorem degreeProfiles_card_le (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).card ≤ (m + 1) ^ Fintype.card ι := by
  let S := piAntidiag (univ : Finset ι) m
  let encode (k : S) (i : ι) : Fin (m + 1) :=
    ⟨k.val i, Nat.lt_succ_of_le (by
      rw [← (mem_piAntidiag.mp k.property).1]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))⟩
  have h : Function.Injective encode := by
    intro k l hkl
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun hkl i)
  simpa [S] using Fintype.card_le_of_injective encode h

/-- Each multinomial coefficient counts a subset of the length-`m` words. -/
theorem multinomial_le_wordCount {m : ℕ} {k : ι → ℕ}
    (hk : k ∈ piAntidiag univ m) :
    Nat.multinomial univ k ≤ Fintype.card ι ^ m := by
  have htotal : Fintype.card ι ^ m = ∑ q ∈ piAntidiag (univ : Finset ι) m,
      Nat.multinomial univ q := by
    simpa using sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun _ ↦ (1 : ℕ)) m
  rw [htotal]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hk

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SubadditiveSpectralBound
section
/-!
# Ordinary sums at the diagonal exponent

A multiplicative subadditive evaluation bounded by `n^p` on the positive
naturals satisfies the corresponding finite-sum bound with coefficient
`L^p`. In each power of the sum there are polynomially many exponent profiles.
Each multinomial coefficient costs at most `(L^p)^m`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A ι : Type*} [CommSemiring A] [Fintype ι] [Nonempty ι]
variable (v : A →* ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
  (hadd : ∀ x y, v (x + y) ≤ v x + v y)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) ≤ (n : ℝ≥0) ^ p)

omit [Nonempty ι] in
include hp hnat in
private theorem spectralMonomial_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B)
    {m : ℕ} {k : ι → ℕ} (hdeg : ∑ i, k i = m)
    (hcoeff : Nat.multinomial univ k ≤ Fintype.card ι ^ m) :
    v ((Nat.multinomial univ k : A) * ∏ i, (x i) ^ k i) ≤
      ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
  have hc := hnat _ (Nat.multinomial_pos univ k)
  have hcoef' : (Nat.multinomial univ k : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) ^ m := by
    exact_mod_cast hcoeff
  have hpow : ((Fintype.card ι : ℝ≥0) ^ m) ^ p = ((Fintype.card ι : ℝ≥0) ^ p)^m := by
    rw [← NNReal.rpow_natCast_mul, mul_comm (m : ℝ) p, NNReal.rpow_mul_natCast]
  have hprod : ∏ i, (v (x i)) ^ k i ≤ B ^ m := calc
    _ ≤ ∏ i, B ^ k i := Finset.prod_le_prod fun i _ => by gcongr; exact hx i
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [map_mul, map_prod, map_pow, mul_pow]
  exact mul_le_mul' (hc.trans ((NNReal.rpow_le_rpow hcoef' hp).trans_eq hpow)) hprod

include hp hadd hnat in
/-- A multiplicative subadditive evaluation pays at most the diagonal price
times the greatest summand value in every nonempty finite sum. -/
theorem subadditiveSpectral_sum_le (x : ι → A) {B : ℝ≥0} (hx : ∀ i, v (x i) ≤ B) :
    v (∑ i, x i) ≤ (Fintype.card ι : ℝ≥0) ^ p * B := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card ι)
  intro m _
  let profiles := (univ : Finset ι).piAntidiag m
  let term (k : ι → ℕ) := (Nat.multinomial univ k : A) * ∏ i, (x i)^k i
  have hcard : (profiles.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι := by
    exact_mod_cast degreeProfiles_card_le (ι := ι) m
  calc
    v (∑ i, x i) ^ m = v (∑ k ∈ profiles, term k) := by
      rw [← map_pow, Finset.sum_pow_eq_sum_piAntidiag]
    _ ≤ ∑ k ∈ profiles, v (term k) :=
      Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty (ι := ι) m) term
    _ ≤ ∑ _k ∈ profiles, ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by
      apply Finset.sum_le_sum
      intro k hk
      exact spectralMonomial_le v hp hnat x hx (Finset.mem_piAntidiag.mp hk).1
        (multinomial_le_wordCount hk)
    _ = (profiles.card : ℝ≥0) * ((Fintype.card ι : ℝ≥0) ^ p * B) ^ m := by simp
    _ ≤ _ := by gcongr

include hp hadd hnat in
/-- The binary case of the exact finite-sum bound. -/
theorem subadditiveSpectral_add_le (a b : A) :
    v (a + b) ≤ (2 : ℝ≥0) ^ p * max (v a) (v b) := by
  have h := subadditiveSpectral_sum_le v hp hadd hnat ![a, b] (B := max (v a) (v b)) (by
    intro i
    fin_cases i <;> simp)
  simpa [Fin.sum_univ_two] using h

include hp hadd hnat in
/-- Taking logarithms selects a positive summand at the diagonal price
`p * log₂ L`, including the case of a vanishing diagonal exponent. -/
theorem subadditiveSpectral_exists_logb_summand (x : ι → A) (hs : 0 < v (∑ i, x i)) :
    ∃ i, 0 < v (x i) ∧ Real.logb 2 (v (∑ j, x j)) ≤
      Real.logb 2 (v (x i)) + p * Real.logb 2 (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (x j)
  have h := subadditiveSpectral_sum_le v hp hadd hnat x hi
  have hi' : 0 < v (x i) := pos_of_mul_pos_right (hs.trans_le h) (by positivity)
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h' : (v (∑ j, x j) : ℝ) ≤ (Fintype.card ι : ℝ) ^ p * (v (x i) : ℝ) := by
    exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hs) h'
  rw [Real.logb_mul (Real.rpow_pos_of_pos hcard _).ne' (by exact_mod_cast hi'.ne'),
    Real.logb_rpow_eq_mul_logb_of_pos hcard, add_comm] at hlog
  exact ⟨i, hi', hlog⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralNormalization
section
/-! # Normalized spectral evaluations on a subset of sites

A multiplicative subadditive evaluation monotone under inclusion of summands
becomes additive after taking the reciprocal diagonal power. This gives the
normalization on a subset of positive diameter in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A : Type*} [CommSemiring A] (v : A →* ℝ≥0) {p : ℝ} (hp : 0 < p)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) = (n : ℝ≥0) ^ p)

/-- Reciprocal diagonal power on a subset of positive diagonal price. -/
noncomputable def normalizeSpectral (p : ℝ) : A →* ℝ≥0 := (NNReal.rpowMonoidHom p⁻¹).comp v

include hp hnat in
private theorem normalizeSpectral_natCast (n : ℕ) (hn : 0 < n) :
    normalizeSpectral v p (n : A) = (n : ℝ≥0) := by
  change v (n : A) ^ p⁻¹ = _
  rw [hnat n hn, ← NNReal.rpow_mul, mul_inv_cancel₀ hp.ne', NNReal.rpow_one]

include hp hnat in
/-- The reciprocal power of a multiplicative, subadditive evaluation whose
value increases on adjoining direct summands is additive. -/
theorem normalizeSpectral_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) (x : ι → A) :
    normalizeSpectral v p (∑ i, x i) = ∑ i, normalizeSpectral v p (x i) := by
  classical
  let w := normalizeSpectral v p
  let a := ∑ i, x i
  let b := ∑ i, w (x i)
  have hw (z : A) : w z ^ p = v z := by
    change (v z ^ p⁻¹) ^ p = v z
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
  have hpow (m : ℕ) : v a ^ m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (b ^ p)^m ∧
      b^m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (w a)^m := by
    let J := (univ : Finset ι).piAntidiag m
    let t (k : ι → ℕ) : A := (Nat.multinomial univ k : A) * ∏ i, (x i)^(k i)
    have ha : a ^ m = ∑ k ∈ J, t k := Finset.sum_pow_eq_sum_piAntidiag univ x m
    have hb : b ^ m = ∑ k ∈ J, w (t k) := by
      dsimp only [b]
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      apply Finset.sum_congr rfl
      intro k _
      simp only [t, map_mul, map_prod, map_pow]
      rw [show w (Nat.multinomial univ k : A) = (Nat.multinomial univ k : ℝ≥0) from
        normalizeSpectral_natCast v hp hnat _ (Nat.multinomial_pos univ k)]
    have hcard : (J.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1)^Fintype.card ι := by
      exact_mod_cast degreeProfiles_card_le (ι := ι) m
    constructor
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : v (t k) ≤ (b ^ p)^m := by
        rw [← hw, ← NNReal.rpow_mul_natCast, mul_comm p (m : ℝ), NNReal.rpow_natCast_mul]
        apply NNReal.rpow_le_rpow _ hp.le
        rw [hb]
        exact Finset.single_le_sum (f := fun j => w (t j)) (fun _ _ => by positivity) hk
      rw [← map_pow, ha]
      calc
        v (∑ k ∈ J, t k) ≤ ∑ k ∈ J, v (t k) :=
          Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty m) t
        _ ≤ ∑ _k ∈ J, (b^p)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (b^p)^m := by simp
        _ ≤ _ := by gcongr
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : w (t k) ≤ (w a)^m := by
        rw [← map_pow, ha, ← J.add_sum_erase t hk]
        exact NNReal.rpow_le_rpow (hsub _ _) (inv_nonneg.mpr hp.le)
      rw [hb]
      calc
        ∑ k ∈ J, w (t k) ≤ ∑ _k ∈ J, (w a)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (w a)^m := by simp
        _ ≤ _ := by gcongr
  change w a = b
  apply le_antisymm
  · apply (NNReal.rpow_le_rpow_iff hp).mp
    rw [hw]
    exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).1
  · exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).2

include hp hnat in
/-- Normalization produces the semiring homomorphism of the restricted
spectrum when the evaluation vanishes at zero. -/
noncomputable def normalizeSpectralHom (hzero : v 0 = 0)
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) : A →+* ℝ≥0 where
  __ := normalizeSpectral v p
  map_zero' := by
    change v 0 ^ p⁻¹ = 0
    rw [hzero, NNReal.zero_rpow (inv_ne_zero hp.ne')]
  map_add' a b := by
    simpa [Fin.sum_univ_two] using normalizeSpectral_sum v hp hnat hadd hsub ![a, b]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectrumComparisonExtension
section
/-! # Restricting strict spectral comparisons along a semiring homomorphism -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

/-- Strict comparison by all spectral points of the target implies weak comparison by
every normalized source point monotone for the induced preorder, provided the target
admits comparison of positive powers up to a fixed natural multiple. -/
theorem le_of_strict_restricted_spectral_comparison
    {S T : Type*} [CommSemiring S] [CommSemiring T] [Preorder T]
    (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n)
    (x y : S)
    (gap : ∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val (i x) < g.val (i y)) :
    f x ≤ f y := by
  have hne (z : S) : i (z + 1) ≠ 0 := by
    intro hz
    have hle := hmono (z + 1) 0 (by simp [hz])
    simp at hle
  obtain ⟨C, _, hC⟩ := hcompare (i (x + 1)) (i (y + 1)) (hne x) (hne y) (by
    intro g
    simp only [map_add, map_one, g.2.2.2.1]
    exact add_lt_add_left (gap g) _)
  have hle : f (x + 1) ≤ f (y + 1) := by
    apply nnreal_le_of_pow_le_polynomial_mul_pow C
    intro m hm
    have hp := hmono ((x + 1) ^ m) (C • (y + 1) ^ m) (by simpa using hC m hm)
    simp only [map_pow, nsmul_eq_mul, map_mul, map_natCast] at hp
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hnat : C ≤ (m + 1) ^ C :=
      (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hnat
  simpa using hle

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectrumPolynomialSeparation
section
/-!
# Combining finitely many spectral inequalities

Clearing denominators gives a common right-hand side in a finite family of
comparisons. Taking powers and summing then turns the family into one strict
comparison, with the opposite inequality at every point of the given set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Topology
open Filter

section

/-- Suppose one point satisfies every strict comparison in a finite family,
while each member of a set of points reverses at least one. If the right-hand
sides are positive there, two semiring elements separate the point from the set. -/
theorem exists_separating_pair_of_finite {S J : Type*} [CommSemiring S] [Fintype J]
    (A B : J → S) (f : S →+* ℝ≥0) (G : Set (S →+* ℝ≥0))
    (hf : ∀ j, f (A j) < f (B j))
    (hpos : ∀ g ∈ G, ∀ j, 0 < g (B j))
    (hG : ∀ g ∈ G, ∃ j, g (B j) < g (A j)) :
    ∃ X Y : S, f X < f Y ∧ ∀ g ∈ G, g Y < g X := by
  classical
  let D := ∏ j, B j
  let C (j : J) := A j * ∏ i ∈ Finset.univ.erase j, B i
  have hD (j : J) : D = B j * ∏ i ∈ Finset.univ.erase j, B i :=
    (Finset.mul_prod_erase _ B (Finset.mem_univ j)).symm
  have hB (j : J) : 0 < f (B j) := zero_le.trans_lt (hf j)
  have hd : 0 < f D := by
    simp only [D, map_prod]
    exact Finset.prod_pos fun j _ ↦ hB j
  have hc (j : J) : f (C j) < f D := by
    rw [hD j]
    simp only [C, map_mul, map_prod]
    exact mul_lt_mul_of_pos_right (hf j) (Finset.prod_pos fun i _ ↦ hB i)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ j, (f (C j) / f D) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one hd).mpr (hc j))
  obtain ⟨n, hsum, hn⟩ := ((hlim.eventually_lt_const zero_lt_one).and
    (eventually_gt_atTop 0)).exists
  refine ⟨∑ j, (C j) ^ n, D ^ n, ?_, ?_⟩
  · simp only [map_sum, map_pow]
    apply (div_lt_one (pow_pos hd n)).mp
    simpa only [div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul] using hsum
  · intro g hg
    obtain ⟨j, hj⟩ := hG g hg
    have hj' : g D < g (C j) := by
      rw [hD j]
      simp only [C, map_mul, map_prod]
      exact mul_lt_mul_of_pos_right hj (Finset.prod_pos fun i _ ↦ hpos g hg i)
    simp only [map_sum, map_pow]
    exact (pow_lt_pow_left₀ hj' zero_le hn.ne').trans_le
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ g (C i) ^ n) (Finset.mem_univ j))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectrumSeparation
section
/-! # Separating distinct semiring evaluations

A rational threshold between the two values of a separating tensor can be
expressed using natural-number constants in the semiring. Adding one to
each side makes both tensors strictly positive at every normalized point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal
section

private theorem exists_nat_threshold {x y : ℝ≥0} (h : x < y) :
    ∃ n m : ℕ, x * n < m ∧ (m : ℝ≥0) < y * n := by
  have hxy : (x : ℝ) < (y : ℝ) := h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((y : ℝ) - x))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hn
  let m := ⌊(x : ℝ) * n⌋₊ + 1
  have hl : (x : ℝ) * n < m := by
    simpa [m] using Nat.lt_floor_add_one ((x : ℝ) * n)
  have hr : (m : ℝ) < (y : ℝ) * n := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ (x : ℝ) * n by positivity), hgap]
  exact ⟨n, m, by exact_mod_cast hl, by exact_mod_cast hr⟩

private theorem opposing_of_lt {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    {x : S} (h : f x < g x) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨n, m, hf, hg⟩ := exists_nat_threshold h
  refine ⟨x * n + 1, (m : S) + 1, ?_, ?_, ?_⟩
  · simpa using hf
  · simpa using hg
  · intro e
    simp only [map_add, map_mul, map_natCast, map_one]
    exact ⟨by positivity, by positivity⟩

/-- Two different normalized semiring homomorphisms order some pair of
tensors oppositely, with both evaluations positive everywhere. -/
theorem exists_opposing_evaluations {S : Type*} [Semiring S] (f g : S →+* ℝ≥0)
    (hne : f ≠ g) :
    ∃ B C : S, f B < f C ∧ g C < g B ∧ ∀ e : S →+* ℝ≥0, 0 < e B ∧ 0 < e C := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! hall
    exact hne (RingHom.ext hall)
  rcases lt_or_gt_of_ne hx with hf | hg
  · exact opposing_of_lt f g hf
  · obtain ⟨B, C, h₁, h₂, hp⟩ := opposing_of_lt g f hg
    exact ⟨C, B, h₂, h₁, fun e => (hp e).symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortNetwork
section
/-!
# Scalar contraction and decorations of a network

Each oriented edge has a tail port and a head port. Loops still have two
ports, and distinct edges may have the same endpoints. The local coordinate
at a vertex is one index for each incident port. The transformation below
implements the sum over vertex decorations by adding the two endpoint
decorations to the index of every wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- A network with distinguishable wires and two ports per wire. -/
structure PortGraph (V E : Type*) where
  tail : E → V
  head : E → V

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

/-- Incoming and outgoing ports are distinguished even for a loop. -/
def vertex (e : E) : Bool → V
  | false => G.tail e
  | true => G.head e

/-- The ports belonging to one vertex. -/
abbrev Port (v : V) := {p : E × Bool // G.vertex p.1 p.2 = v}

/-- Read the entries on all ports of a vertex from a global wire assignment. -/
def atVertex {A : E → Type*} (a : (e : E) → A e) (v : V) (p : G.Port v) : A p.1.1 := a p.1.1

variable {K : Type*} [CommSemiring K] [Fintype V] [Fintype E]

/-- Multiply local entries and sum over all shared wire indices. -/
def contraction {A : E → Type*} [∀ e, Fintype (A e)]
    (U : (v : V) → ((p : G.Port v) → A p.1.1) → K) : K :=
  ∑ a, ∏ v, U v (G.atVertex a v)

variable (D : Type*) [Fintype D]

/-- The index of a decorated wire contains the old tensor index and the
decorations of its two ends, in tail-to-head order. -/
abbrev DecoratedIndex (A : E → Type*) (e : E) := A e × D × D

private def ownDecoration (p : Bool) (pair : D × D) : D := if p then pair.2 else pair.1

/-- A transformed table accepts one decoration consistent with the record
on every port. The tail of each edge checks its two endpoint decorations.
The original table may already include any vertex tests. -/
def decoratedTable {A : E → Type*}
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) (v : V)
    (a : (p : G.Port v) → DecoratedIndex D A p.1.1) : K :=
  ∑ d : D, if (∀ p : G.Port v, ownDecoration D p.1.2 (a p).2 = d) ∧
      (∀ p : G.Port v, p.1.2 = false → valid p.1.1 (a p).2.1 (a p).2.2)
    then U v d (fun p => (a p).1) else 0

private theorem decorated_product {A : E → Type*}
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) (a : (e : E) → DecoratedIndex D A e) :
    (∏ v, G.decoratedTable D U valid v (G.atVertex a v)) =
      ∑ d : V → D, if (∀ e, (a e).2 = (d (G.tail e), d (G.head e))) ∧
        (∀ e, valid e (d (G.tail e)) (d (G.head e))) then
          ∏ v, U v (d v) (G.atVertex (fun e => (a e).1) v) else 0 := by
  rw [show (∏ v, G.decoratedTable D U valid v (G.atVertex a v)) = _ from Fintype.prod_sum _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  apply propext
  constructor
  · intro h
    have header (e : E) : (a e).2 = (d (G.tail e), d (G.head e)) :=
      Prod.ext ((h (G.tail e)).1 ⟨(e,false), rfl⟩) ((h (G.head e)).1 ⟨(e,true), rfl⟩)
    refine ⟨header, fun e => ?_⟩
    have hh := (h (G.tail e)).2 ⟨(e,false), rfl⟩ rfl
    change valid e (a e).2.1 (a e).2.2 at hh
    simpa only [header] using hh
  · rintro ⟨hh, hv⟩ v
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, b⟩, rfl⟩
      cases b <;> simp [atVertex, ownDecoration, hh, vertex]
    · rintro ⟨⟨e,b⟩, _⟩ (rfl : b = false)
      simpa [atVertex, hh] using hv e

/-- Packing both endpoint decorations onto every wire implements exactly the
sum over legal decorations, over every commutative semiring. An isolated
vertex contributes its sum over permitted local decorations. -/
theorem contraction_decoratedTable {A : E → Type*} [∀ e, Fintype (A e)]
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) :
    G.contraction (G.decoratedTable D U valid) =
      ∑ d : V → D, if ∀ e, valid e (d (G.tail e)) (d (G.head e)) then
        G.contraction (fun v => U v (d v)) else 0 := by
  unfold contraction
  simp_rw [G.decorated_product D U valid]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hv : ∀ e, valid e (d (G.tail e)) (d (G.head e))
  · simp only [hv, implies_true, and_true, ite_true]
    let enc (a : (e : E) → A e) (e : E) : DecoratedIndex D A e :=
      (a e, d (G.tail e), d (G.head e))
    symm
    apply Fintype.sum_of_injective enc
    · exact Function.LeftInverse.injective (g := fun z e => (z e).1) (fun _ => rfl)
    · intro a ha
      apply ite_eq_right
      intro h
      apply ha
      refine ⟨fun e => (a e).1, funext fun e => ?_⟩
      exact Prod.ext rfl (h e).symm
    · intro a
      simp [enc]
  · simp [hv]

end PortGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortPinning
section
/-!
# Pinning a connected rooted port graph by local names

If the vertex and edge names form a local bijection onto a connected graph,
every name has the same fiber size. Having exactly one preimage of the root
forces a global isomorphism. Distinct port numbers at a vertex make this
root-preserving naming unique, including edge names in a multigraph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D}

/-- One can move across a wire in either direction. -/
def Adj (G : PortGraph V E) (x y : V) : Prop :=
  ∃ e : E, ∃ b : Bool, G.vertex e b = x ∧ G.vertex e (!b) = y

/-- All vertices are reachable from the distinguished root. -/
def ConnectedFrom (G : PortGraph V E) (root : V) : Prop :=
  ∀ v, Relation.ReflTransGen G.Adj root v

/-- A consistent naming is a local bijection on incident ports, preserving
incoming and outgoing directions. -/
structure Covering (G : PortGraph V E) (H : PortGraph W D) where
  vertexName : V → W
  edgeName : E → D
  incidence : ∀ e b, vertexName (G.vertex e b) = H.vertex (edgeName e) b
  lift : ∀ (d : D) (b : Bool) (v : V), vertexName v = H.vertex d b →
    ∃! e : E, G.vertex e b = v ∧ edgeName e = d

namespace Covering

private theorem unique_next (f : Covering G H) {x y : W}
    (hx : ∃! v, f.vertexName v = x) (hxy : H.Adj x y) : ∃! v, f.vertexName v = y := by
  obtain ⟨d,b,rfl,rfl⟩ := hxy
  obtain ⟨v,hv,hu⟩ := hx
  obtain ⟨e,he,heu⟩ := f.lift d b v hv
  refine ⟨G.vertex e (!b), (f.incidence _ _).trans (by rw [he.2]), ?_⟩
  intro u huf
  obtain ⟨e',he',_⟩ := f.lift d (!b) u huf
  have htail : G.vertex e' b = v := hu _ ((f.incidence _ _).trans (by rw [he'.2]))
  have ee : e' = e := heu _ ⟨htail, he'.2⟩
  exact he'.1.symm.trans (congrArg (fun t => G.vertex t (!b)) ee)

/-- With a single root preimage the fiber of each other vertex is a singleton. -/
theorem unique_vertex (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) (x : W) : ∃! v, f.vertexName v = x := by
  induction connected x with
  | refl => exact root
  | tail _ hxy ih => exact unique_next f ih hxy

/-- The local tests uniquely identify both endpoints and wires of the pinned graph. -/
theorem bijective_names (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName := by
  have verts := f.unique_vertex connected root
  have edges (d : D) : ∃! e, f.edgeName e = d := by
    obtain ⟨v,hv,hu⟩ := verts (H.tail d)
    obtain ⟨e,he,heu⟩ := f.lift d false v hv
    refine ⟨e, he.2, fun e' he' => heu _ ⟨hu _ ((f.incidence _ false).trans (by rw [he']; rfl)), he'⟩⟩
  exact ⟨(Function.bijective_iff_existsUnique _).mpr verts, (Function.bijective_iff_existsUnique _).mpr edges⟩

/-- Number the two kinds of ports at each vertex. Two consistent namings
agree at the root, and each port then determines the unique next edge and
vertex name. -/
theorem names_unique (f g : Covering G H) (label : D → Bool → ℕ)
    (local_inj : ∀ e d b, H.vertex e b = H.vertex d b → label e b = label d b → e = d)
    (sameLabels : ∀ e b, label (f.edgeName e) b = label (g.edgeName e) b)
    {r : V} (connected : G.ConnectedFrom r) (root : f.vertexName r = g.vertexName r) :
    f.vertexName = g.vertexName ∧ f.edgeName = g.edgeName := by
  have atEdge (e : E) (b : Bool) (h : f.vertexName (G.vertex e b) = g.vertexName (G.vertex e b)) :
      f.edgeName e = g.edgeName e :=
    local_inj _ _ _ ((f.incidence _ _).symm.trans (h.trans (g.incidence _ _))) (sameLabels _ _)
  have v (x : V) : f.vertexName x = g.vertexName x := by
    induction connected x with
    | refl => exact root
    | tail _ hxy ih =>
      obtain ⟨e,b,rfl,rfl⟩ := hxy
      rw [f.incidence, g.incidence, atEdge e b ih]
  exact ⟨funext v, funext fun e => atEdge e false (v _)⟩

end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortWiring
section
/-!
# Contracting the wiring tensor against vertex tables

Writing the state of each vertex independently turns the edge identifications
into a tensor coefficient. After a local restriction of this tensor, the
original tables can be multiplied by the transposes of the restricting
matrices. The entries may lie in any commutative algebra over the field
of the restricting matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E) (A : E → Type*) {K : Type*} [CommSemiring K]

/-- The independent states at a vertex give one index for each incident port. -/
abbrev State (v : V) := (p : G.Port v) → A p.1.1

/-- The tensor product of the identity wires, grouped by vertex. -/
def wiring (x : (v : V) → G.State A v) : K :=
  if ∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then 1 else 0

/-- An independent tuple of local states either fails an edge check, or
comes from exactly one global edge assignment. -/
theorem contraction_eq_wiring [Fintype V] [Fintype E] [∀ e, Fintype (A e)]
    (U : (v : V) → G.State A v → K) :
    G.contraction U = ∑ x, G.wiring A x * ∏ v, U v (x v) := by
  unfold contraction
  apply Fintype.sum_of_injective (G.atVertex (A := A))
  · exact Function.LeftInverse.injective (g := fun z e => z (G.tail e) ⟨(e,false),rfl⟩)
      (fun _ => rfl)
  · intro x hx
    have bad : ¬∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ := by
      intro h
      apply hx
      refine ⟨fun e => x (G.tail e) ⟨(e,false),rfl⟩, ?_⟩
      funext v p
      obtain ⟨⟨e,b⟩,hv⟩ := p
      subst v
      cases b with
      | false => rfl
      | true => exact h e
    simp [wiring, bad]
  · intro a
    simp [wiring, atVertex]

end PortGraph

/-- The pairing of a tensor with a family of local tables, allowing the
tables to have coefficients in an extension algebra. -/
def tablePairing {V K R : Type*} [Fintype V] [CommSemiring K] [CommSemiring R]
    (h : K →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (X : (∀ v, A v) → K)
    (U : ∀ v, A v → R) : R :=
  ∑ x, h (X x) * ∏ v, U v (x v)

/-- Transpose the local matrices while keeping the ambient coefficient ring
of the circuit. This holds at each choice of the patch's free stub indices. -/
theorem tablePairing_of_restriction {V K R : Type*} [Fintype V] [CommSemiring K] [CommSemiring R]
    (h : K →+* R) {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (Y : (∀ v, B v) → K) (X : (∀ v, A v) → K) (res : Crossing.IsRestriction Y X) (U : ∀ v, B v → R) :
    ∃ M : ∀ v, B v → A v → K,
      tablePairing h Y U = tablePairing h X (fun v a => ∑ b, h (M v b a) * U v b) := by
  obtain ⟨M, hM⟩ := res
  refine ⟨M, ?_⟩
  simp only [tablePairing, hM, map_sum, map_mul, map_prod, Finset.sum_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPortViews
section
/-! # Local certificates for bounded-radius port views

The four slots at each visit are indexed by departure port number. Each occupied
slot gives the arrival port at the other end of that same wire and the view from
there. Padding unoccupied slots with `none` gives one encoding even for a vertex
of degree zero. The alphabet `A` carries the base fields and the vertex type.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

/-- Port numbers, with the four possible port positions indexed from zero. -/
abbrev FourPortNumbering := (v : V) → G.Port v ↪ Fin 4

/-- Degree at most four provides the slots needed by the certificate. -/
theorem exists_fourPortNumbering [∀ v, Fintype (G.Port v)]
    (h : ∀ v, Fintype.card (G.Port v) ≤ 4) : Nonempty G.FourPortNumbering := by
  classical
  exact ⟨fun v => (Function.Embedding.nonempty_of_card_le (β := Fin 4) (by simpa using h v)).some⟩

/-- The paired port on the same wire, retaining its new incoming/outgoing side. -/
def pairedPort {v : V} (p : G.Port v) : G.Port (G.vertex p.1.1 (!p.1.2)) :=
  ⟨(p.1.1, !p.1.2), rfl⟩

/-- The neighbor and its arrival port as seen from a numbered departure slot. -/
noncomputable def portStep (num : G.FourPortNumbering) (v : V) (i : Fin 4) : Option (V × Fin 4) := by
  classical
  exact if h : ∃ p : G.Port v, num v p = i then
    let p := h.choose
    some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) else none

@[simp] theorem portStep_port (num : G.FourPortNumbering) {v : V} (p : G.Port v) :
    G.portStep num v (num v p) = some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) := by
  classical
  have h : ∃ q : G.Port v, num v q = num v p := ⟨p, rfl⟩
  unfold portStep
  rw [dite_eq_left h]
  exact congrArg (fun q : G.Port v => some (G.vertex q.1.1 (!q.1.2), num _ (G.pairedPort q)))
    ((num v).injective h.choose_spec)

@[simp] theorem portStep_missing (num : G.FourPortNumbering) (v : V) (i : Fin 4)
    (h : ¬∃ p : G.Port v, num v p = i) : G.portStep num v i = none := by
  classical
  simp [portStep, h]

universe u

/-- The tree of walks of length at most `r`, including a slot for every possible
one-port continuation, including immediate reversal of the previous step. -/
def PortView (A : Type u) : ℕ → Type u
  | 0 => A
  | r + 1 => A × (Fin 4 → Option (Fin 4 × PortView A r))

namespace PortView

variable {A : Type u}

/-- Remove the final layer of a view, retaining all earlier arrival ports. -/
def truncate : (r : ℕ) → PortView A (r + 1) → PortView A r
  | 0, z => z.1
  | r + 1, z => (z.1, fun i => (z.2 i).map (fun a => (a.1, truncate r a.2)))

variable {G} (num : G.FourPortNumbering) (base : V → A)

/-- The genuine records, obtained by traversing the actual paired ports. -/
noncomputable def actual : (r : ℕ) → V → PortView A r
  | 0, v => base v
  | r + 1, v => (base v, fun i => (G.portStep num v i).map (fun a => (a.2, actual r a.1)))

/-- The vertex checks its own base data and its unused slots. Each departure
port checks the arrival at its partner and compares the suffix to the partner's
record truncated by one level. All comparisons involve just one vertex or wire. -/
def LocalTests : (r : ℕ) → (V → PortView A r) → Prop
  | 0, z => ∀ v, z v = base v
  | r + 1, z => ∀ v, (z v).1 = base v ∧ ∀ i, (z v).2 i =
      (G.portStep num v i).map (fun a => (a.2, truncate r (z a.1)))

/-- The vertex predicate reads just the root entry and slots not occupied by a port. -/
def VertexTest (v : V) : (r : ℕ) → PortView A r → Prop
  | 0, z => z = base v
  | _ + 1, z => z.1 = base v ∧ ∀ i, (¬∃ p : G.Port v, num v p = i) → z.2 i = none

/-- The endpoint predicate reads the two records on one wire, checking arrival
and the suffix in the direction of the chosen departure port. -/
def PortTest {v : V} (p : G.Port v) : (r : ℕ) → PortView A r → PortView A r → Prop
  | 0, _, _ => True
  | r + 1, z, w => z.2 (num v p) = some (num _ (G.pairedPort p), truncate r w)

/-- Both endpoint tests apply to a loop as well as to an ordinary wire. -/
def EdgeTest (e : E) (r : ℕ) (z w : PortView A r) : Prop :=
  PortTest num (v := G.tail e) ⟨(e, false), rfl⟩ r z w ∧
  PortTest num (v := G.head e) ⟨(e, true), rfl⟩ r w z

/-- The view test factors into a predicate at each vertex and a predicate on
pairs of records at the endpoints of each oriented edge. -/
theorem localTests_iff_vertex_edge (r : ℕ) (z : V → PortView A r) :
    LocalTests num base r z ↔ (∀ v, VertexTest num base v r (z v)) ∧
      ∀ e, EdgeTest num e r (z (G.tail e)) (z (G.head e)) := by
  cases r with
  | zero => exact ⟨fun h => ⟨h, fun _ => ⟨trivial, trivial⟩⟩, fun h => h.1⟩
  | succ r =>
    constructor
    · intro h
      have hp {v : V} (p : G.Port v) : PortTest num p (r + 1) (z v) (z (G.vertex p.1.1 (!p.1.2))) := by
        simpa only [PortTest, portStep_port, Option.map_some] using (h v).2 (num v p)
      exact ⟨fun v => ⟨(h v).1, fun i hi => by rw [(h v).2, portStep_missing _ _ _ _ hi]; rfl⟩,
        fun e => ⟨hp (v := G.tail e) ⟨(e, false), rfl⟩, hp (v := G.head e) ⟨(e, true), rfl⟩⟩⟩
    · rintro ⟨hv, he⟩ v
      refine ⟨(hv v).1, fun i => ?_⟩
      by_cases h : ∃ p : G.Port v, num v p = i
      · obtain ⟨⟨⟨e, b⟩, rfl⟩, rfl⟩ := h
        rw [portStep_port, Option.map_some]
        cases b with
        | false => exact (he e).1
        | true => exact (he e).2
      · rw [portStep_missing _ _ _ _ h]
        exact (hv v).2 i h

private theorem truncate_actual (r : ℕ) (v : V) :
    truncate r (actual num base (r + 1) v) = actual num base r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    apply Prod.ext
    · rfl
    · funext i
      change (((G.portStep num v i).map (fun a => (a.2, actual num base (r + 1) a.1))).map _) = _
      cases h : G.portStep num v i with
      | none => change _ = (G.portStep num v i).map _; rw [h]; rfl
      | some a =>
        change some (a.2, truncate r (actual num base (r + 1) a.1)) = (G.portStep num v i).map _
        rw [h, ih]
        rfl

theorem actual_valid (r : ℕ) : LocalTests num base r (actual num base r) := by
  cases r with
  | zero => exact fun _ => rfl
  | succ r =>
    intro v
    refine ⟨rfl, fun i => ?_⟩
    change (G.portStep num v i).map _ = (G.portStep num v i).map _
    simp only [truncate_actual]

private theorem truncate_valid {r : ℕ} {z : V → PortView A (r + 1)}
    (hz : LocalTests num base (r + 1) z) : LocalTests num base r (fun v => truncate r (z v)) := by
  cases r with
  | zero => exact fun v => (hz v).1
  | succ r =>
    intro v
    refine ⟨(hz v).1, fun i => ?_⟩
    change ((z v).2 i).map _ = _
    rw [(hz v).2]
    cases G.portStep num v i <;> rfl

/-- A global family of locally consistent records is precisely the genuine view
at every vertex, including for loops, parallel wires and isolated vertices. -/
theorem localTests_iff {r : ℕ} (z : V → PortView A r) :
    LocalTests num base r z ↔ z = actual num base r := by
  refine ⟨fun hz => ?_, fun he => he ▸ actual_valid num base r⟩
  induction r with
  | zero => exact funext hz
  | succ r ih =>
    have h := ih (fun v => truncate r (z v)) (truncate_valid num base hz)
    funext v
    apply Prod.ext (hz v).1
    funext i
    have hh (w : V) : truncate r (z w) = actual num base r w := congrFun h w
    change (z v).2 i = (G.portStep num v i).map (fun a => (a.2, actual num base r a.1))
    simpa only [hh] using (hz v).2 i

/-- There is exactly one view assignment passing the vertex and edge tests. -/
theorem existsUnique_localTests (r : ℕ) : ∃! z, LocalTests num base r z :=
  ⟨actual num base r, actual_valid num base r, fun z hz => (localTests_iff num base z).mp hz⟩

/-- The view alphabet is finite at every fixed radius. -/
noncomputable instance instFintype [Fintype A] (r : ℕ) : Fintype (PortView A r) := by
  classical
  induction r with
  | zero => exact ‹Fintype A›
  | succ r ih =>
    letI := ih
    exact inferInstanceAs (Fintype (A × (Fin 4 → Option (Fin 4 × PortView A r))))

private theorem card_succ [Fintype A] (r : ℕ) :
    Fintype.card (PortView A (r + 1)) = Fintype.card A * (4 * Fintype.card (PortView A r) + 1) ^ 4 := by
  change Fintype.card (A × (Fin 4 → Option (Fin 4 × PortView A r))) = _
  simp

/-- A polynomial bound on the base alphabet gives a polynomial bound on the
entire bounded-radius view alphabet, uniformly in the graph. -/
theorem card_le_pow [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Fintype.card (PortView A r) ≤ (2 * N) ^ ((d + 12) * 5 ^ r) := by
  have htwo : 2 ≤ 2 * N := by omega
  have hone : 1 ≤ 2 * N := by omega
  induction r with
  | zero =>
    change Fintype.card A ≤ _
    exact hA.trans (pow_le_pow_right' hone (by simp))
  | succ r ih =>
    let m := (d + 12) * 5 ^ r
    have hm : d + 12 ≤ m := by
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hslot : 4 * Fintype.card (PortView A r) + 1 ≤ (2 * N) ^ (m + 3) := by
      have hpos : 0 < (2 * N) ^ m := pow_pos (by omega) _
      calc
        _ ≤ (2 * N) ^ m * 5 := by change Fintype.card (PortView A r) ≤ (2 * N) ^ m at ih; omega
        _ ≤ (2 * N) ^ m * (2 * N) ^ 3 := by
          apply Nat.mul_le_mul_left
          exact (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left htwo 3)
        _ = _ := (pow_add ..).symm
    rw [card_succ]
    calc
      _ ≤ (2 * N) ^ d * ((2 * N) ^ (m + 3)) ^ 4 := Nat.mul_le_mul hA (Nat.pow_le_pow_left hslot 4)
      _ = (2 * N) ^ (d + (m + 3) * 4) := by rw [pow_add (2 * N) d _, pow_mul (2 * N) (m + 3) 4]
      _ ≤ _ := by
        apply pow_le_pow_right' hone
        rw [pow_succ, ← Nat.mul_assoc]
        change d + (m + 3) * 4 ≤ m * 5
        omega

/-- Each possible view has a distinct bit encoding of length at most a fixed
multiple of `⌈log₂(2N)⌉`. In the patch certificate the radius is `2K + 2`. -/
theorem exists_bitEncoding [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Nonempty (PortView A r ↪ (Fin (((d + 12) * 5 ^ r) * Nat.clog 2 (2 * N)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm, pow_mul]
  exact (card_le_pow r hN hA).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end PortView
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.PlanarLabelFields
section
/-! # Numbered darts in vertex face certificates

The local face entry for a dart gives the vertex name and one-based port number
of the reported minimum, followed by its forward distance. Vacant port slots
carry three zeros.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

variable {V E : Type*} (G : PortGraph V E) (num : G.FourPortNumbering) (name : V → ℕ)

/-- A vertex name and one-based port number identify a dart. -/
def dartCode (p : E × Bool) : ℕ × ℕ :=
  (name (G.vertex p.1 p.2), (num _ ⟨p, rfl⟩).val + 1)

theorem dartCode_injective (hn : Function.Injective name) :
    Function.Injective (dartCode G num name) := by
  have eq_ports {v w : V} (p : G.Port v) (q : G.Port w) (hv : v = w)
      (hp : (num v p).val + 1 = (num w q).val + 1) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((num v).injective (Fin.ext (Nat.succ.inj hp)))
  intro p q h
  exact eq_ports ⟨p, rfl⟩ ⟨q, rfl⟩ (hn (congrArg Prod.fst h)) (congrArg Prod.snd h)

variable (report : E × Bool → (E × Bool) × ℕ)

/-- Read the report for the dart at a numbered slot; pad unused slots by zeros. -/
noncomputable def slotFace (v : V) (i : Fin 4) : ℕ × ℕ × ℕ :=
  match Function.partialInv (num v) i with
  | none => (0, 0, 0)
  | some p =>
    let (m, d) := report p.val
    let c := dartCode G num name m
    (c.1, c.2, d)

@[simp] theorem slotFace_port {v : V} (p : G.Port v) :
    slotFace G num name report v (num v p) =
      ((dartCode G num name (report p.val).1).1,
       (dartCode G num name (report p.val).1).2, (report p.val).2) := by
  simp only [slotFace, Function.partialInv_left (num v).injective p]

@[simp] theorem slotFace_none (v : V) (i : Fin 4) (h : ¬∃ p, num v p = i) :
    slotFace G num name report v i = (0, 0, 0) := by
  simp [slotFace, Function.partialInv, h]

/-- The collection of local slot fields determines the entire dart report. -/
theorem slotFace_injective (hn : Function.Injective name) :
    Function.Injective (slotFace G num name) := by
  intro f g he
  funext p
  let q : G.Port (G.vertex p.1 p.2) := ⟨p, rfl⟩
  have h := congrFun (congrFun he (G.vertex p.1 p.2)) (num _ q)
  simp only [slotFace_port] at h
  have hc := congrArg (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1)) h
  exact Prod.ext (dartCode_injective G num name hn hc) (congrArg (fun a => a.2.2) h)

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortTreeCover
section
/-! # Recognition of a replacement tree from its local port roles

Orienting each tree edge toward a root gives one parent edge for every other
vertex. A local covering lifts this edge uniquely. Following lifted parent
edges to their root assigns a root preimage to each vertex of the cover.
Both ends of an edge have the same assigned root, so the assignment is
constant on each connected component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D} {r : W}

/-- Rooted description of an internally wired tree with arbitrary original
edge orientations. The edge at each nonroot vertex joins it to a vertex of
smaller depth, and these parent edges exhaust the internal wires exactly once. -/
structure RootedTreeData (H : PortGraph W D) (r : W) where
  edge : {w : W // w ≠ r} ≃ D
  side : {w : W // w ≠ r} → Bool
  at_child : ∀ w, H.vertex (edge w) (side w) = w.val
  depth : W → ℕ
  toward_root : ∀ w, depth (H.vertex (edge w) (!(side w))) < depth w.val

namespace RootedTreeData

/-- A parent-edge descent connects the root to every role of the tree. -/
theorem connected (T : RootedTreeData H r) : H.ConnectedFrom r := by
  intro w
  induction w using (measure T.depth).wf.induction with
  | h w ih =>
    by_cases hw : w = r
    · subst w
      exact .refl
    let s : {w : W // w ≠ r} := ⟨w, hw⟩
    refine (ih _ (T.toward_root s)).tail ⟨T.edge s, !(T.side s), rfl, ?_⟩
    simpa only [Bool.not_not] using T.at_child s

end RootedTreeData

/-- Vertices in the component containing a given internal tree vertex. -/
abbrev ComponentVertex (G : PortGraph V E) (v₀ : V) :=
  {v : V // Relation.ReflTransGen G.Adj v₀ v}

/-- A wire lies in the component exactly when its tail does. -/
abbrev ComponentEdge (G : PortGraph V E) (v₀ : V) :=
  {e : E // Relation.ReflTransGen G.Adj v₀ (G.tail e)}

private theorem component_tail_iff {v₀ : V} (e : E) (b : Bool) :
    Relation.ReflTransGen G.Adj v₀ (G.tail e) ↔ Relation.ReflTransGen G.Adj v₀ (G.vertex e b) := by
  cases b
  · exact Iff.rfl
  · exact ⟨fun h => h.tail ⟨e, false, rfl, rfl⟩, fun h => h.tail ⟨e, true, rfl, rfl⟩⟩

/-- The port graph of one connected component, retaining both endpoint directions. -/
def component (G : PortGraph V E) (v₀ : V) : PortGraph (G.ComponentVertex v₀) (G.ComponentEdge v₀) where
  tail e := ⟨G.tail e.val, e.property⟩
  head e := ⟨G.head e.val, (component_tail_iff e.val true).mp e.property⟩

@[simp] theorem component_vertex_val {v₀ : V} (e : G.ComponentEdge v₀) (b : Bool) :
    ((G.component v₀).vertex e b).val = G.vertex e.val b := by cases b <;> rfl

/-- Any lifted walk from the chosen vertex stays in its internal component. -/
theorem component_connected (G : PortGraph V E) (v₀ : V) :
    (G.component v₀).ConnectedFrom ⟨v₀, .refl⟩ := by
  rintro ⟨x, hx⟩
  induction hx with
  | refl => exact .refl
  | tail h hstep ih =>
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (h₁.symm ▸ h)⟩
    exact ih.tail ⟨e', b, Subtype.ext ((component_vertex_val _ _).trans h₁),
      Subtype.ext ((component_vertex_val _ _).trans h₂)⟩

namespace Covering

noncomputable section
open scoped Classical

variable (f : Covering G H) (T : RootedTreeData H r)

private def upEdge (v : V) (h : f.vertexName v ≠ r) : E :=
  let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
  (f.lift (T.edge s) (T.side s) v (T.at_child s).symm).exists.choose

private theorem upEdge_spec (v : V) (h : f.vertexName v ≠ r) :
    let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
    G.vertex (f.upEdge T v h) (T.side s) = v ∧ f.edgeName (f.upEdge T v h) = T.edge s :=
  (f.lift _ _ v (T.at_child ⟨f.vertexName v, h⟩).symm).exists.choose_spec

private def upVertex (v : V) (h : f.vertexName v ≠ r) : V :=
  G.vertex (f.upEdge T v h) (!(T.side ⟨f.vertexName v, h⟩))

private theorem upVertex_depth (v : V) (h : f.vertexName v ≠ r) :
    T.depth (f.vertexName (f.upVertex T v h)) < T.depth (f.vertexName v) := by
  rw [upVertex, f.incidence, (f.upEdge_spec T v h).2]
  exact T.toward_root _

/-- End of the unique lift of the parent path from a vertex to the root role. -/
private def rootLift (v : V) : V :=
  if h : f.vertexName v = r then v else rootLift (f.upVertex T v h)
termination_by T.depth (f.vertexName v)
decreasing_by exact f.upVertex_depth T v h

private theorem rootLift_name (v : V) : f.vertexName (f.rootLift T v) = r := by
  induction v using (measure (T.depth ∘ f.vertexName)).wf.induction with
  | h v ih =>
    rw [rootLift]
    split_ifs with hv
    · exact hv
    · exact ih _ (f.upVertex_depth T v hv)

private theorem rootLift_edge (e : E) :
    f.rootLift T (G.vertex e false) = f.rootLift T (G.vertex e true) := by
  let s := T.edge.symm (f.edgeName e)
  have he : T.edge s = f.edgeName e := T.edge.apply_symm_apply _
  let b := T.side s
  have hv : f.vertexName (G.vertex e b) = s.val := by rw [f.incidence, ← he]; exact T.at_child s
  have hn : f.vertexName (G.vertex e b) ≠ r := hv ▸ s.property
  have hs : (⟨f.vertexName (G.vertex e b), hn⟩ : {w : W // w ≠ r}) = s := Subtype.ext hv
  have hu : f.upEdge T (G.vertex e b) hn = e := by
    apply (f.lift (T.edge s) b (G.vertex e b) (hv.trans (T.at_child s).symm)).unique
    · simpa only [hs] using f.upEdge_spec T (G.vertex e b) hn
    · exact ⟨rfl, he.symm⟩
  have h : f.rootLift T (G.vertex e b) = f.rootLift T (G.vertex e (!b)) := by
    rw [rootLift, dite_eq_right hn, upVertex, hu, hs]
  cases hb : b
  · simpa only [hb, Bool.not_false] using h
  · simpa only [hb, Bool.not_true] using h.symm

include T

/-- On a connected component of a port cover of a tree, exactly one vertex
carries the root role. The connected source may be based at any vertex. -/
theorem unique_root_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    ∃! v, f.vertexName v = r := by
  have same (v : V) : f.rootLift T v₀ = f.rootLift T v := by
    induction hc v with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨e, b, rfl, rfl⟩ := hadj
      apply ih.trans
      cases b
      · exact f.rootLift_edge T e
      · exact (f.rootLift_edge T e).symm
  refine ⟨f.rootLift T v₀, f.rootLift_name T _, fun v hv => ?_⟩
  simpa only [rootLift.eq_def f T v, dite_eq_left hv] using (same v).symm

/-- A locally bijective role assignment identifies a whole connected
internal component with one copy of its designated tree, on vertices and
on labelled edges. No pinned root in the component is required. -/
theorem bijective_names_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName :=
  f.bijective_names T.connected (f.unique_root_of_tree T hc)

/-- Restrict the local role map to the connected component of one actual
vertex. Every lift of a port used here belongs to that component. -/
def onComponent (v₀ : V) : Covering (G.component v₀) H where
  vertexName x := f.vertexName x.val
  edgeName e := f.edgeName e.val
  incidence e b := by rw [component_vertex_val, f.incidence]
  lift d b x h := by
    obtain ⟨e, he, hu⟩ := f.lift d b x.val h
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (he.1.symm ▸ x.property)⟩
    refine ⟨e', ⟨Subtype.ext ((component_vertex_val _ _).trans he.1), he.2⟩, ?_⟩
    intro y hy
    exact Subtype.ext (hu _ ⟨(component_vertex_val y b).symm.trans (congrArg Subtype.val hy.1), hy.2⟩)

/-- Even when the internal-edge graph is disconnected, each of its components
contains precisely one vertex of every role and one copy of every internal
tree edge. -/
theorem bijective_component_names_of_tree (v₀ : V) :
    Function.Bijective (fun x : G.ComponentVertex v₀ => f.vertexName x.val) ∧
    Function.Bijective (fun e : G.ComponentEdge v₀ => f.edgeName e.val) :=
  (f.onComponent v₀).bijective_names_of_tree T (G.component_connected v₀)

end
end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortPatchContraction
section
/-! # Contraction across a partition into patches

An edge with both endpoints in the same patch is summed out there. A cut
edge carries one shared index into the two patch tensors. This separates
the original scalar contraction into open patch contractions and permits
their independent replacement by sums of open tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

variable {V E J : Type*} (G : PortGraph V E) (p : V → J)

/-- Edges whose two endpoint vertices belong to different patches. -/
abbrev CrossEdge := {e : E // p (G.tail e) ≠ p (G.head e)}

/-- The edges internal to patch `j`, including loops. -/
abbrev PatchInternal (j : J) := {e : E // p (G.tail e) = j ∧ p (G.head e) = j}

/-- The cut edges incident to patch `j`. Each contributes one stub there. -/
abbrev PatchBoundary (j : J) :=
  {e : G.CrossEdge p // p (G.tail e.val) = j ∨ p (G.head e.val) = j}

/-- Wire assignments split into one assignment on the cut edges and one
assignment on the internal edges of each patch. -/
def patchAssignmentEquiv (A : E → Type*) :
    ((e : E) → A e) ≃
      ((e : G.CrossEdge p) → A e.val) × ((j : J) → (e : G.PatchInternal p j) → A e.val) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun z e := if h : p (G.tail e) = p (G.head e) then
    z.2 (p (G.tail e)) ⟨e, rfl, h.symm⟩ else z.1 ⟨e, h⟩
  left_inv a := by funext e; dsimp; split <;> rfl
  right_inv z := by
    refine Prod.ext (funext fun e => by simp [e.property]) ?_
    funext j e
    obtain ⟨e, rfl, h⟩ := e
    simp [h]

variable {A : E → Type*}

/-- Read all local indices at a vertex from this patch's internal assignment
and its fixed stub indices. -/
def patchAtVertex {j : J} (x : (e : G.PatchBoundary p j) → A e.1.1)
    (y : (e : G.PatchInternal p j) → A e.val) (v : {v : V // p v = j}) :
    G.State A v.val := by
  rintro ⟨⟨e, b⟩, hv⟩
  have hit : p (G.tail e) = j ∨ p (G.head e) = j := by
    have h := (congrArg p hv).trans v.property
    cases b with
    | false => exact Or.inl h
    | true => exact Or.inr h
  by_cases h : p (G.tail e) = p (G.head e)
  · have inside : p (G.tail e) = j ∧ p (G.head e) = j := by
      rcases hit with ht | hh
      · exact ⟨ht, h.symm.trans ht⟩
      · exact ⟨h.trans hh, hh⟩
    exact y ⟨e, inside⟩
  · exact x ⟨⟨e, h⟩, hit⟩

private theorem patchAtVertex_of_global (a : (e : E) → A e) {j : J} (v : {v : V // p v = j}) :
    G.patchAtVertex p (fun e => a e.1.1) (fun e => a e.1) v = G.atVertex a v.1 := by
  funext port
  obtain ⟨⟨e,b⟩, hv⟩ := port
  simp only [patchAtVertex, atVertex]
  split <;> rfl

variable {K : Type*} [CommSemiring K] [Fintype V] [Fintype E] [∀ e, Fintype (A e)]

/-- Contract all internal wires of a patch with its incident stub indices fixed. -/
def patchContraction (U : (v : V) → G.State A v → K) (j : J)
    (x : (e : G.PatchBoundary p j) → A e.1.1) : K :=
  ∑ y : (e : G.PatchInternal p j) → A e.1, ∏ v : {v : V // p v = j},
    U v.val (G.patchAtVertex p x y v)

variable [Fintype J]

/-- Independent patch contractions glue to the original scalar network.
Every cut wire is identified once and summed over once. -/
theorem contraction_eq_patchContractions (U : (v : V) → G.State A v → K) :
    G.contraction U = ∑ x : (e : G.CrossEdge p) → A e.val,
      ∏ j, G.patchContraction p U j (fun e => x e.val) := by
  unfold contraction patchContraction
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (G.patchAssignmentEquiv p A)
  intro a
  simp only [patchAssignmentEquiv, Equiv.coe_fn_mk, patchAtVertex_of_global]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv p).symm _ _ (fun _ => rfl)

/-- Replacing each open patch tensor by a finite sum expands the network
as a sum indexed by one choice of replacement in each patch. -/
theorem contraction_eq_sum_patchReplacements (U : (v : V) → G.State A v → K)
    (R : J → Type*) [∀ j, Fintype (R j)]
    (T : (j : J) → R j → ((e : G.PatchBoundary p j) → A e.1.1) → K)
    (h : ∀ j s, G.patchContraction p U j s = ∑ r, T j r s) :
    G.contraction U = ∑ r : (j : J) → R j, ∑ x : (e : G.CrossEdge p) → A e.val,
      ∏ j, T j (r j) (fun e => x e.val) := by
  rw [G.contraction_eq_patchContractions p U]
  simp_rw [h, Fintype.prod_sum]
  exact Finset.sum_comm

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PortPatchSubstitution
section
/-!
# Simultaneous substitution of open tensor networks

A replacement keeps one stub for each original cut edge at each end. Its
internal wires have their own alphabets. Splicing attaches the cut edges at
the prescribed local vertices and retains every internal wire. This applies
in particular to a trivalent tree with boundary stubs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

universe u v w

/-- A finite tensor network with named open stubs. A local entry reads the
internal ports and the open stubs attached at that vertex. -/
structure OpenNetwork (S : Type*) (D : S → Type u) (K : Type*) where
  Vertex : Type v
  Wire : Type w
  graph : PortGraph Vertex Wire
  Index : Wire → Type u
  attach : S → Vertex
  table : (v : Vertex) → graph.State Index v → ((s : {s : S // attach s = v}) → D s.val) → K
  [vertexFintype : Fintype Vertex]
  [wireFintype : Fintype Wire]
  [indexFintype : ∀ e, Fintype (Index e)]

attribute [instance] OpenNetwork.vertexFintype OpenNetwork.wireFintype OpenNetwork.indexFintype

/-- Sum the internal assignments, holding the stub assignment fixed. -/
def OpenNetwork.eval {S K : Type*} {D : S → Type*} [CommSemiring K]
    (T : OpenNetwork S D K) (s : (b : S) → D b) : K :=
  ∑ y : (e : T.Wire) → T.Index e, ∏ v, T.table v (T.graph.atVertex y v) (fun b => s b.val)

variable {V E J K : Type*} (G : PortGraph V E) (p : V → J) {A : E → Type u}

/-- One finite open network for each patch, with the original cut wires as
its boundary and the corresponding original index types on those wires. -/
abbrev PatchNetworks (A : E → Type u) (K : Type*) :=
  (j : J) → OpenNetwork.{u,v,v} (G.PatchBoundary p j) (fun b => A b.1.1) K

variable (T : G.PatchNetworks p A K)

/-- Keep the cut wires, add each new internal wire in its own patch, and
attach each end of each cut wire at its prescribed replacement vertex. -/
def splice : PortGraph ((j : J) × (T j).Vertex)
    (G.CrossEdge p ⊕ ((j : J) × (T j).Wire)) where
  tail
    | .inl e => ⟨p (G.tail e.1), (T _).attach ⟨e, Or.inl rfl⟩⟩
    | .inr ⟨j, e⟩ => ⟨j, (T j).graph.tail e⟩
  head
    | .inl e => ⟨p (G.head e.1), (T _).attach ⟨e, Or.inr rfl⟩⟩
    | .inr ⟨j, e⟩ => ⟨j, (T j).graph.head e⟩

/-- The old alphabet on cut wires and each replacement's alphabet on its
own internal wires. -/
def spliceIndex : G.CrossEdge p ⊕ ((j : J) × (T j).Wire) → Type u
  | .inl e => A e.1
  | .inr ⟨j, e⟩ => (T j).Index e

instance [∀ e, Fintype (A e)] (e) : Fintype (G.spliceIndex p T e) := by
  cases e with
  | inl e => exact inferInstanceAs (Fintype (A e.1))
  | inr e => exact (T e.1).indexFintype e.2

private def spliceInternalPort {j : J} {v : (T j).Vertex} (b : (T j).graph.Port v) :
    (G.splice p T).Port ⟨j, v⟩ :=
  ⟨(.inr ⟨j, b.1.1⟩, b.1.2), by
    obtain ⟨⟨e,i⟩, he⟩ := b
    cases i <;> exact congrArg (Sigma.mk j) he⟩

private def spliceBoundaryPort {j : J} {v : (T j).Vertex}
    (b : {s : G.PatchBoundary p j // (T j).attach s = v}) : (G.splice p T).Port ⟨j, v⟩ :=
  ⟨(.inl b.1.1, if p (G.tail b.1.1.1) = j then false else true), by
    obtain ⟨⟨e, he⟩, rfl⟩ := b
    dsimp only
    split_ifs with h
    · subst j
      rfl
    · obtain ht | rfl := he
      · exact (h ht).elim
      · rfl⟩

/-- Read a table of the spliced graph by indexing the internal ports and
the external ports landing at this vertex. -/
def spliceTable (v : (j : J) × (T j).Vertex) :
    (G.splice p T).State (G.spliceIndex p T) v → K :=
  fun z => (T v.1).table v.2 (fun b => z (G.spliceInternalPort p T b))
    (fun b => z (G.spliceBoundaryPort p T b))

variable [Fintype J] [Fintype E] [∀ e, Fintype (A e)] [CommSemiring K]

/-- Gluing the open network on each patch has exactly the contraction of the
explicit spliced port graph. -/
theorem contraction_splice :
    (G.splice p T).contraction (G.spliceTable p T) =
      ∑ x : (e : G.CrossEdge p) → A e.1, ∏ j, (T j).eval (fun b => x b.1) := by
  unfold contraction OpenNetwork.eval
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let : DecidableEq (G.CrossEdge p ⊕ ((j : J) × (T j).Wire)) := Classical.decEq _
  apply Fintype.sum_equiv ((Equiv.sumPiEquivProdPi (G.spliceIndex p T)).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun j e => (T j).Index e))))
  intro z
  rw [Fintype.prod_sigma]
  rfl

/-- Simultaneous local replacement by a finite sum of open networks yields a
sum of contractions of genuine spliced port graphs. -/
theorem contraction_eq_sum_splices [Fintype V] (U : (v : V) → G.State A v → K)
    (R : J → Type*) [∀ j, Fintype (R j)]
    (N : (j : J) → R j → OpenNetwork (G.PatchBoundary p j) (fun b => A b.1.1) K)
    (h : ∀ j s, G.patchContraction p U j s = ∑ r, (N j r).eval s) :
    G.contraction U = ∑ r : (j : J) → R j,
      (G.splice p (fun j => N j (r j))).contraction (G.spliceTable p (fun j => N j (r j))) := by
  simp_rw [G.contraction_splice p]
  exact G.contraction_eq_sum_patchReplacements p U R (fun j r => (N j r).eval) h

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAssembly
section
/-!
# Assembling patches by their named boundary ports

The cut wires and their attachment to the *named stubs* survive replacement.
The vertex at a stub can change. A single boundary pairing therefore specifies
both the old and new closed graphs, even in configurations with parallel wires
or loops inside a patch. Each cut wire has exactly one tail and one head.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

universe u

/-- The incidence data of a finite patch, with one attachment vertex per
named stub. -/
structure OpenPiece (S : Type u) where
  Vertex : Type u
  Edge : Type u
  graph : PortGraph Vertex Edge
  attach : S → Vertex
  [vertexFintype : Fintype Vertex]
  [edgeFintype : Fintype Edge]

attribute [instance] OpenPiece.vertexFintype OpenPiece.edgeFintype

/-- A pairing of the stubs of the different occurrences. The equivalence
keeps both ports of every exterior edge and precludes dangling stubs. -/
structure StubPairing {J : Type u} (S : J → Type u) where
  Wire : Type u
  [wireFintype : Fintype Wire]
  ends : Wire × Bool ≃ Σ j, S j
  cross : ∀ e, (ends (e,false)).1 ≠ (ends (e,true)).1

attribute [instance] StubPairing.wireFintype

namespace StubPairing

variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))

/-- One copy of every piece vertex. -/
abbrev Vertex := Σ j, (P j).Vertex

/-- Retain the single set of exterior wires and allocate disjoint copies
of the wires internal to each occurrence. -/
abbrev Edge := C.Wire ⊕ Σ j, (P j).Edge

/-- The landing site of either end of a cut wire. -/
def outside (e : C.Wire) (b : Bool) : Vertex P :=
  ⟨(C.ends (e,b)).1, (P _).attach (C.ends (e,b)).2⟩

/-- Gluing along the pairing gives an oriented multigraph. -/
def assemble : PortGraph (Vertex P) (C.Edge P) where
  tail
    | .inl e => C.outside P e false
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.tail e⟩
  head
    | .inl e => C.outside P e true
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.head e⟩

@[simp] theorem vertex_exterior (e : C.Wire) (b : Bool) :
    (C.assemble P).vertex (.inl e) b = C.outside P e b := by cases b <;> rfl

@[simp] theorem vertex_internal (j : J) (e : (P j).Edge) (b : Bool) :
    (C.assemble P).vertex (.inr ⟨j,e⟩) b = ⟨j, (P j).graph.vertex e b⟩ := by cases b <;> rfl

/-- The cut wires of the assembled graph are exactly the original paired
wires. In particular deleting the internal wires does not identify any
parallel cut edges. -/
def exteriorEquiv : C.Wire ≃ (C.assemble P).CrossEdge Sigma.fst where
  toFun e := ⟨.inl e, C.cross e⟩
  invFun e := match e with
    | ⟨.inl e,_⟩ => e
    | ⟨.inr ⟨_,_⟩, h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,h⟩
    rcases e with e | ⟨j,e⟩
    · rfl
    · exact False.elim (h rfl)

/-- The internal wires of an assembled occurrence recover its local wire
set, with loops retained. -/
def internalEquiv (j : J) : (P j).Edge ≃ (C.assemble P).PatchInternal Sigma.fst j where
  toFun e := ⟨.inr ⟨j,e⟩, rfl, rfl⟩
  invFun
    | ⟨.inl e,ht,hh⟩ => False.elim (C.cross e (ht.trans hh.symm))
    | ⟨.inr ⟨k,e⟩,ht,_⟩ => (show k = j from ht) ▸ e
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,ht,hh⟩
    rcases e with e | ⟨k,e⟩
    · exact False.elim (C.cross e (ht.trans hh.symm))
    · change k = j at ht
      subst k
      rfl

/-- Relabel a global dart by its occurrence and its local internal dart
or stub. -/
def dartEquiv : C.Edge P × Bool ≃ Σ j, (((P j).Edge × Bool) ⊕ S j) where
  toFun
    | (.inl e,b) => ⟨(C.ends (e,b)).1,.inr (C.ends (e,b)).2⟩
    | (.inr ⟨j,e⟩,b) => ⟨j,.inl (e,b)⟩
  invFun
    | ⟨_,.inr s⟩ => let q := C.ends.symm ⟨_,s⟩; (.inl q.1,q.2)
    | ⟨j,.inl (e,b)⟩ => (.inr ⟨j,e⟩,b)
  left_inv := by
    rintro ⟨e,b⟩
    rcases e with e | ⟨j,e⟩
    · simp
    · rfl
  right_inv := by
    rintro ⟨j,(⟨e,b⟩ | s)⟩
    · rfl
    · change (fun d : Σ j, S j => (⟨d.1, Sum.inr d.2⟩ : Σ j, (((P j).Edge × Bool) ⊕ S j)))
        (C.ends (C.ends.symm ⟨j,s⟩)) = _
      rw [Equiv.apply_symm_apply]

/-- The local vertex of an internal dart or named stub. -/
def owner (j : J) : ((P j).Edge × Bool) ⊕ S j → (P j).Vertex
  | .inl (e,b) => (P j).graph.vertex e b
  | .inr s => (P j).attach s

theorem dartEquiv_owner (q : C.Edge P × Bool) :
    (C.assemble P).vertex q.1 q.2 =
      ⟨(C.dartEquiv P q).1, owner P _ (C.dartEquiv P q).2⟩ := by
  rcases q with ⟨(e | ⟨j,e⟩),b⟩ <;> cases b <;> rfl

private def localFiber {D V : J → Type u} (f : (j : J) → D j → V j) (j : J) (v : V j) :
    {q : Σ j, D j // (⟨q.1,f q.1 q.2⟩ : Σ j, V j) = ⟨j,v⟩} ≃ {d : D j // f j d = v} where
  toFun := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    exact ⟨d, (Sigma.mk.inj_iff.mp h).2.eq⟩
  invFun d := ⟨⟨j,d.1⟩, congrArg (Sigma.mk j) d.2⟩
  left_inv := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    rfl
  right_inv _ := rfl

/-- At an assembled vertex the local ports consist exactly of the internal
ports and the stubs attached at that vertex. -/
def portEquiv (j : J) (v : (P j).Vertex) :
    (C.assemble P).Port ⟨j,v⟩ ≃ (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v} :=
  ((C.dartEquiv P).subtypeEquiv (fun q => by rw [C.dartEquiv_owner P q])).trans
    ((localFiber (owner P) j v).trans Equiv.subtypeSum)

end StubPairing
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPartition
section
/-! # Recovering an original graph by gluing its induced patches -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

noncomputable section
open scoped Classical

universe u
variable {V E J : Type u} (G : PortGraph V E) (p : V → J) [Fintype V] [Fintype E]

/-- A cut edge supplies one named stub in each of its endpoint occurrences. -/
def boundaryPairing : StubPairing (G.PatchBoundary p) where
  Wire := G.CrossEdge p
  ends :=
    { toFun := fun q => if q.2 then ⟨p (G.head q.1.1),⟨q.1,Or.inr rfl⟩⟩
        else ⟨p (G.tail q.1.1),⟨q.1,Or.inl rfl⟩⟩
      invFun := fun s => (s.2.1, if p (G.tail s.2.1.1) = s.1 then false else true)
      left_inv := by
        rintro ⟨e,(_|_)⟩ <;> simp [e.property]
      right_inv := by
        rintro ⟨j,⟨e,h⟩⟩
        rcases h with rfl | rfl <;> simp [e.property] }
  cross e := e.property

/-- The induced old patch, keeping both internal edges and all outside stubs. -/
def originalPiece (j : J) : OpenPiece (G.PatchBoundary p j) where
  Vertex := {v : V // p v = j}
  Edge := G.PatchInternal p j
  graph :=
    { tail := fun e => ⟨G.tail e.1,e.property.1⟩
      head := fun e => ⟨G.head e.1,e.property.2⟩ }
  attach s := if h : p (G.tail s.1.1) = j then ⟨G.tail s.1.1,h⟩
    else ⟨G.head s.1.1,s.property.resolve_left h⟩

def originalVertexEquiv : StubPairing.Vertex (G.originalPiece p) ≃ V :=
  Equiv.sigmaFiberEquiv p

/-- Recover the original edge name by forgetting whether this was an internal
edge or an exterior wire. -/
def originalEdgeEquiv : (G.boundaryPairing p).Edge (G.originalPiece p) ≃ E where
  toFun
    | .inl e => e.1
    | .inr ⟨_,e⟩ => e.1
  invFun e := if h : p (G.tail e) = p (G.head e) then .inr ⟨_,⟨e,rfl,h.symm⟩⟩
    else .inl ⟨e,h⟩
  left_inv := by
    rintro (⟨e,h⟩ | ⟨j,⟨e,ht,hh⟩⟩)
    · simp [h]
    · subst j
      simp [hh.symm]
  right_inv e := by by_cases h : p (G.tail e) = p (G.head e) <;> simp [h]

theorem original_incidence (e : (G.boundaryPairing p).Edge (G.originalPiece p)) (b : Bool) :
    G.originalVertexEquiv p (((G.boundaryPairing p).assemble (G.originalPiece p)).vertex e b) =
      G.vertex (G.originalEdgeEquiv p e) b := by
  rcases e with e | ⟨j,e⟩
  · cases b with
    | false =>
      change ((G.originalPiece p (p (G.tail e.1))).attach ⟨e,Or.inl rfl⟩).1 = G.tail e.1
      simp [originalPiece]
    | true =>
      change ((G.originalPiece p (p (G.head e.1))).attach ⟨e,Or.inr rfl⟩).1 = G.head e.1
      simp [originalPiece, e.property]
  · cases b <;> rfl

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end
