-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0090
import OAI.Fused.B0069
import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.LinearAlgebra.SpectralBooks.Asymptotic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.FractionRing
import OAI.Fused.B0042x1
import OAI.Fused.B0046x3
import OAI.LinearAlgebra.MatrixMultiplication.Rectangular.Growth
import OAI.Fused.B0058x2
import OAI.Fused.B0045
import OAI.LinearAlgebra.SpectralBooks.SignedWitness

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Circuit
section
/-! # From formal scalar circuits to tensor rank

At a product gate only two new products of linear forms enter the bidegree
`(1,1)` component. We maintain one shared list of these products across *all*
registers, so fan-out and multiple matrix entries incur no additional cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators
noncomputable section

variable {F A B I R : Type*} [Field F]

/-- Number of scalar multiplication gates. Register loads, additions and
subtractions contribute zero. -/
def multiplicationCount : {r : ℕ} → Program F I r → ℕ
  | _, .nil => 0
  | _, .step p (.mul _ _) => multiplicationCount p + 1
  | _, .step p _ => multiplicationCount p

omit [Field F] in
theorem multiplicationCount_le_cost {r : ℕ} (p : Program F I r) :
    multiplicationCount p ≤ p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => cases g <;> simp [multiplicationCount, Gate.cost] <;> omega

private abbrev InputPoly (F A B : Type*) [Field F] := MvPolynomial (A ⊕ B) F

/-- The coefficient of the squarefree monomial indexed by a left and a right input. -/
def mixedPart (p : InputPoly F A B) (x : A) (y : B) : F :=
  constantCoeff (pderiv (Sum.inr y) (pderiv (Sum.inl x) p))

private def leftPart (p : InputPoly F A B) (x : A) : F :=
  constantCoeff (pderiv (Sum.inl x) p)

private def rightPart (p : InputPoly F A B) (y : B) : F :=
  constantCoeff (pderiv (Sum.inr y) p)

private theorem mixedPart_mul (p q : InputPoly F A B) (x : A) (y : B) :
    mixedPart (p * q) x y =
      constantCoeff q * mixedPart p x y + constantCoeff p * mixedPart q x y +
        leftPart p x * rightPart q y + leftPart q x * rightPart p y := by
  simp only [mixedPart, leftPart, rightPart, pderiv_mul, map_add, map_mul]
  ring

private theorem mixedPart_X (s : A ⊕ B) (x : A) (y : B) :
    mixedPart (X s : InputPoly F A B) x y = 0 := by
  classical
  by_cases h : s = Sum.inl x
  · subst s
    simp [mixedPart]
  · simp [mixedPart, pderiv_X_of_ne h]

/-- A common collection of products can be linearly recombined to give this register. -/
private def InProductSpan {r : ℕ} (a : Fin r → A → F) (b : Fin r → B → F)
    (p : InputPoly F A B) : Prop :=
  ∃ c : Fin r → F, ∀ x y, mixedPart p x y = ∑ t, a t x * b t y * c t

private theorem inProductSpan_add {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan a b (p + q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c + d, fun x y => ?_⟩
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← hc, ← hd, mixedPart, map_add]

private theorem inProductSpan_sub {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan a b (p - q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c - d, fun x y => ?_⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← hc, ← hd, mixedPart, map_sub]

private theorem inProductSpan_insert {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p : InputPoly F A B} (hp : InProductSpan a b p) (u : A → F) (v : B → F) :
    InProductSpan (Fin.cons u a) (Fin.cons v b) p := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨Fin.cons 0 c, fun x y => ?_⟩
  simp [Fin.sum_univ_succ, hc]

private theorem inProductSpan_mul {r : ℕ} {a : Fin r → A → F} {b : Fin r → B → F}
    {p q : InputPoly F A B} (hp : InProductSpan a b p) (hq : InProductSpan a b q) :
    InProductSpan (Fin.cons (leftPart p) (Fin.cons (leftPart q) a))
      (Fin.cons (rightPart q) (Fin.cons (rightPart p) b)) (p * q) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨Fin.cons 1 (Fin.cons 1 (fun t => constantCoeff q * c t + constantCoeff p * d t)),
    fun x y => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_one, mixedPart_mul,
    hc, hd, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring_nf

private theorem registerProducts {r : ℕ} (p : Program F (A ⊕ B) r) :
    ∃ (a : Fin (2 * multiplicationCount p) → A → F) (b : Fin (2 * multiplicationCount p) → B → F),
      ∀ i, InProductSpan a b (registerPolynomial p i) := by
  induction p with
  | nil => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | step p g ih =>
    obtain ⟨a, b, hab⟩ := ih
    cases g with
    | constant z =>
      refine ⟨a, b, Fin.cases ?_ hab⟩
      refine ⟨0, fun x y => ?_⟩
      simp [gatePolynomial, mixedPart]
    | input s =>
      refine ⟨a, b, Fin.cases ?_ hab⟩
      refine ⟨0, fun x y => ?_⟩
      simp [gatePolynomial, mixedPart_X]
    | add i j => exact ⟨a, b, Fin.cases (inProductSpan_add (hab i) (hab j)) hab⟩
    | sub i j => exact ⟨a, b, Fin.cases (inProductSpan_sub (hab i) (hab j)) hab⟩
    | mul i j =>
      simp only [multiplicationCount]
      refine ⟨_, _, Fin.cases (inProductSpan_mul (hab i) (hab j)) (fun k => ?_)⟩
      exact inProductSpan_insert (inProductSpan_insert (hab k) _ _) _ _

private theorem matrixEntry_mixedPart {a b c : ℕ} (i : Fin a) (k : Fin c)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    mixedPart (∑ j : Fin b, X (Sum.inl (i,j)) * X (Sum.inr (j,k)) : InputPoly F _ _) x y =
      matrixTensor F b c a x y (k, i) := by
  classical
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  simp [mixedPart, map_sum, pderiv_X, Pi.single_apply, apply_ite,
    Tensor.matrixCoefficients, Prod.ext_iff, ite_and, eq_comm]
  split_ifs <;> simp_all

/-- A formal division-free rectangular matrix multiplication circuit with `s`
products gives an exact rank decomposition with at most `2s` simple tensors. -/
theorem matrixTensor_rank_le_twice_multiplicationCount {a b c : ℕ} {P : MatrixAlgorithm F a b c}
    (h : FormalCorrect P) : tensorRank (matrixTensor F b c a) ≤ 2 * multiplicationCount P.program := by
  classical
  obtain ⟨u, v, huv⟩ := registerProducts P.program
  choose w hw using huv
  apply tensorRank_le_of_rankAtMost
  refine ⟨u, v, fun t z => w (P.output z.2 z.1) t, ?_⟩
  funext x y z
  rw [← matrixEntry_mixedPart, ← h z.2 z.1]
  exact hw _ _ _

/-- The total number of operations also bounds the rank, with the same factor two. -/
theorem matrixTensor_rank_le_twice_cost {a b c : ℕ} {P : MatrixAlgorithm F a b c}
    (h : FormalCorrect P) : tensorRank (matrixTensor F b c a) ≤ 2 * P.cost :=
  (matrixTensor_rank_le_twice_multiplicationCount h).trans
    (Nat.mul_le_mul_left 2 (multiplicationCount_le_cost _))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ArithmeticExponent
section
/-! # Rectangular arithmetic exponents over a field

The wire order is (12,23,31), so the product has dimensions
`(n31 × n12) × (n12 × n23)`. Correctness means polynomial identity over
the ground field, including when that field is finite.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Arithmetic

noncomputable section

/-- Admissible exponents for the rounded rectangular formats, with positive slack. -/
def FormalAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : MatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      FormalCorrect P ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The arithmetic exponent in base size `N` at three prescribed wire weights. -/
def formalOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}

/-- The entrywise algorithm gives an admissible exponent in every weighted format. -/
theorem formalAdmissibleExponent_naive (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    FormalAdmissibleExponent F w12 w23 w31 (w12 + w23 + w31) := by
  intro ε hε
  refine ⟨16, by norm_num, ?_⟩
  intro N hN
  refine ⟨Arithmetic.naiveAlgorithm _ _ _, formalCorrect_naiveAlgorithm F _ _ _, ?_⟩
  rw [Arithmetic.naiveAlgorithm_cost]
  push_cast
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ 2 * (2 * (N : ℝ) ^ w31) * (2 * (N : ℝ) ^ w12) * (2 * (N : ℝ) ^ w23) := by
      gcongr <;> apply wireDimension_le hN <;> assumption
    _ = 16 * (N : ℝ) ^ (w12 + w23 + w31) := by
      rw [Real.rpow_add (zero_lt_one.trans_le h), Real.rpow_add (zero_lt_one.trans_le h)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h (le_add_of_nonneg_right hε.le)) (by norm_num)

/-- Positive slack allows the infimum itself as an admissible exponent. -/
theorem formalOmega_admissible (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    FormalAdmissibleExponent F w12 w23 w31 (formalOmega F w12 w23 w31) := by
  intro ε hε
  let S := {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}
  have hS : S.Nonempty := ⟨_, formalAdmissibleExponent_naive F h12 h23 h31⟩
  obtain ⟨τ, hτ, hclose⟩ := exists_lt_of_csInf_lt hS
    (lt_add_of_pos_right (sInf S) (half_pos hε))
  obtain ⟨C, hC, hbound⟩ := hτ (ε / 2) (half_pos hε)
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hbound N hN
  refine ⟨P, hP, hcost.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  change τ + ε / 2 ≤ sInf S + ε
  linarith

/-- A formal arithmetic cost bound also controls ordinary rank in each rounded format. -/
theorem FormalAdmissibleExponent.rank_growth {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  obtain ⟨C, hC, hc⟩ := hτ ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨P, hP, hcost⟩ := hc N hN
  calc
    _ ≤ (2 : ℝ) * P.cost := by exact_mod_cast matrixTensor_rank_le_twice_cost hP
    _ ≤ 2 * (C * (N : ℝ) ^ (τ + ε)) := by linarith only [hcost]
    _ = _ := by ring

theorem matrixTensor_rank_pos (F : Type*) [Field F] {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < tensorRank (matrixTensor F x y z) :=
  (Nat.mul_pos hz hx).trans_le ((le_max_left _ _).trans (matrix_flattening_le_tensorRank F hx hy hz))

/-- Each logarithmic site load is a lower bound on the ordinary log-rank. -/
theorem matrix_load_le_log_tensorRank (F : Type*) [Field F] {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (i : Fin 3) :
    loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z) i ≤
      Real.logb 2 (tensorRank (matrixTensor F x y z)) := by
  let r := tensorRank (matrixTensor F x y z)
  have hlog {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hprod : a * b ≤ r) :
      Real.logb 2 a + Real.logb 2 b ≤ Real.logb 2 r := by
    rw [← Real.logb_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hprod
  obtain ⟨h₁, h₂, h₃⟩ := (max_le_iff.mp (matrix_flattening_le_tensorRank F hx hy hz)).imp_right
    max_le_iff.mp
  fin_cases i
  · exact hlog hz hx h₁
  · exact hlog hx hy h₂
  · exact hlog hy hz h₃

/-- Every formal rectangular arithmetic exponent dominates each local dimension exponent. -/
theorem FormalAdmissibleExponent.load_le {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) (i : Fin 3) : loads w12 w23 w31 i ≤ τ := by
  apply le_of_dyadic_log_bound
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hτ.rank_growth ε hε
  refine ⟨C, hC, fun k => ?_⟩
  have hdim (w : ℝ) := wireDimension_pos (N := 2 ^ k) (by positivity) w
  apply (dyadic_load_le k _ _ _ i).trans
  apply (matrix_load_le_log_tensorRank F (hdim w12) (hdim w23) (hdim w31) i).trans
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast matrixTensor_rank_pos F (hdim w12) (hdim w23) (hdim w31))
    (hbound _ (Nat.one_le_pow _ _ (by decide)))

theorem load_le_formalOmega (F : Type*) [Field F] {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) (i : Fin 3) :
    loads w12 w23 w31 i ≤ formalOmega F w12 w23 w31 :=
  (formalOmega_admissible F h12 h23 h31).load_le i

@[simp] theorem unit_weight_loads : loads 1 1 1 = fun _ => 2 := by
  funext i
  fin_cases i <;> norm_num [loads]

private theorem loads_nonnegative {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∀ i, 0 ≤ loads u v w i := by
  intro i
  fin_cases i <;> dsimp [loads] <;> positivity

section RankBound

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (tensorRank (matrixTensor F x y z))))

include hfinite

private theorem heightTest_of_matrix_rank_growth {w12 w23 w31 τ : ℝ}
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)) :
    HeightTest (loads w12 w23 w31) τ := by
  apply heightTest_of_polynomial_bound
  intro ε hε
  obtain ⟨C, hC, hc⟩ := hgrowth ε hε
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hdim (w : ℝ) := wireDimension_pos (N := N) (by omega) w
  have hlog (w : ℝ) : 0 ≤ Real.logb 2 (wireDimension N w) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hdim w)
  have htest := (hfinite _ _ _ (hdim w12) (hdim w23) (hdim w31)).heightTest
    (loads_nonnegative (hlog _) (hlog _) (hlog _))
  apply htest.mono
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast matrixTensor_rank_pos F (hdim w12) (hdim w23) (hdim w31)) (hc N hN)

/-- Take the infimum over all polynomial growth bounds supplied by a circuit model.
The rank may be measured over a common extension of its field of constants. -/
theorem radicalTest_sInf_of_matrix_rank_growth {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) {S : Set ℝ} (hS : S.Nonempty)
    (hgrowth : ∀ τ ∈ S, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)) :
    RadicalTest (loads w12 w23 w31) (sInf S) :=
  (heightTest_sInf hS fun τ hτ => heightTest_of_matrix_rank_growth hfinite (hgrowth τ hτ)).radicalTest
    (loads_nonnegative h12 h23 h31)

/-- The finite ordinary-rank inequality gives the rectangular arithmetic exponent inequality. -/
theorem formalOmega_radicalTest_of_rank_bound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    RadicalTest (loads w12 w23 w31) (formalOmega F w12 w23 w31) := by
  apply radicalTest_sInf_of_matrix_rank_growth hfinite h12 h23 h31
    (S := {τ | FormalAdmissibleExponent F w12 w23 w31 τ}) ⟨_, formalAdmissibleExponent_naive F h12 h23 h31⟩
  exact fun _ hτ => hτ.rank_growth

/-- The square exponent consequence of the finite ordinary-rank inequality. -/
theorem formalOmega_square_lower_bound_of_rank_bound :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 := by
  apply square_lower_bound
  simpa only [unit_weight_loads] using formalOmega_radicalTest_of_rank_bound hfinite
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)

end RankBound
end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RationalDerivative
section
/-! # Formal partial derivatives at the generic input

The dual-number substitution sending a polynomial to its value and one formal
partial derivative extends to the rational function field. Every nonzero
polynomial has invertible constant component there. This lets us extract the two
cross products of a quotient gate simultaneously for all input coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MvPolynomial
open scoped nonZeroDivisors BigOperators

variable {F I A B : Type*} [Field F]

private abbrev K (F I : Type*) [Field F] := FractionRing (MvPolynomial I F)

private def polynomialPerturb (i : I) :
    MvPolynomial I F →+* TrivSqZeroExt (K F I) (K F I) where
  toFun p := (algebraMap _ _ p, algebraMap _ _ (pderiv i p))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' p q := by
    apply Prod.ext (map_add _ _ _)
    change algebraMap _ _ (pderiv i (p + q)) = algebraMap _ _ (pderiv i p) + algebraMap _ _ (pderiv i q)
    simp
  map_mul' p q := by
    apply Prod.ext (map_mul _ _ _)
    change algebraMap _ _ (pderiv i (p * q)) =
      algebraMap _ _ p * algebraMap _ _ (pderiv i q) +
        algebraMap _ _ (pderiv i p) * algebraMap _ _ q
    simp only [pderiv_mul, map_add, map_mul]
    ring

private theorem polynomialPerturb_isUnit (i : I) (p : (MvPolynomial I F)⁰) :
    IsUnit (polynomialPerturb i p : TrivSqZeroExt (K F I) (K F I)) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (algebraMap _ (K F I) (p : MvPolynomial I F))
  exact IsLocalization.map_units (K F I) p

private def rationalPerturb (i : I) : K F I →+* TrivSqZeroExt (K F I) (K F I) :=
  IsLocalization.lift (polynomialPerturb_isUnit i)

private theorem rationalPerturb_polynomial (i : I) (p : MvPolynomial I F) :
    rationalPerturb i (algebraMap _ _ p) = polynomialPerturb i p :=
  IsLocalization.lift_eq _ _

private theorem rationalPerturb_fst (i : I) (p : K F I) : (rationalPerturb i p).fst = p := by
  let proj := (TrivSqZeroExt.fstHom (K F I) (K F I) (K F I)).toRingHom
  have h : proj.comp (rationalPerturb i) = RingHom.id (K F I) := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial I F)
    intro q
    change (rationalPerturb i (algebraMap _ _ q)).fst = _
    rw [rationalPerturb_polynomial]
    rfl
  exact DFunLike.congr_fun h p

/-- Formal partial differentiation on the rational function field in the input entries. -/
def ratPartial (i : I) (p : FractionRing (MvPolynomial I F)) : FractionRing (MvPolynomial I F) :=
  (rationalPerturb i p).snd

@[simp] theorem ratPartial_polynomial (i : I) (p : MvPolynomial I F) :
    ratPartial i (algebraMap _ (K F I) p) = algebraMap _ _ (pderiv i p) := by
  rw [ratPartial, rationalPerturb_polynomial]
  rfl

@[simp] theorem ratPartial_zero (i : I) : ratPartial i (0 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_one (i : I) : ratPartial i (1 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_add (i : I) (p q : K F I) :
    ratPartial i (p + q) = ratPartial i p + ratPartial i q := by simp [ratPartial]

@[simp] theorem ratPartial_sub (i : I) (p q : K F I) :
    ratPartial i (p - q) = ratPartial i p - ratPartial i q := by simp [ratPartial]

@[simp] theorem ratPartial_mul (i : I) (p q : K F I) :
    ratPartial i (p * q) = ratPartial i p * q + p * ratPartial i q := by
  simp only [ratPartial, map_mul, TrivSqZeroExt.snd_mul, rationalPerturb_fst]
  change p * _ + _ * q = _
  exact add_comm _ _

/-- The formal mixed derivative with respect to one left and one right entry. -/
def ratMixed (p : FractionRing (MvPolynomial (A ⊕ B) F)) (x : A) (y : B) :=
  ratPartial (.inr y) (ratPartial (.inl x) p)

@[simp] theorem ratMixed_C (c : F) (x : A) (y : B) :
    ratMixed (algebraMap (MvPolynomial (A ⊕ B) F) (K F (A ⊕ B)) (C c)) x y = 0 := by
  simp [ratMixed]

@[simp] theorem ratMixed_X (s : A ⊕ B) (x : A) (y : B) :
    ratMixed (algebraMap _ (K F (A ⊕ B)) (X s : MvPolynomial (A ⊕ B) F)) x y = 0 := by
  by_cases h : s = Sum.inl x
  · subst s
    simp [ratMixed]
  · rw [ratMixed, ratPartial_polynomial, ratPartial_polynomial, pderiv_X_of_ne h]
    simp

@[simp] theorem ratMixed_add (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p + q) x y = ratMixed p x y + ratMixed q x y := by simp [ratMixed]

@[simp] theorem ratMixed_sub (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p - q) x y = ratMixed p x y - ratMixed q x y := by simp [ratMixed]

theorem ratMixed_mul (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p * q) x y = q * ratMixed p x y + p * ratMixed q x y +
      ratPartial (.inl x) p * ratPartial (.inr y) q +
      ratPartial (.inl x) q * ratPartial (.inr y) p := by
  simp only [ratMixed, ratPartial_mul, ratPartial_add]
  ring

theorem ratMixed_matrixEntry {a b c : ℕ} (i : Fin a) (k : Fin c)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    ratMixed (∑ j : Fin b, algebraMap _ _ (X (.inl (i,j)) : MvPolynomial (Arithmetic.MatrixInput a b c) F) *
      algebraMap _ _ (X (.inr (j,k)) : MvPolynomial (Arithmetic.MatrixInput a b c) F)) x y =
        matrixTensor (K F (Arithmetic.MatrixInput a b c)) b c a x y (k,i) := by
  classical
  simp_rw [← map_mul]
  rw [← map_sum, ratMixed, ratPartial_polynomial, ratPartial_polynomial]
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  simp [pderiv_X, Pi.single_apply, apply_ite, Foundation.Tensor.matrixCoefficients, Prod.ext_iff,
    ite_and, eq_comm]
  split_ifs <;> simp_all

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.QuotientCircuit
section
/-! # Tensor rank from straight-line circuits with division

Formal mixed partial derivatives of all registers lie in one shared span of products
of first derivatives. For a quotient register `h = p / q`, we differentiate `h * q = p`.
Since the divisor is nonzero as a rational function, we can solve for the mixed partial
of `h` over the fraction field, adding two products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {K A B : Type*} [Field K]

/-- All coefficients of a mixed derivative are obtained by recombining a common
family of products indexed by the nonlinear gates seen so far. -/
private def HasExpansion {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K)
    (H : A → B → K) : Prop :=
  ∃ c : Fin n → K, ∀ x y, H x y = ∑ t, u t x * v t y * c t

private theorem hasExpansion_zero {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K) :
    HasExpansion u v 0 :=
  ⟨0, by simp⟩

private theorem hasExpansion_add {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H + G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c + d, by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc, hd]⟩

private theorem hasExpansion_sub {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H - G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c - d, by simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hc, hd]⟩

private theorem hasExpansion_insert {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H : A → B → K} (hH : HasExpansion u v H) (a : A → K) (b : B → K) :
    HasExpansion (Fin.cons a u) (Fin.cons b v) H := by
  obtain ⟨c, hc⟩ := hH
  exact ⟨Fin.cons 0 c, by simp [Fin.sum_univ_succ, hc]⟩

private theorem hasExpansion_twoProducts {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G T : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G)
    (a a' : A → K) (b b' : B → K) (s t w : K)
    (h : ∀ x y, T x y = s * H x y + t * G x y + w * (a x * b y + a' x * b' y)) :
    HasExpansion (Fin.cons a (Fin.cons a' u)) (Fin.cons b (Fin.cons b' v)) T := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  refine ⟨Fin.cons w (Fin.cons w (fun j => s * c j + t * d j)), fun x y => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h, hc, hd, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

variable {F : Type*} [Field F]

private abbrev RatInputs (F A B : Type*) [Field F] := FractionRing (MvPolynomial (A ⊕ B) F)

private def leftDerivative (p : RatInputs F A B) (x : A) := ratPartial (.inl x) p

private def rightDerivative (p : RatInputs F A B) (y : B) := ratPartial (.inr y) p

private theorem expansion_mul {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) :
    HasExpansion (Fin.cons (leftDerivative p) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative p) v)) (ratMixed (p * q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q p 1
  intro x y
  rw [ratMixed_mul]
  simp only [leftDerivative, rightDerivative, one_mul]
  abel

private theorem expansion_quot {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) (hne : q ≠ 0) :
    HasExpansion (Fin.cons (leftDerivative (p / q)) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative (p / q)) v)) (ratMixed (p / q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q⁻¹ (-(q⁻¹ * (p / q))) (-q⁻¹)
  intro x y
  have h := ratMixed_mul (p / q) q x y
  rw [div_mul_cancel₀ _ hne] at h
  rw [h]
  simp only [leftDerivative, rightDerivative]
  field_simp
  ring

private theorem rationalRegisterProducts {r : ℕ} (p : RationalProgram F (A ⊕ B) r)
    (h : p.Valid) :
    ∃ (u : Fin (2 * p.productQuotientCount) → A → RatInputs F A B)
      (v : Fin (2 * p.productQuotientCount) → B → RatInputs F A B),
      ∀ i, HasExpansion u v (ratMixed (p.value i)) := by
  induction p with
  | nil => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | step p g ih =>
    obtain ⟨u, v, huv⟩ := ih h
    cases g with
    | constant z =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | input i =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | add i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_add (huv i) (huv j)
    | sub i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_sub (huv i) (huv j)
    | mul i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨_, _, Fin.cases (expansion_mul (huv i) (huv j)) (fun k => ?_)⟩
      exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _
  | quot p i j ih =>
    obtain ⟨u, v, huv⟩ := ih h.1
    simp only [RationalProgram.productQuotientCount]
    refine ⟨_, _, Fin.cases (expansion_quot (huv i) (huv j) h.2) (fun k => ?_)⟩
    exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _

/-- The generic-input rank is at most twice the total number of products and
quotients in a correct straight-line algorithm over any ground field. -/
theorem matrixTensor_rank_le_twice_productQuotientCount {a b c : ℕ}
    {P : RationalMatrixAlgorithm F a b c} (h : P.Correct) :
    tensorRank (matrixTensor (FractionRing (MvPolynomial (MatrixInput a b c) F)) b c a) ≤
      2 * P.program.productQuotientCount := by
  classical
  obtain ⟨u, v, huv⟩ := rationalRegisterProducts P.program h.1
  choose w hw using huv
  apply tensorRank_le_of_rankAtMost
  refine ⟨u, v, fun t z => w (P.output z.2 z.1) t, ?_⟩
  funext x y z
  have hout := hw (P.output z.2 z.1) x y
  rw [h.2, map_sum] at hout
  simp only [map_mul, ratMixed_matrixEntry] at hout
  exact hout

/-- A total arithmetic operation bound also controls the generic-input tensor rank. -/
theorem matrixTensor_rank_le_twice_rationalCost {a b c : ℕ} {P : RationalMatrixAlgorithm F a b c}
    (h : P.Correct) :
    tensorRank (matrixTensor (FractionRing (MvPolynomial (MatrixInput a b c) F)) b c a) ≤
      2 * P.cost :=
  (matrixTensor_rank_le_twice_productQuotientCount h).trans
    (Nat.mul_le_mul_left 2 (P.program.productQuotientCount_le_cost))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DualExponent
section
/-! # The dual exponent of formal arithmetic matrix multiplication -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- The supremum of `t ∈ [0, 1]` such that the formal arithmetic exponent of
the rectangular weights `(1,1,t)` is two. -/
noncomputable def formalAlpha (F : Type*) [Field F] : ℝ := dualExponent (formalOmega F 1 1)

theorem formalOmega_one_one_zero (F : Type*) [Field F] : formalOmega F 1 1 0 = 2 := by
  let S := {τ : ℝ | FormalAdmissibleExponent F 1 1 0 τ}
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hmem := formalAdmissibleExponent_naive F h1 h1 h0
  norm_num at hmem
  have hbound : ∀ τ ∈ S, (2 : ℝ) ≤ τ := by
    intro τ hτ
    have h := FormalAdmissibleExponent.load_le (F := F) (w12 := 1) (w23 := 1) (w31 := 0) hτ 1
    norm_num [loads] at h
    exact h
  exact le_antisymm (csInf_le (s := S) ⟨2, hbound⟩ hmem) (le_csInf ⟨2, hmem⟩ hbound)

/-- The exponent-two rectangular weights contain zero. An upper bound for
each admissible weight therefore bounds their supremum. -/
theorem formalAlpha_le {F : Type*} [Field F] {b : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, formalOmega F 1 1 t = 2 → t ≤ b) :
    formalAlpha F ≤ b := by
  apply csSup_le (s := {t : ℝ | t ∈ Set.Icc 0 1 ∧ formalOmega F 1 1 t = 2})
    ⟨0, ⟨le_rfl, zero_le_one⟩, formalOmega_one_one_zero F⟩
  rintro t ⟨ht, hω⟩
  exact h t ht hω

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianExponent
section
/-! # The Gaussian rectangular bound on arithmetic exponents -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter
open scoped Topology

section

/-- Pass the finite Gaussian tests to a polynomial exponent by applying them
at powers of two. The log of the multiplicative constant vanishes after
division by the dyadic scale. -/
theorem gaussianBound_of_polynomial_bound {w12 w23 w31 τ : ℝ}
    (hτ : ∀ i, loads w12 w23 w31 i ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      GaussianBound (scaledLoads N w12 w23 w31) (Real.logb 2 (C * (N : ℝ) ^ (τ + ε)))) :
    GaussianBound (loads w12 w23 w31) τ := by
  by_cases hpos : ∃ i, 0 < loads w12 w23 w31 i
  swap
  · push Not at hpos
    simp [GaussianBound, hpos, not_lt.mpr]
  obtain ⟨i, hi⟩ := hpos
  have hτpos := hi.trans_le (hτ i)
  apply gaussianBound_of_tendsto hτpos.ne' (f := 𝓝[>] (0 : ℝ))
    (v := fun ε => τ + ε) (by simpa using (continuousWithinAt_id (s := Set.Ioi 0)
      (x := (0 : ℝ))).tendsto.const_add τ)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  obtain ⟨C, hC, hN⟩ := h ε hε'
  have hCpos := zero_lt_one.trans_le hC
  have hlog : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have hu : 0 < τ + ε := add_pos hτpos hε'
  let p (k : ℕ) := Real.logb 2 C / k + (τ + ε)
  have hp : Tendsto p atTop (𝓝 (τ + ε)) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 C)).add_const (τ + ε)
    simpa [p] using h0
  apply gaussianBound_of_tendsto hu.ne' hp
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht := hN (2 ^ k) (Nat.one_le_pow _ _ (by decide))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul hCpos.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at ht
  have hp' : (k : ℝ) * p k = Real.logb 2 C + (τ + ε) * k := by dsimp [p]; field
  apply (gaussianBound_smul_iff (c := (k : ℝ)) hk').mp
  rw [hp']
  exact ht.lowerLoads (by positivity) (dyadic_load_le k w12 w23 w31)

section

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  GaussianBound (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (asymptoticRank (matrixTensor F x y z))))

include hfinite

/-- The Gaussian finite-format test implies the same test for the formal
arithmetic exponent at every triple of nonnegative real wire weights. -/
theorem formalOmega_gaussianBound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    GaussianBound (loads w12 w23 w31) (formalOmega F w12 w23 w31) := by
  apply gaussianBound_of_polynomial_bound (load_le_formalOmega F h12 h23 h31)
  intro ε hε
  obtain ⟨C, _, hC⟩ := (formalOmega_admissible F h12 h23 h31).rank_growth ε hε
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro N hN
  have hw (w : ℝ) := wireDimension_pos (N := N) (by omega) w
  let x := wireDimension N w12
  let y := wireDimension N w23
  let z := wireDimension N w31
  have hrank : 1 ≤ asymptoticRank (matrixTensor F x y z) := by
    refine le_trans ?_ (matrix_flattening_le_asymptoticRank F (hw w12) (hw w23) (hw w31))
    exact_mod_cast (Nat.succ_le_iff.mpr
      ((Nat.mul_pos (hw w31) (hw w12)).trans_le (le_max_left _ _)))
  apply (hfinite x y z (hw w12) (hw w23) (hw w31)).mono (Real.logb_nonneg (by norm_num) hrank)
  apply Real.logb_le_logb_of_le (by norm_num) (zero_lt_one.trans_le hrank)
  apply (asymptoticRank_le_tensorRank _).trans
  apply (hC N hN).trans
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- In particular the actual square multiplication exponent obeys the normal
quantile lower bound when the finite Gaussian branch holds. -/
theorem formalOmega_gaussian_square_lower_bound :
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ formalOmega F 1 1 1 := by
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  apply gaussian_square_lower_bound
  · have he := load_le_formalOmega F h1 h1 h1 0
    norm_num [loads] at he
    exact he
  · have hs : loads 1 1 1 = fun _ : Fin 3 => (2 : ℝ) := by
      ext i
      fin_cases i <;> norm_num [loads]
    simpa only [hs] using formalOmega_gaussianBound hfinite h1 h1 h1

/-- Every admissible dual shape satisfies the smaller quantile upper bound. -/
theorem formalOmega_gaussian_dual_weight_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (htwo : formalOmega F 1 1 t = 2) :
    t ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 := by
  apply gaussian_dual_weight_bound ht ht'
  have hs : loads 1 1 t = ![1 + t, 2, 1 + t] := by
    ext i
    fin_cases i <;> norm_num [loads, add_comm]
  simpa only [hs, htwo] using formalOmega_gaussianBound hfinite zero_le_one zero_le_one ht

/-- The full dual-exponent consequence in the Gaussian corollary. -/
theorem formalAlpha_gaussian_upper_bound :
    formalAlpha F ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 :=
  formalAlpha_le fun _ ht => formalOmega_gaussian_dual_weight_bound hfinite ht.1 ht.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalBlockStep
section
/-! # Formal correctness of one rank-based block recursion -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

private theorem polynomial_block_identity {I : Type*}
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (A : Matrix (Fin (n₁ * m₁)) (Fin (n₂ * m₂)) (MvPolynomial I F))
    (B : Matrix (Fin (n₂ * m₂)) (Fin (n₃ * m₃)) (MvPolynomial I F))
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    (∑ q, C (c q (k,i)) * ∑ t : Fin m₂,
      (∑ x, C (a q x) * A (join x.1 s) (join x.2 t)) *
      (∑ y, C (b q y) * B (join y.1 t) (join y.2 u))) =
      ∑ j, A (join i s) j * B j (join k u) := by
  let K := FractionRing (MvPolynomial I F)
  let ι := algebraMap (MvPolynomial I F) K
  let φ : F →+* K := ι.comp C
  have hK : Tensor.matrixCoefficients (K := K) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (φ ∘ a q) (φ ∘ b q) (φ ∘ c q) x y z := by
    funext x y z
    have he := congrArg φ (congrFun (congrFun (congrFun h x) y) z)
    simpa [Tensor.matrixCoefficients, Tensor.rankOne, apply_ite] using he
  apply IsFractionRing.injective (MvPolynomial I F) K
  simp only [map_sum, map_mul]
  exact block_identity (fun q => φ ∘ a q) (fun q => φ ∘ b q) (fun q => φ ∘ c q) hK
    (fun x y => ι (A x y)) (fun x y => ι (B x y)) i k s u

/-- Composing the three block linear maps with a correct smaller multiplication
algorithm preserves correctness as a polynomial identity over the ground field. -/
theorem formalCorrect_blockAlgorithm (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P) :
    FormalCorrect (algorithm a b c P) := by
  intro i k
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k,u⟩,rfl⟩ := finProdFinEquiv.surjective k
  change familyPolynomial ((recursiveProducts a b P).compose (outputFamily c)) (join i s, join k u) = _
  rw [familyPolynomial_compose, bind₁_outputFamily]
  simp_rw [familyPolynomial_recursiveProducts a b P hP]
  exact polynomial_block_identity (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    (I := MatrixInput (n₁*m₁) (n₂*m₂) (n₃*m₃)) a b c h
    (fun x y => X (.inl (x,y))) (fun x y => X (.inr (x,y))) i k s u

/-- A square rank formula produces a formally correct recursion step with linear
combination overhead proportional to the smaller matrices' area. -/
theorem square_formal_block_step {n m r : ℕ}
    (hr : Tensor.RankAtMost (matrixTensor F n n n) r) (P : MatrixAlgorithm F m m m)
    (hP : FormalCorrect P) : ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m),
    FormalCorrect Q ∧ Q.cost ≤ r * P.cost + 6 * r * n ^ 2 * m ^ 2 := by
  obtain ⟨a,b,c,h⟩ := hr
  refine ⟨algorithm a b c P, formalCorrect_blockAlgorithm a b c h P hP, ?_⟩
  rw [algorithm_cost]
  exact le_of_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalRecursion
section
/-! # Formal circuit cost of powering a square rank decomposition -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation
noncomputable section

variable {F : Type*} [Field F]

private theorem formalCorrect_scalar : FormalCorrect (scalarAlgorithm F) := by
  intro i k
  fin_cases i
  fin_cases k
  change MvPolynomial.X (Sum.inl (0,0)) * MvPolynomial.X (Sum.inr (0,0)) = _
  simp

/-- Pad a program at each power to cover every positive size, retaining formal correctness. -/
private theorem squareAdmissible_of_power_costs {a : ℕ} (ha : 2 ≤ a) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      ∃ P : MatrixAlgorithm F (a ^ t) (a ^ t) (a ^ t),
        FormalCorrect P ∧ (P.cost : ℝ) ≤ C * ((a : ℝ) ^ (τ + ε)) ^ t) :
    FormalAdmissibleExponent F 1 1 1 τ := by
  intro ε hε
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C * (a : ℝ) ^ (τ + ε), by positivity, ?_⟩
  intro N hN
  have hd : wireDimension N 1 = N := by simp [wireDimension]
  rw [hd]
  obtain ⟨t, hlow, hhigh⟩ := Foundation.Arithmetic.exists_power_cover ha hN
  obtain ⟨P, hP, hcost⟩ := hbound t
  refine ⟨P.pad hlow hlow hlow, hP.pad hlow hlow hlow, ?_⟩
  rw [MatrixAlgorithm.pad_cost_eq]
  apply hcost.trans
  calc
    _ = C * ((a ^ t : ℕ) : ℝ) ^ (τ + ε) := by rw [Nat.cast_pow, Real.rpow_pow_comm ha'.le]
    _ ≤ C * ((a : ℝ) * N) ^ (τ + ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhigh) (by linarith)) hC.le
    _ = _ := by rw [Real.mul_rpow ha'.le (Nat.cast_nonneg _)]; ring

private theorem rpow_formalOmega_le_of_block_step {n R : ℕ} (hn : 2 ≤ n)
    (hR : n * n ≤ R)
    (hstep : ∀ (m : ℕ) (P : MatrixAlgorithm F m m m), FormalCorrect P →
      ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m), FormalCorrect Q ∧
        Q.cost ≤ R * P.cost + 6 * R * n ^ 2 * m ^ 2) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ R := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hR' : (0 : ℝ) < R := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n)).trans_le hR
  let τ := Real.logb (n : ℝ) R
  have hrate : (n : ℝ) ^ τ = R := Real.rpow_logb (by linarith) hn'.ne' hR'
  have hτ : 0 ≤ τ := Real.logb_nonneg hn' (by exact_mod_cast (show 1 ≤ R by nlinarith))
  let K := 6 * R * n ^ 2
  have powers (t : ℕ) :
      ∃ P : MatrixAlgorithm F (n ^ t) (n ^ t) (n ^ t),
        FormalCorrect P ∧ P.cost ≤ rectangularBlockCost n n R K t := by
    induction t with
    | zero =>
      simpa using (show ∃ P : MatrixAlgorithm F 1 1 1, FormalCorrect P ∧ P.cost ≤ 1 from
        ⟨scalarAlgorithm F, formalCorrect_scalar, (scalarAlgorithm_cost F).le⟩)
    | succ t ih =>
      obtain ⟨P, hP, hcost⟩ := ih
      obtain ⟨Q, hQ, hrec⟩ := hstep (n^t) P hP
      rw [pow_succ']
      refine ⟨Q, hQ, hrec.trans ?_⟩
      apply Nat.add_le_add (Nat.mul_le_mul_left R hcost)
      change K * (n ^ t) ^ 2 ≤ K * ((n*n)^t + (n^2)^t)
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hadm : FormalAdmissibleExponent F 1 1 1 τ := by
    apply squareAdmissible_of_power_costs hn hτ
    intro ε hε
    have hsize : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ τ := by rw [hrate]; exact_mod_cast hR
    obtain ⟨C, hC, hCbound⟩ := rectangularBlockCost_bound (b := n) (R := R) (K := K) hn hε
      hrate.ge hsize (by simpa [pow_two] using hsize)
    refine ⟨C, hC, fun t => ?_⟩
    obtain ⟨P, hP, hc⟩ := powers t
    exact ⟨P, hP, (Nat.cast_le.mpr hc).trans (hCbound t)⟩
  rw [← hrate]
  apply Real.rpow_le_rpow_of_exponent_le hn'.le
  exact csInf_le (s := {σ : ℝ | FormalAdmissibleExponent F 1 1 1 σ})
    ⟨loads 1 1 1 0, fun _ h => h.load_le 0⟩ hadm

/-- A fixed square rank decomposition bounds the formal arithmetic exponent
over an arbitrary field, including finite fields. -/
theorem rpow_formalOmega_le_tensorRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ tensorRank (matrixTensor F n n n) := by
  apply rpow_formalOmega_le_of_block_step hn
  · exact (le_max_left _ _).trans (matrix_flattening_le_tensorRank F (by omega) (by omega) (by omega))
  · exact fun _ P hP => square_formal_block_step (rankAtMost_tensorRank _) P hP

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.HomogeneousCircuit
section
/-! # Extracting homogeneous components with shared registers

At every gate the circuit retains one register per degree through `D`.
The Cauchy product at a multiplication gate costs at most `2*(D+1)^2`
operations for all its components together.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial

noncomputable section

variable {F σ : Type*} [Field F]

private abbrev ComponentState (σ : Type*) (r D : ℕ) := σ ⊕ Fin r × Fin (D + 1)

private def componentGate {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    Expression F (ComponentState σ r D) :=
  match g with
  | .constant c => .constant (if k.val = 0 then c else 0)
  | .input i => if k.val = 1 then .input (.inl i) else .constant 0
  | .add i j => .add (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .sub i j => .sub (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .mul i j => LinearExpression.sumFin (k.val+1) fun t =>
      .mul (.input (.inr (i, ⟨t.val, by omega⟩)))
        (.input (.inr (j, ⟨k.val-t.val, by omega⟩)))

private def componentStep {r D : ℕ} (g : Gate F σ (Fin r)) :
    ComponentState σ (r+1) D → Expression F (ComponentState σ r D)
  | .inl i => .input (.inl i)
  | .inr (i,k) => Fin.cases (componentGate g k) (fun j => .input (.inr (j,k))) i

private def statePolynomial {r D : ℕ} (p : Program F σ r) :
    ComponentState σ r D → MvPolynomial σ F
  | .inl i => X i
  | .inr (i,k) => homogeneousComponent k.val (registerPolynomial p i)

private theorem poly_sumFin {I : Type*} (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ t, expressionPolynomial (f t) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp only [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

private theorem componentGate_correct {r D : ℕ} (p : Program F σ r)
    (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    bind₁ (statePolynomial p) (expressionPolynomial (componentGate g k)) =
      homogeneousComponent k.val (gatePolynomial g (registerPolynomial p)) := by
  cases g with
  | constant c =>
    by_cases hk : k.val = 0 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_C σ c), hk]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_X F i), hk, statePolynomial]
  | add i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | sub i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | mul i j =>
    simp only [componentGate, poly_sumFin, map_sum, expressionPolynomial, map_mul, bind₁_X_right,
      statePolynomial, gatePolynomial, homogeneousComponent_product]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]

private theorem componentGate_cost {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    (componentGate g k).cost ≤ 2*(D+1)*g.cost := by
  cases g with
  | constant c => simp [componentGate, Expression.cost, Gate.cost]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, Expression.cost, Gate.cost, hk]
  | add i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | sub i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | mul i j =>
    simp [componentGate, LinearExpression.cost_sumFin, Expression.cost, Gate.cost]
    omega

private theorem componentStep_cost [Fintype σ] {r D : ℕ} (g : Gate F σ (Fin r)) :
    (Family.expressions (@componentStep F σ _ r D g)).cost ≤ 2*(D+1)^2*g.cost := by
  classical
  rw [Family.cost_expressions, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [componentStep, Expression.cost, Finset.sum_const_zero, zero_add, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, add_zero]
  rw [← Fin.sum_univ_succ (fun k : Fin (D+1) => (componentGate g k).cost)]
  calc
    _ ≤ ∑ _k : Fin (D+1), 2*(D+1)*g.cost := Finset.sum_le_sum fun k _ => componentGate_cost g k
    _ = 2*(D+1)^2*g.cost := by simp; ring

/-- One division-free program computes all homogeneous components through the
cutoff at all registers of the original program, charging the old gates once. -/
theorem exists_homogeneousComponent_program [Fintype σ] (D : ℕ) {r : ℕ}
    (p : Program F σ r) :
    ∃ (s : ℕ) (q : Program F σ s) (out : Fin r → Fin (D+1) → Fin s),
      (∀ i k, registerPolynomial q (out i k) =
        homogeneousComponent k.val (registerPolynomial p i)) ∧
      q.cost ≤ 2*(D+1)^2*p.cost := by
  classical
  suffices ∃ q : Family F σ (ComponentState σ r D),
      (∀ i, familyPolynomial q i = statePolynomial p i) ∧ q.cost ≤ 2*(D+1)^2*p.cost by
    obtain ⟨q, hq, hc⟩ := this
    exact ⟨q.registers, q.program, fun i k => q.output (.inr (i,k)),
      fun i k => hq (.inr (i,k)), hc⟩
  induction p with
  | nil =>
    let e : ComponentState σ 0 D → Expression F σ := Sum.elim Expression.input (fun j => j.1.elim0)
    refine ⟨Family.expressions e, ?_, ?_⟩
    · rintro (i|⟨i,k⟩)
      · exact familyPolynomial_expressions e (.inl i)
      · exact i.elim0
    · simp [Family.cost_expressions, e, Fintype.sum_sum_type, Expression.cost, Program.cost]
  | @step r p g ih =>
    obtain ⟨q, hq, hc⟩ := ih
    refine ⟨q.compose (Family.expressions (componentStep g)), ?_, ?_⟩
    · intro i
      rw [familyPolynomial_compose, familyPolynomial_expressions, funext hq]
      rcases i with i | ⟨i,k⟩
      · simp [componentStep, expressionPolynomial, statePolynomial]
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact componentGate_correct p g k
        · simp [componentStep, expressionPolynomial, statePolynomial]
    · rw [Family.cost_compose, Program.cost_step, Nat.mul_add]
      exact Nat.add_le_add hc (componentStep_cost g)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuitProjection
section
/-! # Polynomial projections in the degree-component border model

Taking a degree component before substituting variables and constants induces
a linear map on coefficient vectors. Homogenizing each exact circuit first
makes this map compatible with the quadratic gate bound, which then passes to
the Zariski closure over the algebraic closure of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F σ τ : Type*} [Field F]

private theorem homogeneousComponent_expand (D : ℕ) [Fintype (DegreeMonomial σ D)]
    (f : MvPolynomial σ F) :
    homogeneousComponent D f = ∑ m : DegreeMonomial σ D, C (f.coeff m.val) * monomial m.val 1 := by
  classical
  ext1 v
  simp only [coeff_homogeneousComponent, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  by_cases hv : v.degree = D
  · let m : DegreeMonomial σ D := ⟨v, hv⟩
    rw [ite_eq_left_iff.mpr (by simp [hv]), Finset.sum_eq_single m]
    · simp [m]
    · intro j _ hj
      simp [show j.val ≠ v from fun he => hj (Subtype.ext he)]
    · simp
  · simp only [hv, reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro m _
    simp [show m.val ≠ v from fun he => hv (he ▸ m.property)]

private def projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (t : DegreeMonomial τ d) : MvPolynomial (DegreeMonomial σ D) F :=
  ∑ m : DegreeMonomial σ D, X m * C ((aeval z (monomial m.val (1 : F))).coeff t.val)

private theorem eval_projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (f : MvPolynomial σ F) (t : DegreeMonomial τ d) :
    aeval (degreeCoefficientVector D f) (projectionCoordinates D d z t) =
      degreeCoefficientVector d (aeval z (homogeneousComponent D f)) t := by
  rw [homogeneousComponent_expand]
  simp [projectionCoordinates, degreeCoefficientVector, coeff_C_mul, aeval_eq_bind₁]

private theorem closure_projection [Fintype σ] (D d s : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F)
    (hf : degreeCoefficientVector D f ∈ zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F σ D s))) :
    degreeCoefficientVector d (aeval (fun i => Sum.elim X C (p i)) (homogeneousComponent D f)) ∈
      zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F τ d (2*(D+1)^2*s))) := by
  classical
  let : Fintype (DegreeMonomial σ D) := (Finsupp.finite_of_degree_eq (σ := σ) D).fintype
  let z (i : σ) : MvPolynomial τ F := Sum.elim X C (p i)
  let a := projectionCoordinates D d z
  have ha (g : MvPolynomial σ F) :
      (fun t => aeval (degreeCoefficientVector D g) (a t)) =
        degreeCoefficientVector d (aeval z (homogeneousComponent D g)) :=
    funext (eval_projectionCoordinates D d z g)
  intro b hb
  change aeval (degreeCoefficientVector d (aeval z (homogeneousComponent D f))) b = 0
  rw [← ha, ← aeval_bind₁]
  apply hf
  rintro _ ⟨r, q, o, hcost, rfl⟩
  change aeval _ (bind₁ a b) = 0
  rw [aeval_bind₁, ha]
  apply hb
  obtain ⟨r', q', out, hout, hbound⟩ := exists_homogeneousComponent_program D q
  let k : Fin (D+1) := ⟨D, by omega⟩
  refine ⟨r', q'.mapSource p, out o k, ?_, ?_⟩
  · simpa only [Program.cost_mapSource] using hbound.trans (Nat.mul_le_mul_left _ hcost)
  · rw [registerPolynomial_mapSource, hout]

/-- A projection of a degree-`D` homogeneous polynomial, with arbitrary
variables and field constants, costs at most `2*(D+1)^2` times its
degree-`D` border size. The projected degree `d` can be chosen arbitrarily. -/
theorem degreeBorderSize_projection_le [Fintype σ] (D d : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F) (hf : f.IsHomogeneous D) :
    degreeBorderSize d (aeval (fun i => Sum.elim X C (p i)) f) ≤
      2*(D+1)^2*degreeBorderSize D f := by
  let K := AlgebraicClosure F
  let h : F →+* K := algebraMap F K
  let q (i : σ) : τ ⊕ K := (p i).map id h
  have hq (i : σ) :
      map h (Sum.elim X C (p i) : MvPolynomial τ F) = Sum.elim X C (q i) := by
    cases e : p i <;> simp [q, e]
  have hmap : homogeneousComponent D (map h f) = map h f := by
    ext1 m
    have hcoeff := congrArg (fun g : MvPolynomial σ F => h (g.coeff m)) (homogeneousComponent_eq_self hf)
    simpa only [coeff_homogeneousComponent, coeff_map, apply_ite h, map_zero] using hcoeff
  apply (degreeBorderSize_le_iff ..).mpr
  change degreeCoefficientVector d (map h (aeval _ f)) ∈ _
  rw [aeval_eq_bind₁, map_bind₁, funext hq, ← aeval_eq_bind₁, ← hmap]
  exact closure_projection D d _ q (map h f) ((degreeBorderSize_le_iff D _ f).mp le_rfl)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchRootCost
section
/-! # Arithmetic input cost and height of a rooted triangulation

A boundary side multiplies one scalar edge check by one corner entry. A triangle
uses that scalar check whenever its three endpoint pairs agree, and zero otherwise.
The number of polygon sides bounds the height after adding the closing root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

variable {F I V : Type*} [Field F] {d : V → ℕ}

namespace CornerTable

/-- Each corner entry is given by an arithmetic formula of weight at most `C`. -/
def FormulaBound {A : Type*} (C : ℕ) : CornerTable (MvPolynomial I F) d A → Prop
  | .scalar f => ∀ a, HasFormula C (f a)
  | .stub _ f => ∀ a c, HasFormula C (f a c)

theorem sideTree_formulaBound {A B : Type*} [Fintype A] [Fintype B] {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (E : A → B → MvPolynomial I F)
    (hU : U.FormulaBound C) (hE : ∀ a b, HasFormula 1 (E a b)) :
    (U.sideTree E).FormulaBound (C+1) := by
  cases U with
  | scalar f =>
    intro k
    exact ((hE _ _).mul (hU _)).mono (by omega)
  | stub v f =>
    intro k c
    exact ((hE _ _).mul (hU _ c)).mono (by omega)

end CornerTable

namespace Triangulation

variable {lo hi q C : ℕ} (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]

theorem orderedTree_height_lt {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) : (T.orderedTree S U E).height < hi-lo := by
  induction T with
  | side i =>
    cases h : U i <;> simp [orderedTree, h, CornerTable.sideTree, OrderedTensorTree.height]
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.height]
    omega

theorem rootedTree_height_le {K : Type*} [CommSemiring K] (U : ∀ i, CornerTable K d (S i))
    (E : ∀ i j, S i → S j → K) (A : Fin q → S hi → K) :
    (T.rootedTree S U E A).height ≤ hi-lo :=
  T.orderedTree_height_lt S U E

variable (U : ∀ i, CornerTable (MvPolynomial I F) d (S i))
    (E : ∀ i j, S i → S j → MvPolynomial I F)

theorem orderedTree_formulaBound
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b)) :
    (T.orderedTree S U E).FormulaBound (C+1) := by
  induction T with
  | side i =>
    exact (U i).sideTree_formulaBound _ (hU i le_rfl (by omega)) (hE i (i+1) (root_mem _))
  | @split i m j hl hr L R il ir =>
    refine ⟨?_, il (fun a ha hb ↦ hU a ha (hb.trans hr)) ?_,
      ir (fun a ha hb ↦ hU a (hl.le.trans ha) hb) ?_⟩
    · intro a b c
      unfold pairingTable triangleTable
      split
      · exact (hE i j (root_mem _) _ _).mono (by omega)
      · simpa using (HasFormula.const (I := I) (0 : F)).mono (Nat.succ_le_succ (Nat.zero_le C))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun a b he ↦ hE a b (split_hasEdge.mpr (Or.inr (Or.inr he)))

theorem rootedTree_formulaBound (A : Fin q → S hi → MvPolynomial I F)
    (hU : ∀ i, lo ≤ i → i < hi → (U i).FormulaBound C)
    (hE : ∀ i j, (i,j) ∈ T.edges → ∀ a b, HasFormula 1 (E i j a b))
    (hA : ∀ o a, HasFormula C (A o a)) : (T.rootedTree S U E A).FormulaBound (C+1) :=
  ⟨fun o k ↦ (hA o (statePair (S lo) (S hi) k).2).mono (Nat.le_succ _), T.orderedTree_formulaBound S U E hU hE⟩

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlaneGridContradiction
section
/-!
# The circuit contradiction on independent-set grids

The Tree lower bound is on degree-component border circuit size. The network
upper bound is on exact circuits for the same grid polynomial. We use the
actual straight-line program and Zariski-closure definitions to pass between
them, and iterate a single-step table compression to obtain the upper bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Filter MvPolynomial

noncomputable section

/-- An exact program bounds the degree-component border size over an infinite
field, in particular over the algebraic closure of its prime field. -/
theorem degreeBorderSize_le_program {F σ : Type*} [Field F] [Infinite F]
    (d : ℕ) {r : ℕ} (p : Program F σ r) (o : Fin r) :
    degreeBorderSize d (registerPolynomial p o) ≤ p.cost := by
  apply (degreeBorderSize_le_iff ..).mpr
  apply (circuitClosure_map_iff (K := F) (L := AlgebraicClosure F) d p.cost _).mpr
  exact zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, rfl⟩

/-- The remaining local input to the planar upper bound. The cost function
bounds the scalar network contraction after pinning local entries. A step
computes the next collection of tables, whose entries can be reused. -/
structure GridTableCompression (a : ℕ) where
  cost : ℕ → ℕ → ℝ
  pinConstant : ℝ
  gateConstant : ℝ
  widthConstant : ℝ
  pin_nonneg : 0 ≤ pinConstant
  gate_nonneg : 0 ≤ gateConstant
  width_nonneg : 0 ≤ widthConstant
  finalCost : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(gateConstant * (w + Real.log 2))
  step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
    (w':ℝ) ≤ 10*w + widthConstant * Real.log (2*n) ∧
    cost n w ≤ (2:ℝ)^(gateConstant * (w + Real.log (2*n))) + cost (max 1 (n/a)) w'

/-- In the Tree phase, compression of the pinned grids and the stretched
exponential border lower bound on their graph polynomials are incompatible.
The two external inputs are the local table compression with circuits on the
grids, and the border lower bound from the circuit dichotomy. -/
theorem independentSetGrid_contradiction {F : Type*} [Field F] [Infinite F]
    (m k : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n)
    (compress : ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (IndependentSetGrid.polynomial (R := F) (E n))) : False := by
  let N (n : ℕ) := m n * k n + 2*n
  let size (n : ℕ) := degreeBorderSize n (IndependentSetGrid.polynomial (R := F) (E n))
  apply grid_circuit_size_bounds_incompatible N size size _ (Eventually.of_forall fun _ => le_rfl) _ hδ lower
  · filter_upwards [order, eventually_ge_atTop 1] with n h hn
    exact ⟨by dsimp [N]; positivity, bipartite_grid_size_le h⟩
  · intro a ha
    obtain ⟨b, hgrid⟩ := compress a ha
    let C := 10 / Real.log 2 + b.gateConstant * (20*b.widthConstant + 1)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC : 0 < C := add_pos_of_pos_of_nonneg (div_pos (by norm_num) hlog)
      (mul_nonneg b.gate_nonneg (by linarith [b.width_nonneg]))
    refine ⟨C + b.pinConstant + (Real.log 2)⁻¹,
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hC b.pin_nonneg) (inv_nonneg.mpr hlog.le), ?_⟩
    filter_upwards [hgrid, eventually_ge_atTop 1] with n hg hn
    obtain ⟨W, hWpos, hW, r, p, o, hp, hc⟩ := hg
    rw [IndependentSetGrid.contraction_eq_polynomial] at hp
    have hz : (size n:ℝ) ≤ p.cost := by
      change (degreeBorderSize n _ : ℝ) ≤ p.cost
      rw [← hp]
      exact_mod_cast degreeBorderSize_le_program n p o
    have hN : 1 ≤ N n := by dsimp [N]; omega
    let ℓ := Real.log (2 * N n)
    let P := ((N n : ℝ)^Real.logb a 10) * ℓ
    have hℓ : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by
      have : (1:ℝ) ≤ N n := by exact_mod_cast hN
      linarith)
    have hP : ℓ ≤ P := le_mul_of_one_le_left (hlog.le.trans hℓ)
      (Real.one_le_rpow (by exact_mod_cast hN) (Real.logb_nonneg (by exact_mod_cast (show 1 < a from ha)) (by norm_num)))
    have ne : 0 ≤ P := (hlog.le.trans hℓ).trans hP
    have hbnd : b.cost (N n) W ≤ (2:ℝ)^(C*P) :=
      planar_size_of_compression_step ha hN hWpos b.gate_nonneg b.width_nonneg b.cost hW b.finalCost b.step
    have hpin : b.pinConstant * ℓ ≤ (C + b.pinConstant)*P := by
      linarith only [mul_le_mul_of_nonneg_left hP b.pin_nonneg, mul_nonneg hC.le ne]
    have htab : C*P ≤ (C+b.pinConstant)*P := by linarith only [mul_nonneg b.pin_nonneg ne]
    have h1 : 1 ≤ (Real.log 2)⁻¹ * P := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog, one_mul]
      exact hℓ.trans hP
    calc
      (size n : ℝ) ≤ (2:ℝ)^(b.pinConstant*ℓ) + b.cost (N n) W := hz.trans hc
      _ ≤ 2 ^ ((C + b.pinConstant)*P) + 2 ^ ((C + b.pinConstant)*P) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpin)
        (hbnd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) htab))
      _ = 2 ^ ((C + b.pinConstant)*P + 1) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [mul_assoc]
        change _ ≤ (C + b.pinConstant + (Real.log 2)⁻¹)*P
        linarith only [h1]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridRecurrence
section
/-! # Composing planar map table circuits

The cost at `(N,w)` is the minimum size of a straight-line program for the
universal map polynomial in independent width-`w` table entries. Substitution
places a previously computed table entry in one register, shared by every
subsequent occurrence. This gives addition of costs when the map identity is
iterated.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

variable {F I J : Type*} [Field F]

/-- The actual least (division-free) straight-line program cost of a polynomial. -/
def polynomialProgramCost (f : MvPolynomial I F) : ℕ :=
  Nat.find (show ∃ s, ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = s from by
    obtain ⟨r,p,o,h⟩ := exists_registerPolynomial f
    exact ⟨p.cost,r,p,o,h,rfl⟩)

theorem exists_program_of_cost (f : MvPolynomial I F) :
    ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = polynomialProgramCost f := by
  unfold polynomialProgramCost
  exact Nat.find_spec (p := fun s => ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
    registerPolynomial p o = f ∧ p.cost = s) _

theorem polynomialProgramCost_le {r : ℕ} (p : Program F I r) (o : Fin r) :
    polynomialProgramCost (registerPolynomial p o) ≤ p.cost :=
  Nat.find_min' (p := fun s => ∃ (r : ℕ) (q : Program F I r) (j : Fin r),
    registerPolynomial q j = registerPolynomial p o ∧ q.cost = s) _ ⟨_, p, o, rfl, rfl⟩

/-- Compute the table entries once and feed their registers into the circuit
for the smaller universal map polynomial. -/
theorem polynomialProgramCost_bind_le (p : Family F I J) (f : MvPolynomial J F) :
    polynomialProgramCost (bind₁ (familyPolynomial p) f) ≤ p.cost + polynomialProgramCost f := by
  obtain ⟨r, q, o, hq, hc⟩ := exists_program_of_cost f
  let Q : Family F J Unit := ⟨r, q, fun _ => o⟩
  have he := familyPolynomial_compose p Q ()
  change familyPolynomial (p.compose Q) () = bind₁ (familyPolynomial p) (registerPolynomial q o) at he
  rw [hq] at he
  rw [← he]
  exact (polynomialProgramCost_le (p.compose Q).program _).trans_eq
    ((Family.cost_compose p Q).trans (congrArg (p.cost + ·) hc))

/-- A fixed multiple of `log(2N)` bounds the number of bits needed for `2N` symbols. -/
theorem clog_two_mul_le {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 (2*n) : ℝ) ≤ (2 / Real.log 2) * Real.log (2*n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log (2 * n) :=
    Real.log_le_log (by norm_num) (by linarith)
  have htwo : (1:ℝ) ≤ (2 * n : ℕ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) htwo)
  rw [← Real.natCeil_logb_natCast 2 (2*n)]
  simp only [Nat.cast_ofNat, Nat.cast_mul] at h ⊢
  unfold Real.logb at h
  have ht := (lt_div_iff₀ hl).mp (show (⌈Real.log (2 * n) / Real.log 2⌉₊ : ℝ) - 1 <
    Real.log (2*n) / Real.log 2 by linarith)
  unfold Real.logb
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

/-- Concrete polynomial programs and exact formal map identities give the
one-round cost recurrence used in the independent-set contradiction. The
integer `C` is uniform over the vertex bound and the old table width. -/
def gridTableCompressionOfCircuits
    {Addr : ℕ → Type*} (Z : (n w : ℕ) → MvPolynomial (Addr w) F)
    (a C : ℕ)
    (base : ∀ w : ℕ, 0 < w → polynomialProgramCost (Z 1 w) ≤ 2^(C*(w+1)))
    (round : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧ ∃ p : Family F (Addr w) (Addr w'),
      p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
      Z n w = bind₁ (familyPolynomial p) (Z (max 1 (n/a)) w')) :
    GridTableCompression a where
  cost n w := polynomialProgramCost (Z n w)
  pinConstant := C * max 1 (2 / Real.log 2)
  gateConstant := C * max 1 (2 / Real.log 2)
  widthConstant := C * max 1 (2 / Real.log 2)
  pin_nonneg := by positivity
  gate_nonneg := by positivity
  width_nonneg := by positivity
  finalCost w hw := by
    have h : 1 ≤ (2 / Real.log 2) * Real.log 2 := by
      rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))]; norm_num
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hbit := le_trans h (mul_le_mul_of_nonneg_right (le_max_right 1 _) hl)
    have hb := (Nat.cast_le (α := ℝ)).mpr (base w hw)
    rw [Nat.cast_pow, ← Real.rpow_natCast] at hb
    push_cast at hb
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbit
  step n w hn hw := by
    obtain ⟨w', hw', hsize, p, hcost, he⟩ := round n w hn hw
    let m := max 1 (n/a)
    let L := Real.log (2*n)
    let k : ℝ := max 1 (2 / Real.log 2)
    have hL : 0 ≤ L := Real.log_nonneg (by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
      linarith)
    have hbits : (Nat.clog 2 (2*n) : ℝ) ≤ k*L :=
      (clog_two_mul_le (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
    refine ⟨w', hw', ?_, ?_⟩
    · have h := (Nat.cast_le (α := ℝ)).mpr hsize
      push_cast at h
      apply h.trans
      rw [mul_assoc]
      gcongr
    · have hc : (p.cost : ℝ) ≤ (2:ℝ)^((C:ℝ)*k*(w+L)) := calc
        (p.cost : ℝ) ≤ ((2^(C*(w + Nat.clog 2 (2*n))) : ℕ) : ℝ) := by exact_mod_cast hcost
        _ = (2:ℝ)^((C:ℝ)*((w:ℝ)+Nat.clog 2 (2*n))) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
        _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbits
      rw [he]
      have h := (Nat.cast_le (α := ℝ)).mpr (polynomialProgramCost_bind_le p (Z m w'))
      rw [Nat.cast_add] at h
      exact h.trans (add_le_add_left hc _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGrid.GridPinEdgeless
section
/-! # The edgeless case in the independent-set grid lower bound

For an edgeless graph all occupancy bits are independent. Its polynomial
therefore has a linear-size exact formula. A family satisfying the Tree border
lower bound eventually has an edge, so both classes of its grid are nonempty.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical
namespace IndependentSetGrid

open PlanarPatch MvPolynomial Filter

variable {m n : ℕ}

/-- For an edgeless bipartite graph the polynomial is a product of linear forms,
one factor for every vertex, including isolated vertices. -/
theorem polynomial_edgeless {R : Type*} [CommSemiring R] {E : Fin m → Fin n → Prop}
    (h : ∀ i j, ¬E i j) :
    polynomial (R := R) E = ∏ v : Fin m ⊕ Fin n, (X (v,false) + X (v,true)) := by
  have hi (b : Bits m n) : Independent E b := fun i j he => (h i j he).elim
  rw [polynomial, generatingSum, Fintype.prod_sum_type]
  simp only [hi, ite_true, Fintype.sum_prod_type]
  calc
    _ = (∑ b : Fin m → Bool, ∏ i, X (R := R) (Sum.inl i,b i)) *
        ∑ b : Fin n → Bool, ∏ j, X (R := R) (Sum.inr j,b j) :=
      (Fintype.sum_mul_sum _ _).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => X (R := R) (Sum.inl (β := Fin n) i,b)),
        ← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => X (R := R) (Sum.inr (α := Fin m) j,b))]
      simp [add_comm]

variable {F : Type*} [Field F]

private theorem pairProduct_formula {I : Type*} (r : ℕ) (v : Fin r → I) :
    HasFormula (2*r+1)
      (∏ i, (X (R := F) (v i,false) + X (v i,true))) := by
  induction r with
  | zero => simpa using HasFormula.const (I := I × Bool) (1 : F)
  | succ r ih =>
    rw [Fin.prod_univ_succ]
    exact (((HasFormula.input (F := F) (v 0,false)).add
      (HasFormula.input (v 0,true))).mul (ih (fun i => v i.succ))).mono (by omega)

/-- One addition and at most one multiplication per graph vertex suffice. -/
theorem programCost_edgeless {E : Fin m → Fin n → Prop} (h : ∀ i j, ¬E i j) :
    polynomialProgramCost (polynomial (R := F) E) ≤ 2*(m+n) := by
  rw [polynomial_edgeless h]
  let L := Fin m ⊕ Fin n
  let e := (Fintype.equivFin L).symm
  have hprod := pairProduct_formula (F := F) (Fintype.card L) e
  rw [Equiv.prod_comp e (fun v => X (R := F) (v,false) + X (v,true))] at hprod
  obtain ⟨P,hP,hC⟩ := hprod
  have bound := polynomialProgramCost_le P.compile.program P.compile.output
  rw [registerPolynomial_compile, hP, P.compile.cost_eq] at bound
  have hc : Fintype.card L = m+n := by simp [L]
  rw [hc] at hC
  exact bound.trans (by omega)

/-- A stretched-exponential degree-component border lower bound forces an edge
for all sufficiently large graph orders. -/
theorem eventually_exists_edge [Infinite F] (m k : ℕ → ℕ)
    (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n in atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (polynomial (R := F) (E n))) :
    ∀ᶠ n in atTop, ∃ i j, E n i j := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gap := eventually_grid_exponent_lt (N := id) (p := 0) (δ := δ) (by norm_num) (by simpa using hδ)
    (inv_pos.mpr hlog) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change 0 < n ∧ (n:ℝ) ≤ (n:ℝ)^2/4 + 2*n
      exact ⟨hn, by nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]⟩)
  filter_upwards [gap, order, lower, eventually_gt_atTop (0 : ℕ)] with n hgap hn hl hpos
  by_contra! hedges
  obtain ⟨r,P,o,hP,hC⟩ := exists_program_of_cost (polynomial (R := F) (E n))
  have hc := programCost_edgeless (F := F) hedges
  rw [hn, ← hC] at hc
  have hborder := (degreeBorderSize_le_program n P o).trans hc
  rw [hP] at hborder
  have hlower : (2:ℝ)^((n:ℝ)^δ) ≤ 2*n := by
    change _ ≤ (degreeBorderSize n _ : ℝ) at hl
    exact hl.trans (by exact_mod_cast hborder)
  have hlogb : Real.logb 2 (2*(n:ℝ)) < (n:ℝ)^δ := by
    simpa [Real.logb, div_eq_inv_mul, id] using hgap
  exact ((Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mp hlogb).not_ge hlower

/-- Both dimensions of the rectangular grid are eventually positive. -/
theorem eventually_positive_classes [Infinite F] (m k : ℕ → ℕ)
    (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n in atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (polynomial (R := F) (E n))) :
    ∀ᶠ n in atTop, 0 < m n ∧ 0 < k n := by
  filter_upwards [eventually_exists_edge m k E order hδ lower] with n ⟨i,j,_⟩
  exact ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedWitnessBorder
section
/-! # The circuit-size bound throughout one characteristic

These results specialize the degree-component border model to the signed universal
polynomial. They transport a lower bound from one field to all fields of its
characteristic with the same exponent and the same threshold length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- In a fixed characteristic the signed witness has the same geometric border complexity
in each degree, independently of the coefficient field. -/
theorem signedWitnessBorderSize_eq_of_charP (F G : Type*) [Field F] [Field G] (p n : ℕ)
    [CharP F p] [CharP G p] :
    degreeBorderSize n (signedWitnessPolynomial F n) =
      degreeBorderSize n (signedWitnessPolynomial G n) := by
  simpa only [map_signedWitnessPolynomial] using
    (degreeBorderSize_eq_of_charP F G p n (signedWitnessPolynomial ℤ n))

/-- The degree-component stretched-exponential estimate over one field. -/
def SignedWitnessHardness (F : Type*) [Field F] (ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, DegreeBorderSizeAtLeast n ((2 : ℝ) ^ ((n : ℝ) ^ ε))
    (signedWitnessPolynomial F n)

/-- The field change preserves every single length that satisfies the lower bound. -/
theorem signedWitnessHardness_iff_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] (ε : ℝ) :
    SignedWitnessHardness F ε ↔ SignedWitnessHardness G ε :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ by
    unfold DegreeBorderSizeAtLeast
    rw [signedWitnessBorderSize_eq_of_charP F G p n])

end SpectralBooks
end LinearAlgebra
end OAI
end
