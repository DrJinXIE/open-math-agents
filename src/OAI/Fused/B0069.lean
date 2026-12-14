-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensorFlattening
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.Fused.B0051
import Mathlib.Analysis.Subadditive
import OAI.Fused.B0044
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensorBatching
import Mathlib.Analysis.SpecialFunctions.Log.Base
import OAI.LinearAlgebra.SpectralBooks.DimensionLaw
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
import OAI.LinearAlgebra.SpectralBooks.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Tensor
section
/-!
# Rectangular matrix multiplication over a field

We use the finite coefficient tensors and Kronecker powers from the matrix
multiplication library. The dimensions are the shared wire sizes, in the
paper's order `12, 23, 31`. The first site's coordinates are consequently
indexed by `Fin n31 × Fin n12`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators

section

section Rank

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

/-- Expanding in the coordinate bases of the first two sites gives a finite
decomposition into simple tensors. -/
theorem exists_rankAtMost (T : Tensor F X Y Z) : ∃ r, Tensor.RankAtMost T r := by
  classical
  let a : X × Y → X → F := fun p x => if p.1 = x then 1 else 0
  let b : X × Y → Y → F := fun p y => if p.2 = y then 1 else 0
  let c : X × Y → Z → F := fun p => T p.1 p.2
  refine ⟨Fintype.card (X × Y), ?_⟩
  have h : T = fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z := by
    funext x y z
    simp [a, b, c, Tensor.rankOne, Fintype.sum_prod_type, ite_mul, mul_ite]
  rw [h]
  exact Tensor.rankAtMost_sum_rankOne a b c

/-- The least number of simple tensors in a decomposition over the ground field. -/
def tensorRank (T : Tensor F X Y Z) : ℕ := by
  classical
  exact Nat.find (exists_rankAtMost T)

theorem rankAtMost_tensorRank (T : Tensor F X Y Z) : Tensor.RankAtMost T (tensorRank T) := by
  classical
  exact Nat.find_spec (exists_rankAtMost T)

theorem tensorRank_le_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost T r) : tensorRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_rankAtMost T) h

/-- The infimum of the positive tensor-power rank roots. -/
def asymptoticRank (T : Tensor F X Y Z) : ℝ :=
  ⨅ n : ℕ, (tensorRank (Tensor.power T (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)

theorem asymptoticRank_nonneg (T : Tensor F X Y Z) : 0 ≤ asymptoticRank T :=
  le_ciInf (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem asymptoticRank_le_tensorRank (T : Tensor F X Y Z) :
    asymptoticRank T ≤ tensorRank T := by
  have hu := ciInf_le ⟨(0 : ℝ), by rintro _ ⟨n, rfl⟩; positivity⟩ (0 : ℕ)
    (f := fun n : ℕ => (tensorRank (Tensor.power T (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹))
  have h₁ := tensorRank_le_of_rankAtMost ((rankAtMost_tensorRank T).power 1)
  simp only [pow_one] at h₁
  apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr h₁)
  simpa [asymptoticRank] using hu

end Rank

/-- The coefficient of the cyclic pattern `e_{ki} ⊗ e_{ij} ⊗ e_{jk}` is one. -/
abbrev matrixTensor (F : Type*) [Field F] (n12 n23 n31 : ℕ) :=
  Tensor.matrixCoefficients (K := F) (Fin n31) (Fin n12) (Fin n23)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Flattening
section
/-! # Flattening lower bounds in finite rectangular formats

Each flattening contains an identity minor. Applying the argument to powers,
whose wire indices are tuples, preserves the lower bound on taking roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MatrixMultiplication.Foundation

section Finite

variable {F A B C : Type*} [Field F] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype B] in
private theorem card_last_le_rank {r : ℕ} (b : B)
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Fintype.card C * Fintype.card A ≤ r := by
  rw [← Fintype.card_prod]
  apply h.card_le_of_identity (fun i : C × A => (i.2, b)) (fun i => (b, i.1)) id
  intro i j
  have hh := congrFun (congrFun (matrixMinor₃ (K := F) (A := A) (C := C) b) j) i
  simpa [Matrix.one_apply, eq_comm] using hh

/-- A rank decomposition bounds the cardinalities of all three local bases. -/
theorem matrixCoefficients_flattenings {r : ℕ} (a : A) (b : B) (c : C)
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    max (Fintype.card A * Fintype.card B)
      (max (Fintype.card B * Fintype.card C) (Fintype.card C * Fintype.card A)) ≤ r := by
  exact max_le (card_last_le_rank c (Tensor.matrixCoefficients_cyclic_rank h))
    (max_le (card_last_le_rank a
      (Tensor.matrixCoefficients_cyclic_rank (Tensor.matrixCoefficients_cyclic_rank h)))
      (card_last_le_rank b h))

end Finite

variable (F : Type*) [Field F] {n12 n23 n31 : ℕ}

/-- Reindexing the three sites of a tensor power by tuples of wire indices
turns it into a single larger matrix multiplication tensor. -/
theorem matrix_power_rankAtMost (s : ℕ) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F)
      (Fin s → Fin n31) (Fin s → Fin n12) (Fin s → Fin n23))
      (tensorRank (Tensor.power (matrixTensor F n12 n23 n31) s)) := by
  have h := (rankAtMost_tensorRank (Tensor.power (matrixTensor F n12 n23 n31) s)).pullback
    (fun x : (Fin s → Fin n31) × (Fin s → Fin n12) => fun i => (x.1 i, x.2 i))
    (fun y : (Fin s → Fin n12) × (Fin s → Fin n23) => fun i => (y.1 i, y.2 i))
    (fun z : (Fin s → Fin n23) × (Fin s → Fin n31) => fun i => (z.1 i, z.2 i))
  convert h using 1
  funext x y z
  exact (Tensor.matrixCoefficients_power s x y z).symm

/-- The largest local dimension bounds ordinary rank from below. -/
theorem matrix_flattening_le_tensorRank (h12 : 0 < n12) (h23 : 0 < n23) (h31 : 0 < n31) :
    max (n31 * n12) (max (n12 * n23) (n23 * n31)) ≤
      tensorRank (matrixTensor F n12 n23 n31) := by
  simpa using matrixCoefficients_flattenings
    (F := F) (⟨0, h31⟩ : Fin n31) (⟨0, h12⟩ : Fin n12) (⟨0, h23⟩ : Fin n23)
    (rankAtMost_tensorRank (matrixTensor F n12 n23 n31))

/-- The largest local dimension bounds asymptotic rank from below over every field. -/
theorem matrix_flattening_le_asymptoticRank (h12 : 0 < n12) (h23 : 0 < n23) (h31 : 0 < n31) :
    (max (n31 * n12) (max (n12 * n23) (n23 * n31)) : ℕ) ≤
      asymptoticRank (matrixTensor F n12 n23 n31) := by
  apply le_ciInf
  intro s
  have h := matrixCoefficients_flattenings
    (fun _ => (⟨0, h31⟩ : Fin n31)) (fun _ => (⟨0, h12⟩ : Fin n12))
    (fun _ => (⟨0, h23⟩ : Fin n23)) (matrix_power_rankAtMost F (s + 1))
  simp only [Fintype.card_pi_const, Fintype.card_fin, ← mul_pow] at h
  apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (show 0 < (s : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast]
  have hm (a b : ℕ) : max a b ^ (s+1) = max (a ^ (s+1)) (b ^ (s+1)) :=
    (pow_left_mono (n := s+1)).map_max
  have hh : max (n31 * n12) (max (n12 * n23) (n23 * n31)) ^ (s+1) ≤
      tensorRank (Tensor.power (matrixTensor F n12 n23 n31) (s+1)) := by
    simpa only [hm] using h
  exact_mod_cast hh

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankLimit
section
/-! # The limit defining asymptotic tensor rank

Splitting Kronecker powers gives a submultiplicative sequence of natural
ranks. Applying Fekete's lemma to their logarithms identifies the manuscript's
limit with the infimum of the positive-index rank roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

/-- The positive-index root infimum is the limit for a natural-valued
submultiplicative sequence, including sequences with a zero term. -/
theorem tendsto_root_of_submultiplicative (r : ℕ → ℕ)
    (hmul : ∀ m n, r (m + n) ≤ r m * r n) :
    Tendsto (fun n : ℕ => (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) atTop
      (𝓝 (⨅ n : ℕ, (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹))) := by
  let root (n : ℕ) := (r (n + 1) : ℝ) ^ ((n + 1 : ℝ)⁻¹)
  change Tendsto root atTop (𝓝 (⨅ n, root n))
  have hnonneg n : 0 ≤ root n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdd : BddBelow (Set.range root) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnonneg n
  by_cases hz : ∃ k, r k = 0
  · obtain ⟨k, hk⟩ := hz
    have heq (n : ℕ) (hn : k ≤ n) : root n = 0 := by
      have h := hmul k (n + 1 - k)
      rw [show k + (n + 1 - k) = n + 1 by omega, hk, zero_mul, Nat.le_zero] at h
      simp [root, h, Real.zero_rpow (by positivity : ((n + 1 : ℝ)⁻¹) ≠ 0)]
    have hinf : (⨅ n, root n) = 0 :=
      le_antisymm ((ciInf_le hbdd k).trans_eq (heq k le_rfl)) (le_ciInf hnonneg)
    rw [hinf]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn => (heq n hn).symm⟩)
  · push Not at hz
    have hpos (n : ℕ) : (0 : ℝ) < r n := by exact_mod_cast Nat.pos_of_ne_zero (hz n)
    let u (n : ℕ) := Real.log (r n)
    have hsub : Subadditive u := by
      intro m n
      dsimp [u]
      rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
      apply Real.log_le_log (hpos _)
      exact_mod_cast hmul m n
    have hu : BddBelow (Set.range fun n : ℕ => u n / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (hz n))) (Nat.cast_nonneg _)
    have hroot n : root n = Real.exp (u (n + 1) / (n + 1)) := by
      dsimp only [root]
      rw [Real.rpow_def_of_pos (hpos _)]
      rfl
    have hlim : Tendsto root atTop (𝓝 (Real.exp hsub.lim)) := by
      have h := (Real.continuous_exp.continuousAt.tendsto.comp
        ((hsub.tendsto_lim hu).comp (tendsto_add_atTop_nat 1)))
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ← hroot] using h
    have hinf : (⨅ n, root n) = Real.exp hsub.lim := by
      refine le_antisymm (ge_of_tendsto' hlim (ciInf_le hbdd)) (le_ciInf fun n => ?_)
      rw [hroot, Real.exp_le_exp]
      simpa only [Nat.cast_succ] using
        hsub.lim_le_div hu (Nat.succ_ne_zero n)
    rwa [hinf]

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

private def splitPowerWord {A : Type*} (m n : ℕ) (x : Fin (m + n) → A) :
    (Fin m → A) × (Fin n → A) :=
  (x ∘ Fin.castAdd n, x ∘ Fin.natAdd m)

/-- Splitting each site's words into a prefix and suffix shows that the
rank of Kronecker powers is submultiplicative. -/
theorem tensorRank_power_add_le (T : Tensor F X Y Z) (m n : ℕ) :
    tensorRank (Tensor.power T (m + n)) ≤
      tensorRank (Tensor.power T m) * tensorRank (Tensor.power T n) := by
  have h := ((rankAtMost_tensorRank (Tensor.power T m)).product
    (rankAtMost_tensorRank (Tensor.power T n))).pullback
    (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
  apply tensorRank_le_of_rankAtMost
  have heq : Tensor.power T (m + n) = Tensor.pullback
      (splitPowerWord m n) (splitPowerWord m n) (splitPowerWord m n)
      (Tensor.product (Tensor.power T m) (Tensor.power T n)) := by
    funext x y z
    exact Fin.prod_univ_add (fun i => T (x i) (y i) (z i))
  rw [heq]
  exact h

/-- The tensor-power rank roots converge to asymptotic rank. -/
theorem tendsto_tensorRank_power_root (T : Tensor F X Y Z) :
    Tendsto (fun n : ℕ => (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (asymptoticRank T)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, asymptoticRank] using
    tendsto_root_of_submultiplicative (fun n => tensorRank (Tensor.power T n))
      (tensorRank_power_add_le T)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankProfiles
section
/-!
# Type-count expansion of bounded-rank tensors

In the expansion of a tensor power, the product of the first-site factors depends
only on the histogram of rank summands and first-site letters. Grouping all three
sites by their histograms gives a fixed spanning family over the ground field.
Each member is itself a sum indexed by the words of rank summands.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

noncomputable section

variable {F X Y Z : Type*} [Field F] {r n : ℕ}

/-- Joint multiplicities of a rank summand and a letter in a word of length `n`. -/
abbrev RankProfile (r n : ℕ) (X : Type*) := Fin r × X → Fin (n + 1)

/-- One local histogram at each site of a three-tensor. -/
abbrev TripleRankProfile (r n : ℕ) (X Y Z : Type*) :=
  RankProfile r n X × RankProfile r n Y × RankProfile r n Z

/-- An indicator vector for words of a prescribed joint histogram with `s`. -/
def rankProfileIndicator (s : Fin n → Fin r) (a : RankProfile r n X) (x : Fin n → X) : F := by
  classical
  exact if rankProfileHistogram s x = a then 1 else 0

/-- The tensor counting all rank-summand words with the given three site histograms. -/
def rankProfileTensor (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    Tensor F (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∑ s : Fin n → Fin r, Tensor.rankOne
    (rankProfileIndicator s a) (rankProfileIndicator s b) (rankProfileIndicator s c) x y z

theorem rankProfileTensor_rankAtMost (a : RankProfile r n X) (b : RankProfile r n Y)
    (c : RankProfile r n Z) : Tensor.RankAtMost (rankProfileTensor (F := F) a b c) (r ^ n) := by
  unfold rankProfileTensor
  simpa only [rankProfileTensor, Fintype.card_pi_const, Fintype.card_fin] using Tensor.rankAtMost_sum_rankOne
    (fun s => rankProfileIndicator (F := F) s a) (fun s => rankProfileIndicator s b)
    (fun s => rankProfileIndicator s c)

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- The expansion of a rank formula as a linear combination of the profile tensors. -/
theorem power_eq_sum_rankProfileTensors (n : ℕ) (L : Fin r → X → F) (M : Fin r → Y → F)
    (N : Fin r → Z → F) :
    Tensor.power (fun x y z => ∑ i, Tensor.rankOne (L i) (M i) (N i) x y z) n =
      ∑ p : TripleRankProfile r n X Y Z,
        (rankProfileWeight L p.1 * rankProfileWeight M p.2.1 * rankProfileWeight N p.2.2) •
          rankProfileTensor p.1 p.2.1 p.2.2 := by
  classical
  funext x y z
  simp only [Tensor.power, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    rankProfileTensor, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (p : TripleRankProfile r n X Y Z) (s : Fin n → Fin r) => _)]
  apply Finset.sum_congr rfl
  intro s _
  let p : TripleRankProfile r n X Y Z :=
    (rankProfileHistogram s x, rankProfileHistogram s y, rankProfileHistogram s z)
  rw [Finset.sum_eq_single p]
  · simp [p, rankProfileWeight_histogram, Tensor.rankOne, rankProfileIndicator,
      Finset.prod_mul_distrib]
  · rintro ⟨a, b, c⟩ _ hne
    by_cases ha : rankProfileHistogram s x = a <;> by_cases hb : rankProfileHistogram s y = b
    · have hc : rankProfileHistogram s z ≠ c := fun hc => hne (by simp [p, ha, hb, hc])
      simp [Tensor.rankOne, rankProfileIndicator, hc]
    all_goals simp [Tensor.rankOne, rankProfileIndicator, *]
  · simp

/-- Powers of all tensors of rank at most `r` lie in the same profile span. -/
theorem power_mem_span_rankProfileTensors {U : Tensor F X Y Z} {r : ℕ}
    (hU : Tensor.RankAtMost U r) (n : ℕ) : Tensor.power U n ∈ Submodule.span F
      (Set.range (fun p : TripleRankProfile r n X Y Z =>
        rankProfileTensor (F := F) p.1 p.2.1 p.2.2)) := by
  classical
  rcases hU with ⟨L, M, N, rfl⟩
  rw [power_eq_sum_rankProfileTensors]
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankCoefficients
section
/-! # Finite fields of definition for rank decompositions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

/-- A rank decomposition of a finite tensor over an algebraic extension is
already defined over a finite-dimensional intermediate field. -/
theorem exists_finiteDimensional_rankAtMost {F K X Y Z : Type*}
    [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    [Finite X] [Finite Y] [Finite Z] {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    ∃ S : IntermediateField F K, FiniteDimensional F S ∧
      Tensor.RankAtMost (fun x y z => algebraMap F S (T x y z)) r := by
  rcases h with ⟨a, b, c, h⟩
  let coeff : Fin r × (X ⊕ Y ⊕ Z) → K :=
    fun p => p.2.elim (a p.1) (Sum.elim (b p.1) (c p.1))
  let S := IntermediateField.adjoin F (Set.range coeff)
  have hmem (i : Fin r) (j : X ⊕ Y ⊕ Z) : coeff (i, j) ∈ S :=
    IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral), ?_⟩
  refine ⟨fun i x => ⟨a i x, hmem i (.inl x)⟩,
    fun i y => ⟨b i y, hmem i (.inr (.inl y))⟩,
    fun i z => ⟨c i z, hmem i (.inr (.inr z))⟩, ?_⟩
  funext x y z
  apply Subtype.ext
  simpa [Tensor.rankOne, IntermediateField.coe_sum] using congrFun (congrFun (congrFun h x) y) z

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderRank
section
/-! # Geometric border rank

We use equations of the affine Zariski closure in a fixed tensor format. Both
the polynomials and the rank decompositions tested by their equations are
taken over the algebraic closure of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

noncomputable section

variable {F X Y Z : Type*} [Field F]

/-- The scalar extension of a tensor, entry by entry. -/
def toAlgebraicClosure (T : Tensor F X Y Z) : Tensor (AlgebraicClosure F) X Y Z :=
  fun x y z => algebraMap F (AlgebraicClosure F) (T x y z)

/-- Evaluate a polynomial in the tensor entries. -/
def tensorEval (T : Tensor F X Y Z) : MvPolynomial (X × Y × Z) F →+* F :=
  MvPolynomial.eval (fun p => T p.1 p.2.1 p.2.2)

/-- Membership in the Zariski closure of the rank-at-most-`r` locus after scalar extension. -/
def GeometricBorderRankAtMost (T : Tensor F X Y Z) (r : ℕ) : Prop :=
  ∀ p : MvPolynomial (X × Y × Z) (AlgebraicClosure F),
    (∀ S : Tensor (AlgebraicClosure F) X Y Z, S.RankAtMost r → tensorEval S p = 0) →
      tensorEval (toAlgebraicClosure T) p = 0

theorem geometricBorderRankAtMost_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (h : T.RankAtMost r) : GeometricBorderRankAtMost T r := by
  exact fun p hp => hp _ (h.map (algebraMap F (AlgebraicClosure F)))

/-- A determinant of coordinate entries is a polynomial in the tensor. -/
private theorem eval_minor {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (S : Tensor K X Y Z) (entry : I → I → X × Y × Z) :
    tensorEval S (Matrix.of (fun i j =>
      MvPolynomial.X (entry i j) : I → I → MvPolynomial (X × Y × Z) K)).det =
    (Matrix.of fun i j => S (entry i j).1 (entry i j).2.1 (entry i j).2.2).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [tensorEval]

variable [Fintype X] [Fintype Y]

private theorem exists_geometricBorderRankAtMost (T : Tensor F X Y Z) :
    ∃ r, GeometricBorderRankAtMost T r :=
  ⟨_, geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T)⟩

/-- The least rank whose locus has the scalar-extended tensor in its Zariski closure. -/
def geometricBorderRank (T : Tensor F X Y Z) : ℕ := by
  classical
  exact Nat.find (exists_geometricBorderRankAtMost T)

theorem geometricBorderRankAtMost_geometricBorderRank (T : Tensor F X Y Z) :
    GeometricBorderRankAtMost T (geometricBorderRank T) := by
  classical
  exact Nat.find_spec (exists_geometricBorderRankAtMost T)

theorem geometricBorderRank_le_of_atMost {T : Tensor F X Y Z} {r : ℕ}
    (h : GeometricBorderRankAtMost T r) : geometricBorderRank T ≤ r := by
  classical
  exact Nat.find_min' (exists_geometricBorderRankAtMost T) h

theorem geometricBorderRank_le_tensorRank (T : Tensor F X Y Z) :
    geometricBorderRank T ≤ tensorRank T :=
  geometricBorderRank_le_of_atMost (geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T))

/-- A nonzero minor whose determinant vanishes on tensors of insufficient
rank supplies a lower bound on geometric border rank. -/
theorem card_le_geometricBorderRank_of_minor {I : Type*} [Fintype I] [DecidableEq I]
    (T : Tensor F X Y Z) (entry : I → I → X × Y × Z)
    (hne : (Matrix.of fun i j => T (entry i j).1 (entry i j).2.1 (entry i j).2.2).det ≠ 0)
    (hvanish : ∀ (S : Tensor (AlgebraicClosure F) X Y Z) (r : ℕ), S.RankAtMost r →
      r < Fintype.card I →
      (Matrix.of fun i j => S (entry i j).1 (entry i j).2.1 (entry i j).2.2).det = 0) :
    Fintype.card I ≤ geometricBorderRank T := by
  by_contra! hlt
  let p := (Matrix.of (fun i j => MvPolynomial.X (entry i j) :
    I → I → MvPolynomial (X × Y × Z) (AlgebraicClosure F))).det
  have he := geometricBorderRankAtMost_geometricBorderRank T p (fun S hS => by
    rw [show tensorEval S p = _ from eval_minor S entry]
    exact hvanish S _ hS hlt)
  rw [show tensorEval (toAlgebraicClosure T) p = _ from eval_minor _ entry] at he
  let A : Matrix I I F := Matrix.of fun i j => T (entry i j).1 (entry i j).2.1 (entry i j).2.2
  change ((algebraMap F (AlgebraicClosure F)).mapMatrix A).det = 0 at he
  rw [← RingHom.map_det] at he
  exact hne ((map_eq_zero _).mp he)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralPoint
section
/-! # Spectral evaluation and tensor rank

We record the properties of a normalized spectral point needed for a rank lower
bound. All local maps act on actual three-site coefficient tensors. The
comparison with asymptotic rank follows by applying the exact rank comparison
to every positive tensor power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

/-- The normalized, multiplicative, restriction-monotone evaluation underlying a
three-site spectral point. Only its laws used in the rank comparison are required. -/
structure RankFunctional (F : Type*) [Field F] where
  value {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] : Tensor F X Y Z → ℝ≥0
  diagonal (r : ℕ) : value (Tensor.diagonal (K := F) (Fin r)) = r
  product {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] [Fintype W] (T : Tensor F X Y Z) (S : Tensor F U V W) :
    value (Tensor.product T S) = value T * value S
  restrict_le {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] [Fintype W] (T : Tensor F X Y Z)
      (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    value (Tensor.restrict A B C T) ≤ value T

namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)
variable {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Fintype V] [Fintype W]

theorem pullback_le (T : Tensor F X Y Z) (a : U → X) (b : V → Y) (c : W → Z) :
    φ.value (Tensor.pullback a b c T) ≤ φ.value T := by
  classical
  convert φ.restrict_le T
      (fun u x => if x = a u then 1 else 0)
      (fun v y => if y = b v then 1 else 0)
      (fun w z => if z = c w then 1 else 0) using 2
  funext u v w
  simp [Tensor.pullback, Tensor.restrict, ite_mul, mul_ite]

theorem pullback_equiv (T : Tensor F X Y Z) (a : U ≃ X) (b : V ≃ Y) (c : W ≃ Z) :
    φ.value (Tensor.pullback a b c T) = φ.value T := by
  refine le_antisymm (φ.pullback_le T a b c) ?_
  have h := φ.pullback_le (Tensor.pullback a b c T) a.symm b.symm c.symm
  have heq : Tensor.pullback a.symm b.symm c.symm (Tensor.pullback a b c T) = T := by
    funext x y z
    simp [Tensor.pullback]
  rwa [heq] at h

theorem le_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ} (hr : Tensor.RankAtMost T r) :
    φ.value T ≤ r := by
  obtain ⟨a,b,c,ht⟩ := hr
  have heq : Tensor.restrict (fun x i => a i x) (fun y j => b j y)
      (fun z k => c k z) (Tensor.diagonal (K := F) (Fin r)) = T := by
    rw [ht]
    funext x y z
    simp [Tensor.restrict, Tensor.diagonal, Tensor.rankOne, mul_ite, ite_and]
  rw [← φ.diagonal, ← heq]
  apply φ.restrict_le

theorem le_tensorRank (T : Tensor F X Y Z) : φ.value T ≤ tensorRank T :=
  φ.le_of_rankAtMost (rankAtMost_tensorRank T)

/-- An entry equal to one supplies the one-dimensional unit tensor. -/
theorem one_le_of_entry_one {T : Tensor F X Y Z} {x : X} {y : Y} {z : Z}
    (h : T x y z = 1) : 1 ≤ φ.value T := by
  have heq : Tensor.pullback (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (fun _ : Fin 1 => z) T =
      Tensor.diagonal (K := F) (Fin 1) := by
    funext i j k
    simp [Tensor.pullback, Tensor.diagonal, h, Subsingleton.elim i j, Subsingleton.elim j k]
  have hh := φ.pullback_le T (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (fun _ : Fin 1 => z)
  simpa only [heq, φ.diagonal, Nat.cast_one] using hh

private def uncons {A : Type} (n : ℕ) : (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun f := (f 0, fun i => f i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv f := by funext i; induction i using Fin.cases <;> simp
  right_inv x := by ext <;> simp

theorem power_succ (T : Tensor F X Y Z) (n : ℕ) :
    φ.value (Tensor.power T (n + 1)) = φ.value T ^ (n + 1) := by
  induction n with
  | zero =>
    let e (A : Type) : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A
    have ht : Tensor.power T 1 = Tensor.pullback (e X) (e Y) (e Z) T := by
      funext x y z
      simp [Tensor.power, Tensor.pullback, e, Equiv.funUnique, Subsingleton.elim (default : Fin 1) 0]
    rw [ht, φ.pullback_equiv, pow_one]
  | succ n ih =>
    have ht : Tensor.power T (n + 1 + 1) =
        Tensor.pullback (uncons (n + 1)) (uncons (n + 1)) (uncons (n + 1))
          (Tensor.product T (Tensor.power T (n + 1))) := by
      funext x y z
      exact Fin.prod_univ_succ _
    rw [ht, φ.pullback_equiv, φ.product, ih, pow_succ' _ (n + 1)]

/-- A normalized spectral evaluation is bounded by the infimum of the
positive power rank roots, in the ground field. -/
theorem le_asymptoticRank (T : Tensor F X Y Z) : (φ.value T : ℝ) ≤ asymptoticRank T := by
  apply le_ciInf
  intro n
  have h := φ.le_tensorRank (Tensor.power T (n + 1))
  rw [φ.power_succ] at h
  have hr : (φ.value T : ℝ) ^ (n + 1) ≤ tensorRank (Tensor.power T (n + 1)) := by
    exact_mod_cast h
  have hroot := Real.rpow_le_rpow (by positivity) hr (by positivity : 0 ≤ ((n + 1 : ℝ)⁻¹))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _), Nat.cast_succ,
    mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0), Real.rpow_one] at hroot

end RankFunctional
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireProduct
section
/-! # Matrix multiplication as a product of wires

Each shared wire is an identity matrix at its two endpoints and has a
one-dimensional slot at the remaining site. After grouping the two nontrivial
legs at each site in cyclic order, the three wires give the coefficient tensor
of rectangular matrix multiplication.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

/-- The identity wire between sites one and two. -/
def wire12 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F (Fin n) (Fin n) Unit :=
  fun i j _ ↦ if i = j then 1 else 0

/-- The identity wire between sites two and three. -/
def wire23 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F Unit (Fin n) (Fin n) :=
  fun _ i j ↦ if i = j then 1 else 0

/-- The identity wire between sites three and one. -/
def wire31 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F (Fin n) Unit (Fin n) :=
  fun i _ j ↦ if j = i then 1 else 0

/-- Group the two incident wire legs at the first site. -/
def wireSite1Equiv (n12 n31 : ℕ) :
    Fin n31 × Fin n12 ≃ (Fin n12 × Unit) × Fin n31 where
  toFun x := ((x.2, ()), x.1)
  invFun x := (x.2, x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the two incident wire legs at the second site. -/
def wireSite2Equiv (n12 n23 : ℕ) :
    Fin n12 × Fin n23 ≃ (Fin n12 × Fin n23) × Unit where
  toFun x := (x, ())
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the two incident wire legs at the third site. -/
def wireSite3Equiv (n23 n31 : ℕ) :
    Fin n23 × Fin n31 ≃ (Unit × Fin n23) × Fin n31 where
  toFun x := (((), x.1), x.2)
  invFun x := (x.1.2, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Matrix multiplication is the product of its three two-site diagonals,
up to local bijections of the coordinate bases. -/
theorem matrixTensor_eq_wireProduct (F : Type*) [Field F] (n12 n23 n31 : ℕ) :
    matrixTensor F n12 n23 n31 =
      Tensor.pullback (wireSite1Equiv n12 n31) (wireSite2Equiv n12 n23) (wireSite3Equiv n23 n31)
        (Tensor.product (Tensor.product (wire12 F n12) (wire23 F n23)) (wire31 F n31)) := by
  funext x y z
  simp only [matrixTensor, Tensor.matrixCoefficients, Tensor.pullback, Tensor.product,
    wire12, wire23, wire31, wireSite1Equiv, wireSite2Equiv, wireSite3Equiv,
    Equiv.coe_fn_mk]
  by_cases h12 : x.2 = y.1 <;> by_cases h23 : y.2 = z.1 <;>
    by_cases h31 : z.2 = x.1 <;> simp [h12, h23, h31]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireEvaluation
section
/-! # The price of each matrix multiplication wire

A normalized spectral evaluation on three sites gives a monotone multiplicative
function of the dimension on each of the three wires. Hence its logarithmic
wire price is its binary wire price times the logarithm of the dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped NNReal
namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)

/-- The normalized values of the three wires in cyclic order. -/
def wireValue (e : Fin 3) (n : ℕ) : ℝ≥0 :=
  ![φ.value (wire12 F n), φ.value (wire23 F n), φ.value (wire31 F n)] e

theorem wireValue_mono (e : Fin 3) : Monotone (φ.wireValue e) := by
  intro m n h
  let f := Fin.castLE h
  have hf : Function.Injective f := Fin.castLE_injective h
  fin_cases e
  · have hp : Tensor.pullback f f id (wire12 F n) = wire12 F m := by
      funext i j k
      simp [Tensor.pullback, wire12, hf.eq_iff]
    change φ.value (wire12 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback id f f (wire23 F n) = wire23 F m := by
      funext i j k
      simp [Tensor.pullback, wire23, hf.eq_iff]
    change φ.value (wire23 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback f id f (wire31 F n) = wire31 F m := by
      funext i j k
      simp [Tensor.pullback, wire31, hf.eq_iff]
    change φ.value (wire31 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _

theorem wireValue_one (e : Fin 3) : φ.wireValue e 1 = 1 := by
  let f : Unit ≃ Fin 1 := Equiv.ofUnique _ _
  let D := Tensor.diagonal (K := F) (Fin 1)
  fin_cases e
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) f D = wire12 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire12, D, Tensor.diagonal]
      grind
    change φ.value (wire12 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback f (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) D = wire23 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire23, D, Tensor.diagonal]
      grind
    change φ.value (wire23 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) f (Equiv.refl (Fin 1)) D = wire31 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire31, D, Tensor.diagonal]
      grind
    change φ.value (wire31 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]

theorem wireValue_mul (e : Fin 3) (m n : ℕ) :
    φ.wireValue e (m * n) = φ.wireValue e m * φ.wireValue e n := by
  let f : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let u : Unit × Unit ≃ Unit := Equiv.prodUnique Unit Unit
  fin_cases e
  · have hp : Tensor.pullback f f u (wire12 F (m * n)) =
        Tensor.product (wire12 F m) (wire12 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire12, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire12 F (m * n)) = φ.value (wire12 F m) * φ.value (wire12 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback u f f (wire23 F (m * n)) =
        Tensor.product (wire23 F m) (wire23 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire23, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire23 F (m * n)) = φ.value (wire23 F m) * φ.value (wire23 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback f u f (wire31 F (m * n)) =
        Tensor.product (wire31 F m) (wire31 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire31, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire31 F (m * n)) = φ.value (wire31 F m) * φ.value (wire31 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]

/-- The value of a wire of arbitrary positive order is determined by its
binary value at the same placement. -/
theorem wireValue_eq_rpow (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    (φ.wireValue e n : ℝ) = (n : ℝ) ^ Real.logb 2 (φ.wireValue e 2) := by
  exact dimension_value_eq_rpow (v := fun q => (φ.wireValue e q : ℝ))
    (fun _ _ hij => by exact_mod_cast φ.wireValue_mono e hij)
    (by simp [φ.wireValue_one]) (fun m q => by simp [φ.wireValue_mul]) hn

/-- Formula for the logarithmic price of a wire on any of the three edges. -/
theorem logb_wireValue (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (φ.wireValue e n) = Real.logb 2 (φ.wireValue e 2) * Real.logb 2 n := by
  rw [φ.wireValue_eq_rpow e hn, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

end RankFunctional

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteRankFunctional
section
/-! # Evaluating three-site tensors at a finite-site spectral point

The site-indexed coefficient convention and the curried convention used by
matrix multiplication describe the same three-index arrays. In particular,
their products, diagonals, and three local restricting maps agree after
relabeling coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal
noncomputable section

private def tuple {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i => i.elim0)))

private def coords (A : Fin 3 → Type*) : (∀ i, A i) ≃ A 0 × A 1 × A 2 :=
  (Fin.consEquiv A).symm.trans ((Equiv.refl _).prodCongr (piFinTwoEquiv _))

variable {F : Type*} [CommSemiring F] {X Y Z U V W : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

/-- Regard a matrix-multiplication coefficient array as a tensor on three sites. -/
def ofThree (T : Tensor F X Y Z) : Raw (Fin 3) F where
  Leg := ![X, Y, Z]
  finiteLeg := tuple (inferInstanceAs (Fintype X)) (inferInstanceAs (Fintype Y)) (inferInstanceAs (Fintype Z))
  coeff := fun x => T (x 0) (x 1) (x 2)

/-- Local restriction agrees in the curried and site-indexed conventions. -/
theorem ofThree_restrict (T : Tensor F X Y Z) (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    (ofThree (Tensor.restrict A B C T)).Restricts (ofThree T) := by
  let : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i = j)
  let M : ∀ i, (ofThree (Tensor.restrict A B C T)).Leg i → (ofThree T).Leg i → F := tuple A B C
  refine ⟨M, fun p => ?_⟩
  change (∑ x, ∑ y, ∑ z, A (p 0) x * B (p 1) y * C (p 2) z * T x y z) =
    ∑ q : (i : Fin 3) → (ofThree T).Leg i, T (q 0) (q 1) (q 2) * ∏ i, M i (p i) (q i)
  let e := coords (ofThree T).Leg
  calc
    _ = ∑ q : X × Y × Z, A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv e.symm
      intro q
      simp only [Fin.prod_univ_three]
      change A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 =
        T q.1 q.2.1 q.2.2 * (A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2)
      ac_rfl

/-- The grouped tensor product in both coordinate conventions pairs the same three indices. -/
theorem ofThree_product (T : Tensor F X Y Z) (S : Tensor F U V W) :
    (ofThree (Tensor.product T S)).Equivalent ((ofThree T).mul (ofThree S)) := by
  let e : ∀ i, (ofThree (Tensor.product T S)).Leg i ≃ ((ofThree T).mul (ofThree S)).Leg i :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro p
  rfl

private theorem diagonal_eq_sum {α : Type} [Fintype α] [DecidableEq α] (q : Fin 3 → α) :
    (if q 0 = q 1 ∧ q 0 = q 2 then (1 : F) else 0) =
      ∑ a : α, @ite F (q = fun _ => a) (Classical.propDecidable _) 1 0 := by
  have eq (a : α) : q = (fun _ => a) ↔ q 0 = a ∧ q 1 = a ∧ q 2 = a := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp_rw [eq]
  rw [Finset.sum_eq_single (q 0)]
  · simp [eq_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The full diagonal in the rank model is the common-label site diagonal. -/
theorem ofThree_diagonal (α : Type) [Fintype α] [DecidableEq α] :
    (ofThree (Tensor.diagonal (K := F) α)).Equivalent (Raw.diagonal (Fin 3) F α) := by
  let e : ∀ i, (ofThree (Tensor.diagonal (K := F) α)).Leg i ≃ α :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro x
  exact diagonal_eq_sum (F := F) (fun i => e i (x i))

/-- Evaluation at a normalized three-site spectral point gives the multiplicative,
restriction-monotone functional used for the rectangular rank bounds. -/
def rankFunctionalOfSpectrum {K : Type*} [Field K]
    (f : normalizedSpectrum (fun x y : TensorClass.{0} (Fin 3) K => x ≤ y)) : RankFunctional K where
  value T := f.1 (ofRaw (ofThree T))
  diagonal r := by
    rw [ofRaw_eq_iff.mpr (ofThree_diagonal (F := K) (Fin r)), ofRaw_diagonal_fin_eq_natCast]
    exact map_natCast (normalizedSpectrum.toRingHom f) r
  product T S := by
    rw [ofRaw_eq_iff.mpr (ofThree_product T S), ofRaw_mul]
    exact f.2.2.2.2.1 _ _
  restrict_le T A B C := f.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (ofThree_restrict T A B C))

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PowerClosure
section
/-! # Closure of the tensor-power span

Every linear equation on a tensor power pulls back to a polynomial equation
on the original tensor. Thus membership in a fixed linear span extends to the
Zariski closure of a rank locus.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

private theorem power_dual_is_polynomial (n : ℕ)
    (f : Module.Dual K (Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))) :
    ∃ p : MvPolynomial (X × Y × Z) K, ∀ S : Tensor K X Y Z,
      tensorEval S p = f (Tensor.power S n) := by
  classical
  let e (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :
      Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
    fun x' y' z' => if x = x' ∧ y = y' ∧ z = z' then 1 else 0
  refine ⟨∑ x, ∑ y, ∑ z, MvPolynomial.C (f (e x y z)) *
    ∏ i : Fin n, MvPolynomial.X (x i, y i, z i), ?_⟩
  intro S
  have he : Tensor.power S n =
      ∑ x, ∑ y, ∑ z, (Tensor.power S n x y z) • e x y z := by
    funext x' y' z'
    simp [e, Finset.sum_apply, Pi.smul_apply, ite_and]
  rw [he]
  simp [tensorEval, Tensor.power, mul_comm]

/-- A linear span containing all powers of tensors of rank at most `r`
contains the powers of tensors in the Zariski closure of that rank locus. -/
theorem power_mem_span_of_closure {ι : Type*} {r n : ℕ} {T : Tensor K X Y Z}
    (hT : ∀ p : MvPolynomial (X × Y × Z) K,
      (∀ S : Tensor K X Y Z, S.RankAtMost r → tensorEval S p = 0) → tensorEval T p = 0)
    (W : ι → Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z))
    (hW : ∀ S : Tensor K X Y Z, S.RankAtMost r →
      Tensor.power S n ∈ Submodule.span K (Set.range W)) :
    Tensor.power T n ∈ Submodule.span K (Set.range W) := by
  by_contra hn
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p, hp⟩ := power_dual_is_polynomial n f
  apply hf
  rw [← hp]
  apply hT
  intro S hS
  rw [hp, ← Submodule.mem_bot K, ← hker]
  exact ⟨_, hW S hS, rfl⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpanDescent
section
/-! # Descent of a linear span in a fixed tensor format

A linear retraction from the algebraic closure onto the ground field recovers
a ground-field expansion from a linear combination of scalar-extended tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {F X Y Z I : Type*} [Field F] [Fintype I]

/-- A linear dependence expressing a ground tensor in the span of ground
tensors descends from the algebraic closure. -/
theorem mem_span_of_toAlgebraicClosure_mem_span (T : Tensor F X Y Z)
    (W : I → Tensor F X Y Z)
    (h : toAlgebraicClosure T ∈
      Submodule.span (AlgebraicClosure F) (Set.range (fun i => toAlgebraicClosure (W i)))) :
    T ∈ Submodule.span F (Set.range W) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F (AlgebraicClosure F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F (AlgebraicClosure F)).injective)
  have retract (t : F) : l (algebraMap F (AlgebraicClosure F) t) = t :=
    LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun i => l (a i), ?_⟩
  funext x y z
  have ha' := congrArg (fun S : Tensor (AlgebraicClosure F) X Y Z => S x y z) ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toAlgebraicClosure] at ha' ⊢
  obtain he := congrArg l ha'
  rw [map_sum, retract] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a i), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankGrowth
section
/-! # Polynomial factors in tensor-power rank bounds -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

/-- A polynomial overhead in a uniform tensor-power algorithm disappears
on taking the asymptotic rank. -/
theorem asymptoticRank_le_of_polynomial_power_bound (T : Tensor F X Y Z) (r D : ℕ)
    (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ (n + 1)^D * r^n) :
    asymptoticRank T ≤ r := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hpoly : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ((D : ℝ) / n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_div_mul_add D 1 (-1) zero_ne_one).comp hbase
  have hlim := hpoly.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root T) hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hcast : (tensorRank (Tensor.power T n) : ℝ) ≤ ((n : ℝ) + 1)^D * (r : ℝ)^n := by
    exact_mod_cast h n
  calc
    _ ≤ (((n : ℝ) + 1)^D * (r : ℝ)^n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) hcast (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast (by positivity) hn.ne',
        ← Real.rpow_natCast_mul (by positivity), div_eq_mul_inv]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FiniteExtensionRank
section
/-! # Tensor rank under finite scalar extension

Expand two sites of a decomposition in a fixed basis of the extension.
A linear retraction of the field inclusion contracts the third site.
The dimension cost is constant across tensor powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation Filter
open scoped Topology

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

/-- Kronecker powers commute with entrywise scalar extension. -/
theorem power_scalarExtension (T : Tensor F X Y Z) (n : ℕ) :
    Tensor.power (fun x y z => algebraMap F K (T x y z)) n =
      fun x y z => algebraMap F K (Tensor.power T n x y z) := by
  funext x y z
  simp [Tensor.power]

/-- A finite extension of degree `d` saves at most a factor of `d²` in tensor rank. -/
theorem rankAtMost_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    Tensor.RankAtMost T (r * (Module.finrank F K) ^ 2) := by
  classical
  let d := Module.finrank F K
  let b := Module.finBasis F K
  obtain ⟨P, hP⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F K))
  obtain ⟨A, B, C, hABC⟩ := h
  let a (j : Fin r × Fin d × Fin d) (x : X) := b.repr (A j.1 x) j.2.1
  let a' (j : Fin r × Fin d × Fin d) (y : Y) := b.repr (B j.1 y) j.2.2
  let c (j : Fin r × Fin d × Fin d) (z : Z) := P (b j.2.1 * b j.2.2 * C j.1 z)
  have hterm (i : Fin r) (x : X) (y : Y) (z : Z) :
      P (Tensor.rankOne (A i) (B i) (C i) x y z) =
      ∑ j : Fin d, ∑ k : Fin d, Tensor.rankOne (a (i,j,k)) (a' (i,j,k)) (c (i,j,k)) x y z := by
    unfold Tensor.rankOne
    conv_lhs => rw [← b.sum_repr (A i x), ← b.sum_repr (B i y)]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, a, a', c,
      smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
    rfl
  have heq : T = fun x y z => ∑ j, Tensor.rankOne (a j) (a' j) (c j) x y z := by
    funext x y z
    have he := LinearMap.congr_fun hP (T x y z)
    change P (algebraMap F K (T x y z)) = T x y z at he
    rw [← he, congrFun (congrFun (congrFun hABC x) y) z, map_sum]
    simp only [Fintype.sum_prod_type, hterm]
  rw [heq]
  simpa only [Fintype.card_prod, Fintype.card_fin, sq, d] using
    Tensor.rankAtMost_sum_rankOne a a' c

variable [Fintype X] [Fintype Y]

/-- A constant factor in a tensor-power rank bound disappears under roots. -/
theorem asymptoticRank_le_of_power_bound (T : Tensor F X Y Z) {C r : ℕ}
    (hC : 0 < C) (h : ∀ n : ℕ, tensorRank (Tensor.power T n) ≤ C * r ^ n) :
    asymptoticRank T ≤ r := by
  have hc : Tendsto (fun n : ℕ => (C : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont := Real.continuousAt_const_rpow (a := (C : ℝ)) (b := 0) (by positivity)
    simpa only [Real.rpow_zero, Function.comp_def] using
      hcont.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hlim := hc.mul_const (r : ℝ)
  rw [one_mul] at hlim
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root T) hlim
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  calc
    (tensorRank (Tensor.power T n) : ℝ) ^ ((n : ℝ)⁻¹) ≤
        ((C : ℝ) * (r : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h n) (by positivity)
    _ = (C : ℝ) ^ ((n : ℝ)⁻¹) * r := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn]

/-- Any exact decomposition over a finite extension bounds the asymptotic rank
over the original field. -/
theorem asymptoticRank_le_of_finiteExtension [FiniteDimensional F K] {T : Tensor F X Y Z}
    {r : ℕ} (h : Tensor.RankAtMost (fun x y z => algebraMap F K (T x y z)) r) :
    asymptoticRank T ≤ r := by
  apply asymptoticRank_le_of_power_bound T (C := (Module.finrank F K) ^ 2)
    (pow_pos Module.finrank_pos 2)
  intro n
  have hpow := h.power n
  rw [power_scalarExtension] at hpow
  simpa only [mul_comm] using tensorRank_le_of_rankAtMost (rankAtMost_of_finiteExtension hpow)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PowerRank
section
/-! # Powers of asymptotic tensor rank

Flattening a rectangular array of indices identifies iterated powers with a
single Kronecker power. The rank-root limit along the multiples of a positive
integer then gives the corresponding power of asymptotic rank.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

private def flattenWord {A : Type*} (k n : ℕ) :
    (Fin k → Fin n → A) ≃ (Fin (k * n) → A) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv x := by funext i j; simp
  right_inv x := by funext i; exact congrArg x (finProdFinEquiv.apply_symm_apply i)

/-- Iterated tensor powers have the rank of the power at the product of their indices. -/
theorem tensorRank_power_power (T : Tensor F X Y Z) (n k : ℕ) :
    tensorRank (Tensor.power (Tensor.power T n) k) = tensorRank (Tensor.power T (k * n)) := by
  have heq : Tensor.power (Tensor.power T n) k = Tensor.pullback
      (flattenWord k n) (flattenWord k n) (flattenWord k n) (Tensor.power T (k * n)) := by
    funext x y z
    simp only [Tensor.power, Tensor.pullback]
    rw [← Fintype.prod_prod_type']
    exact finProdFinEquiv.symm.prod_comp
      (fun i : Fin k × Fin n => T (x i.1 i.2) (y i.1 i.2) (z i.1 i.2)) |>.symm
  apply le_antisymm
  · rw [heq]
    exact tensorRank_le_of_rankAtMost ((rankAtMost_tensorRank _).pullback _ _ _)
  · apply tensorRank_le_of_rankAtMost
    have h := (rankAtMost_tensorRank (Tensor.power (Tensor.power T n) k)).pullback
      (flattenWord k n).symm (flattenWord k n).symm (flattenWord k n).symm
    convert h using 1
    funext x y z
    simp [heq, Tensor.pullback]

private theorem tensorRank_power_zero (T : Tensor F X Y Z) :
    tensorRank (Tensor.power T 0) = 1 := by
  apply le_antisymm
  · apply tensorRank_le_of_rankAtMost
    convert Tensor.rankOne_rankAtMost (fun _ => (1 : F)) (fun _ => (1 : F)) (fun _ => (1 : F))
      using 1
    funext x y z
    simp [Tensor.rankOne, Tensor.power]
  · by_contra! h
    have hz := rankAtMost_tensorRank (Tensor.power T 0)
    rw [show tensorRank (Tensor.power T 0) = 0 by omega] at hz
    obtain ⟨_, _, _, hzero⟩ := hz
    have he := congrFun (congrFun (congrFun hzero Fin.elim0) Fin.elim0) Fin.elim0
    simp [Tensor.power] at he

/-- Asymptotic rank is multiplicative on powers, including the zeroth power. -/
theorem asymptoticRank_power (T : Tensor F X Y Z) (n : ℕ) :
    asymptoticRank (Tensor.power T n) = asymptoticRank T ^ n := by
  apply tendsto_nhds_unique (tendsto_tensorRank_power_root _)
  by_cases hn : n = 0
  · subst n
    simp [tensorRank_power_power, tensorRank_power_zero]
  · have hseq : Tendsto (fun k : ℕ => k * n) atTop atTop := by
      apply tendsto_atTop_mono (f := id) _ tendsto_id
      intro k
      exact Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn)
    apply (((tendsto_tensorRank_power_root T).comp hseq).pow n).congr
    intro k
    simp only [Function.comp_apply, tensorRank_power_power, Nat.cast_mul]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    rw [mul_inv_rev]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AlgebraicExtensionRank
section
/-! # Asymptotic rank is invariant under algebraic scalar extension

A decomposition of a fixed power has only finitely many coefficients.
Over an algebraic extension they lie in a finite-dimensional intermediate
field, so the finite-extension estimate applies to that power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

variable [Fintype X] [Fintype Y]

/-- Exact rank does not increase under extension, hence neither does
asymptotic rank. -/
theorem asymptoticRank_map_le (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) ≤ asymptoticRank T := by
  let U := fun x y z => algebraMap F K (T x y z)
  apply le_ciInf
  intro n
  have h := tensorRank_le_of_rankAtMost
    ((rankAtMost_tensorRank (Tensor.power T (n+1))).map (algebraMap F K))
  rw [← power_scalarExtension] at h
  apply (ciInf_le (f := fun k : ℕ => (tensorRank (Tensor.power U (k+1)) : ℝ) ^ ((k+1:ℝ)⁻¹))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ n).trans
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast h

/-- An algebraic extension leaves the asymptotic rank of every finite tensor unchanged. -/
theorem asymptoticRank_map_eq_of_isAlgebraic [Algebra.IsAlgebraic F K] [Finite Z]
    (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) = asymptoticRank T := by
  apply le_antisymm (asymptoticRank_map_le T)
  apply le_ciInf
  intro n
  let U := fun x y z => algebraMap F K (T x y z)
  let r := tensorRank (Tensor.power U (n+1))
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (Tensor.power T (n+1) x y z)) r := by
    rw [← power_scalarExtension]
    exact rankAtMost_tensorRank _
  obtain ⟨S, hS, hfin⟩ := exists_finiteDimensional_rankAtMost h
  have hle := asymptoticRank_le_of_finiteExtension hfin
  rw [asymptoticRank_power] at hle
  have hroot := Real.rpow_le_rpow (pow_nonneg (asymptoticRank_nonneg T) (n+1)) hle
    (inv_nonneg.mpr (Nat.cast_nonneg (n+1)))
  rw [Real.pow_rpow_inv_natCast (asymptoticRank_nonneg _) (Nat.succ_ne_zero n)] at hroot
  simpa only [Nat.cast_add, Nat.cast_one] using hroot

end

end SpectralBooks
end LinearAlgebra
end OAI
end
