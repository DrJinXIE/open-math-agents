-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0088
import OAI.LinearAlgebra.SpectralBooks.TensorRestrictionSpecialize
import OAI.Fused.B0059
import OAI.Fused.B0048
import OAI.Fused.B0049
import Mathlib.Analysis.SpecialFunctions.Log.Base
import OAI.Fused.B0053
import OAI.Fused.B0069
import OAI.Fused.B0040

-- SOURCE OAI.LinearAlgebra.SpectralBooks.TensorRestrictionDescent
section
/-! # Spectral comparisons of ground tensors after any scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [Nonempty I] [Field K] [Field L] [Algebra K L]

/-- Every ground spectral point is monotone for comparisons of ground tensors
proved over any extension field. The finitely many defining equations specialize
to an algebraic closure and then descend, up to a fixed factor, to the ground
field on all powers. -/
theorem spectral_le_of_baseChange
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  obtain ⟨S, hS, hxy⟩ := Raw.exists_finite_restriction_of_mapScalars (X := X) (Y := Y) h
  exact spectral_le_of_finite_baseChange (L := S) φ hxy

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.StretchClassSum
section
/-! # Applying a coefficient sum estimate to a sum of restriction classes

An ordinary sum of classes may initially use any representative of its target.
Transfer the local maps to the diagonal-times-private representative, discard its
zero images, and remove the one-dimensional auxiliary slots. This produces a sum
of actual coefficient tensors in the fixed format of the stretch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

namespace SiteTensor

variable {K : Type*} [Field K] {B C O U : Type} [Fintype B] [Fintype C] [Fintype O] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Realize nonzero summands in the chosen book coordinates, including when the
original restriction used all the auxiliary sites. -/
theorem ClassOrdinarySum.in_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      S = ∑ j, T j ∧
      ∀ j, T j ≠ 0 ∧ ∃ l, ofRaw (Raw.withTrivial O (bookRaw (T j))) ≤ classOfProduct (Z l) := by
  let R := Raw.withTrivial O (bookRaw S)
  let e : (∀ i, R.Leg i) ≃ U × (∀ b, X b) × (∀ c, Y c) :=
    (Raw.withTrivialIndex O (bookRaw S)).trans bookCoordinates
  obtain ⟨N, hN, hNL, t, he, ht⟩ := hs.nonzero_in_format R hA
  let T (j : Fin N) (u : U) (x : ∀ b, X b) (y : ∀ c, Y c) := t j (e.symm (u, x, y))
  have hraw (j : Fin N) : Raw.withTrivial O (bookRaw (T j)) = { R with coeff := t j } := by
    have h : (Raw.withTrivial O (bookRaw (T j))).coeff = t j := by
      funext q
      change t j (e.symm (e q)) = t j q
      exact congrArg (t j) (e.symm_apply_apply q)
    exact congrArg (fun f : (∀ i, R.Leg i) → K => { R with coeff := f }) h
  refine ⟨N, hN, hNL, T, ?_, fun j => ?_⟩
  · funext u x y
    have hx := congrFun he (e.symm (u, x, y))
    change S (e (e.symm (u, x, y))).1 (e (e.symm (u, x, y))).2.1 (e (e.symm (u, x, y))).2.2 = _ at hx
    simpa only [e.apply_symm_apply, Finset.sum_apply, T] using hx
  · refine ⟨fun h => (ht j).1 ?_, ?_⟩
    · funext q
      have hq := congrFun (congrFun (congrFun h (e q).1) (e q).2.1) (e q).2.2
      change t j (e.symm (e q)) = 0 at hq
      change t j q = 0
      simpa only [Equiv.symm_apply_apply] using hq
    · rw [hraw]
      exact (ht j).2

/-- Carry a finite coefficient estimate to any ordinary sum in the nonzero class
monoid. The coefficient functional `p` agrees with `h` on the nonzero classes in
this format. The constant `d` is the coefficient of `log₂ L` in the estimate. -/
theorem ClassOrdinarySum.exists_selected_of_book_format
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum A L Z) (S : Tensor K U (∀ b, X b) (∀ c, Y c))
    (hA : ofRaw (Raw.withTrivial O (bookRaw S)) = classOfProduct A)
    (h : NonzeroProduct.{0} (BookSite B C ⊕ O) K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → h x ≤ h y)
    (p : Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ)
    (hprice : ∀ T t, ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t → p T = h t)
    {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ N : ℕ, 0 < N → ∀ T : Fin N → Tensor K U (∀ b, X b) (∀ c, Y c),
      (∀ j, T j ≠ 0) → S = ∑ j, T j → ∃ j, p S ≤ p (T j) + d * Real.logb 2 N) :
    ∃ l, h A ≤ h (Z l) + d * Real.logb 2 L := by
  obtain ⟨N, hN, hNL, T, hsum, hT⟩ := hs.in_book_format S hA
  obtain ⟨j, hj⟩ := hbound N hN T (fun i => (hT i).1) hsum
  let r := Raw.withTrivial O (bookRaw (T j))
  have hnz : r.coeff ≠ 0 := by
    intro hz
    apply (hT j).1
    funext u x y
    exact congrFun hz ((Raw.withTrivialIndex O (bookRaw (T j))).symm (bookCoordinates.symm (u, x, y)))
  let z : NonzeroProduct.{0} (BookSite B C ⊕ O) K := Additive.ofMul ⟨ofRaw r,
    fun hz => hnz ((ofRaw_eq_zero_iff r).mp hz)⟩
  obtain ⟨l, hl⟩ := (hT j).2
  refine ⟨l, ?_⟩
  rw [hprice S A hA, hprice (T j) z rfl] at hj
  refine hj.trans (add_le_add (hmono (x := z) (y := Z l) hl) (mul_le_mul_of_nonneg_left ?_ hd))
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hN) (by exact_mod_cast hNL)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteWireClasses
section
/-! # Three-site wire classes as partial diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical

private def occupiedLeg {α : Type} {p : Prop} (h : p) : α ≃ (p → α) where
  toFun a _ := a
  invFun f := f h
  left_inv _ := rfl
  right_inv _ := rfl

private def emptyLeg {α : Type} {p : Prop} (h : ¬ p) : Unit ≃ (p → α) where
  toFun _ hp := (h hp).elim
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun hp ↦ (h hp).elim

private def threeLegs {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i ↦ i.elim0)))

variable (F : Type*) [Field F]

private theorem coeff_pair {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]
    (i j : I) (x : ∀ k, MaskLeg {i, j} α k) :
    (Raw.maskDiagonal F {i, j} α).coeff x =
      if x i (by simp) = x j (by simp) then 1 else 0 := by
  classical
  rw [Raw.maskDiagonal_coeff_at (K := F) {i, j} (Finset.mem_insert_self _ _) x]
  congr 1
  apply propext
  constructor
  · intro h
    exact (h j (by simp)).symm
  · intro h k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rfl
    · obtain rfl := Finset.mem_singleton.mp hk
      exact h.symm

/-- The first two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire12 (n : ℕ) :
    ofRaw (ofThree (wire12 F n)) = ofRaw (Raw.maskDiagonal F ({0, 1} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {0, 1}
  let e : ∀ i, (ofThree (wire12 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (occupiedLeg (by decide)) (emptyLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (0 : Fin 3) 1 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire12]
  split_ifs <;> first | rfl | contradiction

/-- The last two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire23 (n : ℕ) :
    ofRaw (ofThree (wire23 F n)) = ofRaw (Raw.maskDiagonal F ({1, 2} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {1, 2}
  let e : ∀ i, (ofThree (wire23 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (emptyLeg (by decide)) (occupiedLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (1 : Fin 3) 2 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire23]
  split_ifs <;> first | rfl | contradiction

/-- The third and first factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire31 (n : ℕ) :
    ofRaw (ofThree (wire31 F n)) = ofRaw (Raw.maskDiagonal F ({2, 0} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {2, 0}
  let e : ∀ i, (ofThree (wire31 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (emptyLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (2 : Fin 3) 0 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire31]
  split_ifs <;> first | rfl | contradiction

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderComparison
section
/-! # Asymptotic rank is bounded by geometric border rank over every field

For a fixed rank bound, tensor powers of the rank locus lie in the span of a
polynomial number of histogram tensors. Each histogram tensor is defined
over the ground field. A polynomial vanishing argument extends power-span
membership to the closure, and linear descent gives the same expansion over
the ground field. The polynomial factor disappears when taking power roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {F X Y Z : Type*} [Field F]

private theorem scalarExtension_rankProfileTensor {n r : ℕ}
    (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    toAlgebraicClosure (rankProfileTensor (F := F) a b c) =
      rankProfileTensor (F := AlgebraicClosure F) a b c := by
  classical
  funext x y z
  simp [toAlgebraicClosure, rankProfileTensor, Tensor.rankOne, rankProfileIndicator,
    apply_ite (algebraMap F (AlgebraicClosure F))]

private theorem scalarExtension_power (T : Tensor F X Y Z) (n : ℕ) :
    toAlgebraicClosure (Tensor.power T n) = Tensor.power (toAlgebraicClosure T) n := by
  funext x y z
  simp [toAlgebraicClosure, Tensor.power]

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Uniform rank bound for powers of a tensor in the geometric rank-`r` closure. -/
theorem tensorRank_power_le_of_geometricBorderRankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (hT : GeometricBorderRankAtMost T r) (n : ℕ) :
    tensorRank (Tensor.power T n) ≤
      (n + 1) ^ (r * Fintype.card X + r * Fintype.card Y + r * Fintype.card Z) * r ^ n := by
  classical
  let W := fun p : TripleRankProfile r n X Y Z => rankProfileTensor (F := F) p.1 p.2.1 p.2.2
  have hW : Tensor.power T n ∈ Submodule.span F (Set.range W) := by
    apply mem_span_of_toAlgebraicClosure_mem_span
    simp only [W, scalarExtension_power, scalarExtension_rankProfileTensor]
    exact power_mem_span_of_closure hT _ (fun _ hS => power_mem_span_rankProfileTensors hS n)
  have hbound := tensorRank_le_of_rankAtMost (rankAtMost_of_mem_span W
    (fun p => rankProfileTensor_rankAtMost p.1 p.2.1 p.2.2) hW)
  simpa only [TripleRankProfile, RankProfile, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_add, Nat.mul_assoc] using hbound

/-- The middle inequality of the paper's rank comparison, including finite ground fields. -/
theorem asymptoticRank_le_geometricBorderRank (T : Tensor F X Y Z) :
    asymptoticRank T ≤ geometricBorderRank T :=
  asymptoticRank_le_of_polynomial_power_bound T (geometricBorderRank T) _
    (tensorRank_power_le_of_geometricBorderRankAtMost (geometricBorderRankAtMost_geometricBorderRank T))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickContractionForward
section
/-! # The forward finite contraction kernel

Only modes `r ≥ j` contribute to the contraction of a field at one with
a field at `X`. Reindexing by `t = r - j` yields the truncation of the
forward power series at degree `N - j` (exclusive).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open LaurentPolynomial Finset
noncomputable section

/-- The contraction at `(1, X)` is the truncated Taylor expansion of the kernel. -/
theorem contractionPolynomial_forward (N i j : ℕ) :
    contractionPolynomial N (false, i) (true, j) =
      ∑ t ∈ range (N - j), C (kernelNumerator i j * forwardKernel (i + j + 1) (t : ℤ)) *
        T (t : ℤ) := by
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    (fun r ↦ annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hj : j ≤ N
    · rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ]
      congr 1
      simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
        ite_true, T_zero, mul_one, Nat.cast_sub hj, ← mul_assoc, ← map_mul, differentiated_kernel]
    · have h₀ : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [show N + 1 - j = 0 by omega, show N - j = 0 by omega, creationCoeff, h₀]

end
end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
