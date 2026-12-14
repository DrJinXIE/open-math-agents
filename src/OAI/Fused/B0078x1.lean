-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
import OAI.Fused.B0051
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
import OAI.Fused.B0049
import OAI.Fused.B0036
import OAI.Fused.B0048
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.TensorSemiring
import OAI.Fused.B0038x0
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import OAI.LinearAlgebra.SpectralBooks.PolynomialOverhead
import OAI.Fused.B0045
import OAI.Fused.B0039
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.Fused.B0053

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SubsetPriceOrdinary
section
/-! # Ordinary sums priced by the diagonal of their support

Adjoining trivial slots preserves tensor products. A direct sum formed only
on the occupied sites restricts from the ambient direct sum. The induced
multiplicative evaluation is therefore subadditive. The polynomially many
multinomial profiles in high powers turn this subadditivity into the sharp
logarithmic cost involving the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators NNReal

namespace SiteTensor

universe v
variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

/-- Append scalar slots to each representative of a tensor class. -/
def withTrivialHom (O : Type*) [Fintype O] :
    TensorClass.{v} S K →* TensorClass.{v} (S ⊕ O) K where
  toFun := Quotient.map (Raw.withTrivial O) (fun _ _ h =>
    ⟨Raw.withTrivial_restricts O h.1, Raw.withTrivial_restricts O h.2⟩)
  map_one' := ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O x y)

theorem withTrivialHom_mono : Monotone (withTrivialHom (S := S) (K := K) O) := by
  intro X Y
  exact Quotient.inductionOn₂ X Y (fun _ _ => Raw.withTrivial_restricts O)

theorem withTrivialHom_add_le (X Y : TensorClass.{v} S K) :
    withTrivialHom O (X + Y) ≤ withTrivialHom O X + withTrivialHom O Y :=
  Quotient.inductionOn₂ X Y (Raw.withTrivial_add_restricts O)

@[simp] theorem withTrivialHom_zero :
    withTrivialHom O (0 : TensorClass.{v} S K) = 0 :=
  (ofRaw_eq_zero_iff _).mpr rfl

/-- The natural number in the smaller semiring becomes the corresponding
diagonal on the occupied sites in the ambient semiring. -/
theorem withTrivialHom_natCast (n : ℕ) :
    withTrivialHom O (n : TensorClass.{0} S K) = supportDiagonalHom S O K n := by
  rw [← ofRaw_diagonal_fin_eq_natCast S K n]
  rfl

section Field
variable {F : Type*} [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) F → _ → Prop))
variable {A : S → Type} [∀ s, Fintype (A s)]

/-- Equation `price-ordinary` for an ambient point on `S ⊔ O` evaluated on
tensors supported on `S`. The coefficient of `log₂ |J|` is the same price
evaluated at the binary diagonal supported on `S`. -/
theorem subset_ordinary_sum_logb_le {J : Type*} [Fintype J] (T : J → (∀ s, A s) → F)
    (hsum : ∑ j, T j ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    let H := fun X : TensorClass.{0} (S ⊕ O) F => c * Real.logb 2 (φ.val X)
    ∃ j, T j ≠ 0 ∧ H (withTrivialHom O (ofCoeffs (∑ k, T k))) ≤
      H (withTrivialHom O (ofCoeffs (T j))) +
        H (ofRaw (Raw.supportDiagonal S O F (Fin 2))) * Real.logb 2 (Fintype.card J) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl _ => simp at hsum
  | inr _ =>
    let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
    have hmono : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
    have hadd (x y : TensorClass.{0} S F) : v (x + y) ≤ v x + v y := by
      change φ.val (withTrivialHom O (x + y)) ≤ _
      exact (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _)
    have hnat {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S F) ≤ v b := by
      change φ.val (withTrivialHom O _) ≤ φ.val (withTrivialHom O _)
      rw [withTrivialHom_natCast, withTrivialHom_natCast]
      exact φ.2.2.2.2.2 _ _ (supportDiagonalHom_mono S O F h)
    have hpos : 0 < v (ofCoeffs (∑ j, T j)) := by
      have h := hmono (show (1 : TensorClass.{0} S F) ≤ ofCoeffs (∑ j, T j) from
        ofRaw_le_iff.mpr (Crossing.unit_restricts_of_nonzero hsum))
      exact zero_lt_one.trans_le ((map_one v) ▸ h)
    have hs := hmono (ordinary_sum_le T)
    obtain ⟨j, hj, hbound⟩ := subadditiveSpectral_exists_logb_summand v
      (spectral_natCast_logb_nonneg v hnat 2 (by norm_num)) hadd
      (fun n hn => (spectral_natCast_eq_rpow v hnat n hn).le) (fun k => ofCoeffs (T k)) (hpos.trans_le hs)
    have hbj := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hpos) (by exact_mod_cast hs)).trans hbound
    have hdiag : v ((2 : ℕ) : TensorClass S F) = φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2))) :=
      congrArg φ.val (withTrivialHom_natCast (S := S) (O := O) (K := F) 2)
    rw [hdiag] at hbj
    refine ⟨j, ?_, ?_⟩
    · intro hz
      rw [hz, ofCoeffs_zero] at hj
      have hv0 : v 0 = 0 := (congrArg φ.val withTrivialHom_zero).trans φ.2.1
      simp [hv0] at hj
    · exact (mul_le_mul_of_nonneg_left hbj hc).trans_eq (by rw [mul_add, ← mul_assoc]; rfl)

/-- A zero price for the binary support diagonal forces the price of every
tensor on the support to vanish, since each tensor is bounded by a finite
diagonal. -/
theorem subset_log_price_eq_zero_of_diagonal
    (hδ : Real.logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2)))) = 0)
    (X : TensorClass.{0} S F) :
    Real.logb 2 (φ.val (withTrivialHom O X)) = 0 := by
  by_cases hx : X = 0
  · simp [hx, φ.property.1]
  obtain ⟨n, hn⟩ := exists_le_natCast X
  have hn' : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    exact hx (le_antisymm (by simpa [h0] using hn) (zero_le_tensor _))
  have hlow := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) (one_le_of_ne_zero hx))
  simp only [map_one, φ.property.2.1] at hlow
  have hhi := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) hn)
  rw [withTrivialHom_natCast] at hhi
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast zero_lt_one.trans_le hlow) (by exact_mod_cast hhi)
  have hd := supportDiagonal_log_price S O F φ hn'
  rw [hδ, zero_mul] at hd
  exact le_antisymm (hlog.trans_eq hd) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hlow))

end Field
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SubsetNormalizedPoint
section
/-!
# The spectral point on a noncollapsed subset of sites

For an ambient spectral point, extending tensors on the occupied sites by
scalar slots gives a multiplicative evaluation. The reciprocal power of its
binary diagonal exponent is a normalized spectral point on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open Real
open scoped NNReal
noncomputable section

variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))

/-- The binary diagonal price on the occupied sites in units of the ambient price. -/
def subsetDiagonalExponent : ℝ := logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))))

/-- Normalizing an ambient point on the sites `S` gives a spectral point
on the tensor semiring of `S`. -/
def normalizedSubsetPoint (hp : 0 < subsetDiagonalExponent φ) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S K → _ → Prop) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
  have hm : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
  have hn {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S K) ≤ v b := by
    apply hm
    rw [← ofRaw_diagonal_fin_eq_natCast S K a, ← ofRaw_diagonal_fin_eq_natCast S K b]
    exact Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h)
  have hdiag : logb 2 (v 2) = subsetDiagonalExponent φ := congrArg (fun z => logb 2 (φ.val z))
    (withTrivialHom_natCast (S := S) (O := O) (K := K) 2)
  let F : TensorClass.{0} S K →+* ℝ≥0 := normalizeSpectralHom v hp (fun n hn' => by
    rw [← hdiag]; exact spectral_natCast_eq_rpow v hn n hn')
    ((congrArg φ.val withTrivialHom_zero).trans φ.2.1)
    (fun x y => (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _))
    (fun x y => hm (by simpa only [add_zero] using add_mono (le_refl x) (zero_le_tensor y)))
  exact ⟨F, map_zero F, map_one F, map_add F, map_mul F, fun _ _ h =>
    NNReal.rpow_le_rpow (hm h) (inv_nonneg.mpr hp.le)⟩

theorem normalizedSubsetPoint_apply (hp : 0 < subsetDiagonalExponent φ) (X : TensorClass.{0} S K) :
    (normalizedSubsetPoint φ hp).val X =
      φ.val (withTrivialHom O X) ^ (subsetDiagonalExponent φ)⁻¹ := rfl

/-- The ambient price pulled back to `S` is the price of the binary diagonal
on `S` times the logarithm of the normalized subset point. -/
theorem normalizedSubsetPoint_price (hp : 0 < subsetDiagonalExponent φ)
    (X : TensorClass.{0} S K) (c : ℝ) :
    c * logb 2 (φ.val (withTrivialHom O X)) =
      (c * subsetDiagonalExponent φ) * logb 2 ((normalizedSubsetPoint φ hp).val X) := by
  rw [normalizedSubsetPoint_apply, NNReal.coe_rpow]
  by_cases hz : φ.val (withTrivialHom O X) = 0
  · simp [hz, Real.zero_rpow (inv_ne_zero hp.ne')]
  have hpos : 0 < (φ.val (withTrivialHom O X) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hz)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
  field_simp

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SitePriceEval.StretchPriceModel
section
/-!
# Spectral prices on the common site and its two private site families
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

namespace SitePriceEval

open SiteTensor

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C) K → _ → _))

/-- Evaluate the scaled log of a normalized point on each individual-site tensor. -/
def ofSpectralPoint (c : ℝ) (hc : 0 ≤ c) : SitePriceEval K B C where
  value T := rawLogPrice φ c (bookRaw T)
  mono h := rawLogPrice_mono φ hc ((bookRaw_restricts_iff _ _).mpr h)

variable {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
  [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)]
  [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]

/-- Product coordinates at the common and private sites describe the raw tensor
product after reindexing the basis separately at each site. -/
theorem bookRaw_splitProduct
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    ofRaw (bookRaw (splitProduct T S)) = ofRaw ((bookRaw T).mul (bookRaw S)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (splitProduct T S)).Leg i ≃ ((bookRaw T).mul (bookRaw S)).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  exact Raw.reindex_equivalent e (fun _ => rfl)

/-- A normalized point's logarithmic price adds on nonzero book products. -/
theorem ofSpectralPoint_binaryProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).BinaryProductAdditive := by
  intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
  change rawLogPrice φ c (bookRaw (splitProduct T S)) = _
  calc
    _ = rawLogPrice φ c ((bookRaw T).mul (bookRaw S)) :=
      congrArg (fun x => c * Real.logb 2 (φ.val x : ℝ)) (bookRaw_splitProduct T S)
    _ = _ := rawLogPrice_mul φ c _ _ ((bookRaw_coeff_ne_zero_iff _).mpr hT)
      ((bookRaw_coeff_ne_zero_iff _).mpr hS)

/-- In particular the price of a product word is the sum of the letter prices. -/
theorem ofSpectralPoint_wordProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSpectralPoint_binaryProductAdditive φ c hc)

/-- The finite ordinary-sum estimate extends to a zero total or zero summands. -/
theorem ofSpectralPoint_ordinarySumBound (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).OrdinarySumBound c := by
  intro L U X Y _ _ _ _ _ T
  let S : Tensor K U (∀ b, X b) (∀ i, Y i) := fun u x y => ∑ l, T l u x y
  let t : L → (∀ i, bookLeg U X Y i) → K := fun l => (bookRaw (T l)).coeff
  have he : (bookRaw S).coeff = ∑ l, t l := by
    funext a
    change (∑ l, t l a) = (∑ l, t l) a
    exact (Finset.sum_apply a Finset.univ t).symm
  change ∃ i, rawLogPrice φ c (bookRaw S) ≤ rawLogPrice φ c (bookRaw (T i)) + _
  by_cases hS : (bookRaw S).coeff = 0
  · refine ⟨Classical.arbitrary L, ?_⟩
    rw [rawLogPrice_zero φ c _ hS]
    apply add_nonneg (rawLogPrice_nonneg φ hc _) (mul_nonneg hc _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  · have ht : ∑ l, t l ≠ 0 := he ▸ hS
    obtain ⟨i, _, hi⟩ := ordinary_sum_logb_le φ t ht hc
    refine ⟨i, ?_⟩
    change c * Real.logb 2 (coeffValue φ (bookRaw S).coeff) ≤ _
    rw [he]
    exact hi

/-- On a submonoid of tensor classes dominating the scalar unit, this coordinate
evaluation agrees with the scaled additive price of the same class. -/
theorem ofSpectralPoint_agrees (c : ℝ) (hc : 0 ≤ c)
    {P : Submonoid (TensorClass.{0} (BookSite B C) K)} (hu : ∀ t : P, 1 ≤ t.val)
    (T : Tensor K U (∀ b, X b) (∀ i, Y i)) (hT : ofRaw (bookRaw T) ∈ P) :
    (ofSpectralPoint φ c hc).value T =
      (c • spectralLogHom hu φ) (Additive.ofMul (⟨ofRaw (bookRaw T), hT⟩ : P)) := rfl

end SitePriceEval

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchSupportedPrice
section
/-!
# Prices in the presence of auxiliary sites

The point lives on the full ambient tensor semiring. Book tensors have scalar
coordinates at the auxiliary sites. Their ordinary-sum coefficient is the
price of the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

section

open SiteTensor

/-- Adding scalar slots preserves nonvanishing of the coefficient tensor. -/
theorem SiteTensor.Raw.withTrivial_coeff_ne_zero_iff {I K : Type*} [Zero K] (O : Type*)
    (T : Raw I K) : (Raw.withTrivial O T).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T).symm x)
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T) x)

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C ⊕ O) K → _ → _))

/-- Coordinate evaluation of an ambient price on tensors supported on the book sites. -/
def ofSupportedSpectralPoint (c : ℝ) (hc : 0 ≤ c) : SitePriceEval K B C where
  value T := rawLogPrice φ c (Raw.withTrivial O (bookRaw T))
  mono h := rawLogPrice_mono φ hc (Raw.withTrivial_restricts O ((bookRaw_restricts_iff _ _).mpr h))

/-- The tensor product is computed in the entire ambient site set. -/
theorem ofSupportedSpectralPoint_binaryProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).BinaryProductAdditive := by
  intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
  have he := congrArg (withTrivialHom O) (bookRaw_splitProduct T S)
  have hl := ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O (bookRaw T) (bookRaw S))
  change rawLogPrice φ c (Raw.withTrivial O (bookRaw (splitProduct T S))) = _
  calc
    _ = rawLogPrice φ c ((Raw.withTrivial O (bookRaw T)).mul (Raw.withTrivial O (bookRaw S))) :=
      congrArg (fun x => c * Real.logb 2 (φ.val x : ℝ)) (he.trans hl)
    _ = _ := rawLogPrice_mul φ c _ _
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hT))
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hS))

/-- Additivity on arbitrary products of letters with one-dimensional outside slots. -/
theorem ofSupportedSpectralPoint_wordProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSupportedSpectralPoint_binaryProductAdditive φ c hc)

/-- Ordinary sums of tensors supported on the book use the supported binary
diagonal as their logarithmic coefficient. -/
theorem ofSupportedSpectralPoint_ordinarySumBound (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).OrdinarySumBound
      (rawLogPrice φ c (Raw.supportDiagonal (BookSite B C) O K (Fin 2))) := by
  intro L U X Y _ _ _ _ _ T
  let S : Tensor K U (∀ b, X b) (∀ i, Y i) := fun u x y => ∑ l, T l u x y
  let t : L → (∀ i, bookLeg U X Y i) → K := fun l => (bookRaw (T l)).coeff
  have he : (bookRaw S).coeff = ∑ l, t l := by
    funext a
    exact (Finset.sum_apply a Finset.univ t).symm
  change ∃ i, rawLogPrice φ c (Raw.withTrivial O (bookRaw S)) ≤
    rawLogPrice φ c (Raw.withTrivial O (bookRaw (T i))) + _
  by_cases hS : (bookRaw S).coeff = 0
  · refine ⟨Classical.arbitrary L, ?_⟩
    have hz : (Raw.withTrivial O (bookRaw S)).coeff = 0 :=
      not_iff_not.mp (Raw.withTrivial_coeff_ne_zero_iff O _) |>.mpr hS
    rw [rawLogPrice_zero φ c _ hz]
    apply add_nonneg (rawLogPrice_nonneg φ hc _) (mul_nonneg (rawLogPrice_nonneg φ hc _) _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  · have ht : ∑ l, t l ≠ 0 := he ▸ hS
    obtain ⟨i, _, hi⟩ := subset_ordinary_sum_logb_le φ t ht hc
    refine ⟨i, ?_⟩
    change c * Real.logb 2 (φ.val (withTrivialHom O (ofCoeffs (bookRaw S).coeff)) : ℝ) ≤ _
    rw [he]
    exact hi

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookDiagonalRaw
section
/-! # Identifying the common book diagonal with the full diagonal on its sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical
open MatrixMultiplication.Foundation

section

open PermutationStretch SiteTensor

variable {K : Type*} [Field K]

/-- The center supplies a reference label for equality at every other site, so
the common book diagonal is equivalent to the standard full diagonal. -/
theorem bookRaw_diagAll_equivalent {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    (bookRaw (diagAll (K := K) B C W)).Equivalent (Raw.diagonal (BookSite B C) K W) := by
  let e : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i ≃ W
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  apply Raw.reindex_equivalent e
  intro (x : ∀ i, bookLeg W (fun _ : B => W) (fun _ : C => W) i)
  refine Eq.trans ?_ (Raw.diagonal_coeff_at (K := K) (Sum.inl () : BookSite B C)
    (fun i => e i (x i))).symm
  obtain ⟨⟨u, l, r⟩, rfl⟩ := bookCoordinates.symm.surjective x
  let a := bookCoordinates.symm (u, l, r)
  have h : (∀ i : BookSite B C, e i (a i) = e (.inl ()) (a (.inl ()))) ↔
      (∀ b, l b = u) ∧ (∀ c, r c = u) := by
    constructor
    · exact fun h => ⟨fun b => h (.inr (.inl b)), fun c => h (.inr (.inr c))⟩
    · rintro ⟨hb, hc⟩ (⟨⟩ | b | c)
      · rfl
      · exact hb b
      · exact hc c
  have hb : (bookRaw (diagAll (K := K) B C W)).coeff a =
      diagonalCoeff u l * diagonalCoeff u r := rfl
  dsimp only [a] at hb h
  rw [hb]
  simp only [h, diagonalCoeff, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> rfl

/-- The two descriptions therefore define the same tensor-semiring class. -/
theorem ofRaw_bookRaw_diagAll {B C W : Type} [Fintype B] [Fintype C] [Fintype W] :
    ofRaw (bookRaw (diagAll (K := K) B C W)) = ofRaw (Raw.diagonal (BookSite B C) K W) :=
  ofRaw_eq_iff.mpr bookRaw_diagAll_equivalent

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroupedPower
section
/-! # Tensor powers in a fixed coordinate representation

Grouping the `n` copies of each local leg identifies a coordinate tensor
power with the `n`th power in the tensor semiring of finite-site tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]

/-- Group the `n` coordinates of each site into one local leg. -/
def groupedPower (n : ℕ) (T : (∀ i, A i) → K) (x : ∀ i, Fin n → A i) : K :=
  coordinatePower n T (fun j i ↦ x i j)

/-- The value of the grouped tensor power in the tensor semiring. -/
theorem ofRaw_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    ofRaw (I := I) (K := K) ⟨fun i ↦ Fin n → A i, fun _ ↦ inferInstance, groupedPower n T⟩ =
      ofRaw (⟨A, inferInstance, T⟩ : Raw I K) ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ Equiv.equivPUnit (Fin 0 → A i))
    intro x
    change ∏ j : Fin 0, T (fun i ↦ x i j) = 1
    simp
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A i)).symm)
    intro x
    exact Fin.prod_univ_succ (fun j ↦ T (fun i ↦ x i j))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpanValue
section
/-! # Spectral evaluation on finite linear spans and tensor powers

A scalar coefficient can be absorbed at one site. Thus a linear combination
has spectral value at most the sum of the spectral values of its generators,
independently of the field coefficients. Powers evaluate multiplicatively.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

open scoped NNReal

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem coeffValue_smul_le (c : K) (T : (∀ i, A i) → K) :
    coeffValue φ (c • T) ≤ coeffValue φ T :=
  φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (scalar_mul_restricts c T))

/-- The number of generators controls the spectral cost of any point in their span. -/
theorem coeffValue_span_le {J : Type*} [Fintype J] (U : J → (∀ i, A i) → K)
    {T : (∀ i, A i) → K} (hT : T ∈ Submodule.span K (Set.range U))
    {B : ℝ≥0} (hB : ∀ j, coeffValue φ (U j) ≤ B) :
    coeffValue φ T ≤ Fintype.card J * B := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hT
  calc
    _ ≤ ∑ j, coeffValue φ (c j • U j) := ordinary_sum_value_le φ _
    _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ ↦ (coeffValue_smul_le φ _ _).trans (hB j)
    _ = _ := by simp

/-- Grouped powers evaluate as powers at every point of the tensor spectrum. -/
theorem coeffValue_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    coeffValue φ (groupedPower n T) = coeffValue φ T ^ n := by
  change normalizedSpectrum.toRingHom φ (ofRaw _) = normalizedSpectrum.toRingHom φ (ofRaw _) ^ n
  rw [ofRaw_groupedPower, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RestrictionProfiles
section
/-! # Matrix-entry histograms in a power of a restriction

In the `n`th grouped power each local matrix entry appears with an exponent
between `0` and `n`. Grouping by all these exponents simultaneously expresses
the power as a linear combination of restrictions by zero-one matrices.
These matrices and the source tensor are defined over the ground field even
when the original restriction matrices have extension-field entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

noncomputable section

variable {I K E : Type*} [Fintype I] [Field K] [Field E]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- One multiplicity for each matrix entry at each site. -/
abbrev RestrictionProfile (A B : I → Type*) (n : ℕ) := (Σ i, B i × A i) → Fin (n + 1)

private def localHistogram {n : ℕ} {V : Type*} (w : Fin n → V) (v : V) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (w · = v)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (w · = v))⟩

private theorem prod_histogram {V : Type*} [Fintype V] {n : ℕ} (w : Fin n → V) (f : V → E) :
    ∏ v, f v ^ (localHistogram w v : ℕ) = ∏ j, f (w j) := by
  simpa only [localHistogram, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w f

private def profileMatrix (n : ℕ) (p : RestrictionProfile A B n) (i : I)
    (b : Fin n → B i) (a : Fin n → A i) : K :=
  if (localHistogram fun j ↦ (b j, a j)) = fun v ↦ p ⟨i, v⟩ then 1 else 0

/-- A ground tensor obtained by restricting `S^n` with local histogram indicators. -/
def profileRestriction (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n)
    (b : ∀ i, Fin n → B i) : K :=
  ∑ a, groupedPower n S a * ∏ i, profileMatrix n p i (b i) (a i)

theorem profileRestriction_restricts (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n) :
    Crossing.IsRestriction (profileRestriction n S p) (groupedPower n S) :=
  ⟨profileMatrix n p, fun _ ↦ rfl⟩

omit [∀ i, Fintype (B i)] in
/-- A power of a restriction multiplies the corresponding local matrix entries
across the copies of each leg. -/
private theorem groupedPower_restrict_eq (n : ℕ) (S : (∀ i, A i) → E)
    (T : (∀ i, B i) → E) (M : ∀ i, B i → A i → E)
    (h : ∀ b, T b = ∑ a, S a * ∏ i, M i (b i) (a i)) (b : ∀ i, Fin n → B i) :
    groupedPower n T b = ∑ a, groupedPower n S a * ∏ i, ∏ j, M i (b i j) (a i j) := by
  unfold groupedPower coordinatePower
  simp_rw [h, Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) i ↦ A i))
  intro a
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ M i (b i j) (a j i))]
  rfl

/-- A family independent of the extension and restriction matrices spans all
`n`th powers of restrictions over the extension. -/
theorem groupedPower_mem_span_profileRestrictions [Algebra K E] (n : ℕ)
    (S : (∀ i, A i) → K) {T : (∀ i, B i) → E}
    (h : Crossing.IsRestriction T (fun a ↦ algebraMap K E (S a))) :
    groupedPower n T ∈ Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
      fun x ↦ algebraMap K E (profileRestriction n S p x))) := by
  classical
  obtain ⟨M, hM⟩ := h
  let w (p : RestrictionProfile A B n) := ∏ i, ∏ v : B i × A i, M i v.1 v.2 ^ (p ⟨i, v⟩ : ℕ)
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨w, ?_⟩
  ext b
  rw [groupedPower_restrict_eq n _ T M hM b]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profileRestriction,
    map_sum, map_mul, map_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let p₀ : RestrictionProfile A B n := fun ⟨i,v⟩ ↦ localHistogram (fun j ↦ (b i j, a i j)) v
  have hind (p : RestrictionProfile A B n) :
      (∏ i, algebraMap K E (profileMatrix n p i (b i) (a i))) = if p = p₀ then 1 else 0 := by
    simp only [profileMatrix, apply_ite, map_one, map_zero, Fintype.prod_boole]
    have heq : (∀ i, (localHistogram fun j ↦ (b i j, a i j)) = fun v ↦ p ⟨i, v⟩) ↔ p = p₀ := by
      constructor
      · intro h
        funext ⟨i,v⟩
        exact (congrFun (h i) v).symm
      · rintro rfl i
        rfl
    simp only [heq]
    split <;> simp_all
  simp only [hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hw : w p₀ = ∏ i, ∏ j, M i (b i j) (a i j) :=
    Finset.prod_congr rfl (fun i _ ↦ prod_histogram (fun j ↦ (b i j, a i j)) (fun v ↦ M i v.1 v.2))
  simp only [hw, groupedPower, coordinatePower, map_prod, mul_comm]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeometricRestriction
section
/-! # Ground-field spectral values respect geometric border restriction

In a tensor power of fixed format the matrix-entry profiles give polynomially
many restrictions defined over the ground field. Their linear span contains
the powers of all restrictions over the extension field and consequently
of their Zariski closure. Descending span membership and taking powers
bounds the value at each individual spectral point of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

universe v

variable {I K E : Type*} [Fintype I] [Nonempty I] [Field K] [Field E] [Algebra K E]
    {A B : I → Type v} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [Nonempty I] in
/-- The power of a geometric degeneration of `S` belongs to the ground-field
span of the profile restrictions in every degree. -/
theorem groupedPower_mem_span_of_geometric_restriction (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) (n : ℕ) :
    groupedPower n T ∈ Submodule.span K (Set.range (profileRestriction (B := B) n S)) := by
  classical
  apply mem_span_of_map_mem_span (E := E)
  let U := Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
    fun x ↦ algebraMap K E (profileRestriction n S p x)))
  let f (b : ∀ i, Fin n → B i) : MvPolynomial (∀ i, B i) E := ∏ j, MvPolynomial.X (fun i ↦ b i j)
  have hmap : Set.MapsTo (fun Y w ↦ MvPolynomial.eval Y (f w))
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))} (U : Set _) := by
    intro Y hY
    have heval : (fun w ↦ MvPolynomial.eval Y (f w)) = groupedPower n Y := by
      funext w
      simp [f, groupedPower, coordinatePower]
    change (fun w ↦ MvPolynomial.eval Y (f w)) ∈ U
    rw [heval]
    exact groupedPower_mem_span_profileRestrictions n S hY
  have hh := mapsTo_affineZariskiClosure_of_polynomial f hmap hTS
  simpa [affineZariskiClosure_submodule, groupedPower, coordinatePower, f, U] using hh

/-- If a tensor belongs after scalar extension to the Zariski closure of the
sitewise linear restrictions of another tensor, its value at every spectral
point of the ground field is bounded by the value of the source. -/
theorem coeffValue_le_of_geometric_restriction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) :
    coeffValue φ T ≤ coeffValue φ S := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (Σ i, B i × A i))
  intro n _
  have hb (p : RestrictionProfile A B n) :
      coeffValue φ (profileRestriction n S p) ≤ coeffValue φ S ^ n := by
    rw [← coeffValue_groupedPower φ n S]
    exact φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (profileRestriction_restricts n S p))
  have ht := coeffValue_span_le φ (profileRestriction n S)
    (groupedPower_mem_span_of_geometric_restriction T S hTS n) hb
  simpa [RestrictionProfile, coeffValue_groupedPower] using ht

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralSublevels
section
/-! # Zariski closed sublevels of finite-site spectral values

For finitely many sites in a fixed format, the degree-`n` powers of points
of a set lie in the span of a polynomial number of powers of its members.
The span includes the powers of all points in its Zariski closure. Taking
`n`th roots eliminates the polynomial factor in the spectral evaluation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- A fixed-format spectral value bound on a set persists on its Zariski
closure. This holds for the points of the actual restriction-class semiring. -/
theorem coeffValue_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) {b : ℝ≥0} (hb : ∀ Y ∈ S, coeffValue φ Y ≤ b) :
    coeffValue φ T ≤ b := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (∀ i, A i))
  intro n _
  obtain ⟨s, hs, hcard, hspan⟩ := exists_finset_coordinatePower_span n S
  have hmem := coordinatePower_mem_span_of_closure hT n
  rw [← hspan] at hmem
  let U (y : s) := groupedPower n y.val
  let regroup : ((Fin n → ∀ i, A i) → K) →ₗ[K] ((∀ i, Fin n → A i) → K) :=
    { toFun := fun f x ↦ f (fun j i ↦ x i j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span K (coordinatePower n '' (s : Set _)) ≤
      (Submodule.span K (Set.range U)).comap regroup := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  have hgroup : groupedPower n T ∈ Submodule.span K (Set.range U) := hle hmem
  calc
    _ = coeffValue φ (groupedPower n T) := (coeffValue_groupedPower φ n T).symm
    _ ≤ (s.card : ℝ≥0) * b ^ n := by
      have hv (y : s) : coeffValue φ (U y) ≤ b ^ n := by
        rw [show U y = groupedPower n y.val from rfl, coeffValue_groupedPower]
        exact pow_le_pow_left' (hb y (hs y.property)) _
      simpa only [Fintype.card_coe] using coeffValue_span_le φ U hgroup hv
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Closedness of the value sublevel itself. -/
theorem affineZariskiClosure_coeffValue_sublevel (b : ℝ≥0) :
    affineZariskiClosure {T : (∀ i, A i) → K | coeffValue φ T ≤ b} =
      {T | coeffValue φ T ≤ b} :=
  Set.Subset.antisymm (fun _ hT ↦ coeffValue_le_of_mem_closure φ hT (fun _ h ↦ h))
    (subset_affineZariskiClosure _)

/-- Closure of scaled base-two log-price sublevels at nonzero tensors,
including the collapsed price of scale zero. -/
theorem logPrice_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) (hne : T ≠ 0) {c b : ℝ} (hc : 0 ≤ c)
    (hb : ∀ Y ∈ S, Y ≠ 0 → c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b) :
    c * Real.logb 2 (coeffValue φ T : ℝ) ≤ b := by
  have hpos {Y : (∀ i, A i) → K} (hY : Y ≠ 0) : 0 < (coeffValue φ Y : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (coeffValue_one_le φ hY)
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul] at hb ⊢
    by_contra! h
    have hz : coeffValue φ T ≤ 0 := coeffValue_le_of_mem_closure φ hT (by
      intro Y hY
      by_cases h0 : Y = 0
      · simp [h0]
      · exact False.elim (h.not_ge (hb Y hY h0)))
    exact (not_lt_of_ge hz) (zero_lt_one.trans_le (coeffValue_one_le φ hne))
  · let B : ℝ≥0 := ⟨(2 : ℝ) ^ (b / c), Real.rpow_nonneg (by norm_num) _⟩
    have bound (Y : (∀ i, A i) → K) (hY : Y ≠ 0) :
        c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b ↔ coeffValue φ Y ≤ B := by
      rw [mul_comm, ← le_div_iff₀ hc, Real.logb_le_iff_le_rpow (by norm_num) (hpos hY)]
      rfl
    apply (bound T hne).mpr (coeffValue_le_of_mem_closure φ hT ?_)
    intro Y hY
    by_cases h0 : Y = 0
    · simp [h0]
    · exact (bound Y h0).mp (hb Y hY h0)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAPDegeneration
section
/-! # Specializing the wire triangle to arithmetic-progression support

The square `(i - 2j + k)²` splits into three integer weights, each depending
only on the two edge labels at one site. The local Laurent weights give a
polynomial path on the support of the triangle tensor. Its value at zero
retains exactly the arithmetic progressions, in every characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

open scoped Classical

/-- For a sum of coordinate basis tensors, locally additive integer weights
with nonnegative total on each term specialize to the terms of total weight zero. -/
theorem basisTensor_zeroWeight_mem_closure (K : Type*) [Field K] [Infinite K]
    {I J : Type*} [Fintype I] [Fintype J] {A : I → Type*} [∀ i, Fintype (A i)]
    (a : J → ∀ i, A i) (w : ∀ i, A i → ℤ) (hw : ∀ j, 0 ≤ ∑ i, w i (a j i)) :
    (fun x ↦ ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
  classical
  let e (j : J) : ℤ := ∑ i, w i (a j i)
  let P (x : ∀ i, A i) : K[X] := ∑ j, if x = a j then X ^ (e j).toNat else 0
  have ht (t : K) (ht : t ≠ 0) : (fun x ↦ (P x).eval t) ∈
      {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
    apply (Crossing.restriction_basisTensor_iff _ _).mpr
    refine ⟨fun i b c ↦ if b = c then t ^ w i c else 0, fun x ↦ ?_⟩
    simp only [P, Polynomial.eval_finsetSum, Fintype.prod_ite_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x = a j
    · subst x
      simp only [ite_true, eval_X_pow, ← zpow_natCast, e, Int.toNat_of_nonneg (hw j)]
      rw [ite_eq_left_of_eq_true _ _ (propext ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩)]
      exact Finset.induction_on (motive := fun s ↦ t ^ (∑ i ∈ s, w i (a j i)) =
        ∏ i ∈ s, t ^ w i (a j i)) Finset.univ (by simp) (fun i s hi ih ↦ by
          simp [hi, zpow_add₀ ht, ih])
    · simp [h, ← funext_iff]
  have hzero (x : ∀ i, A i) : (P x).eval 0 =
      ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0 := by
    simp only [P, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x = a j
    · by_cases he : e j = 0
      · have he' : ∑ i, w i (a j i) = 0 := he
        simp [hx, he, he']
      · have hpos : (e j).toNat ≠ 0 := by have hh := hw j; change 0 ≤ e j at hh; omega
        simp [hx, zero_pow hpos, ← show e j = ∑ i, w i (a j i) from rfl, he]
    · simp [hx]
  rw [← funext hzero]
  exact polynomialCurve_zero_mem_affineZariskiClosure P ht

/-- The three weights sum to a square on every term of the triangle tensor. -/
private def triangleAPWeight (q : ℕ) : Fin 3 → Fin q × Fin q → ℤ :=
  ![fun x ↦ ((x.1.val : ℤ) - 2 * x.2.val) ^ 2,
    fun x ↦ (x.2.val : ℤ) ^ 2 - 4 * x.1.val * x.2.val,
    fun x ↦ 2 * (x.1.val : ℤ) * x.2.val]

private theorem triangleAPWeight_sum {q : ℕ} (s : Fin q × Fin q × Fin q) :
    ∑ i, triangleAPWeight q i (triangleWireTerm q s i) =
      ((s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val) ^ 2 := by
  rw [Fin.sum_univ_three]
  change ((s.1.val : ℤ) - 2 * s.2.1.val) ^ 2 +
    ((s.2.2.val : ℤ) ^ 2 - 4 * s.2.1.val * s.2.2.val) +
    2 * (s.2.2.val : ℤ) * s.1.val = _
  ring

/-- The AP tensor belongs to the restriction closure of the wire triangle. -/
theorem triangleAPTensor_mem_restrictionClosure (K : Type*) [Field K] [Infinite K] (q : ℕ) :
    triangleAPTensor K q ∈ affineZariskiClosure {Y | Crossing.IsRestriction Y
      (Crossing.basisTensor (F := K) (triangleWireTerm q))} := by
  have h := basisTensor_zeroWeight_mem_closure K (triangleWireTerm q) (triangleAPWeight q)
    (fun j ↦ triangleAPWeight_sum j ▸ sq_nonneg _)
  convert h using 1
  funext x
  simp [triangleAPTensor, triangleAPWeight_sum]

/-- This comparison is valid for every spectral point of the original field,
including finite fields, by descent from the algebraic closure. -/
theorem triangleAPTensor_value_le_wire (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop)) :
    SiteTensor.coeffValue φ (triangleAPTensor K q) ≤ SiteTensor.coeffValue φ
      (Crossing.basisTensor (F := K) (triangleWireTerm q)) := by
  apply SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K)
  have ht : (fun b ↦ algebraMap K (AlgebraicClosure K) (triangleAPTensor K q b)) =
      triangleAPTensor (AlgebraicClosure K) q := by
    funext b
    simp [triangleAPTensor]
  have hs : (fun b ↦ algebraMap K (AlgebraicClosure K) (Crossing.basisTensor (triangleWireTerm q) b)) =
      Crossing.basisTensor (F := AlgebraicClosure K) (triangleWireTerm q) := by
    funext b
    simp [Crossing.basisTensor]
  rw [ht, hs]
  exact triangleAPTensor_mem_restrictionClosure (AlgebraicClosure K) q

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAPDiagonal
section
/-! # The diagonal inside the arithmetic-progression tensor

The triples `(2s, s+t, 2t)` for `s,t < r` are arithmetic progressions in
`Fin (2*r)`. At each of the three sites the incident pair determines both
parameters. Selecting those local pairs therefore leaves an independent
common label of size `r²`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

private def twiceLabel {r : ℕ} (s : Fin r) : Fin (2*r) := ⟨2*s.val, by omega⟩
private def sumLabel {r : ℕ} (s t : Fin r) : Fin (2*r) := ⟨s.val+t.val, by omega⟩

private def progression {r : ℕ} (a : Fin r × Fin r) : Fin (2*r) × Fin (2*r) × Fin (2*r) :=
  (twiceLabel a.1, sumLabel a.1 a.2, twiceLabel a.2)

private def readPair {r : ℕ} (i : Fin 3) (a : Fin r × Fin r) :=
  triangleWireTerm (2*r) (progression a) i

private theorem progression_weight {r : ℕ} (a : Fin r × Fin r) :
    let s := progression a
    (s.1.val : ℤ) - 2 * (s.2.1.val : ℤ) + (s.2.2.val : ℤ) = 0 := by
  simp [progression, twiceLabel, sumLabel]
  ring

private theorem coherent_of_progression {r : ℕ} (x : Fin 3 → Fin r × Fin r)
    (s : Fin (2*r) × Fin (2*r) × Fin (2*r))
    (hread : (fun i ↦ readPair i (x i)) = triangleWireTerm (2*r) s)
    (hAP : (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0) : ∀ i, x i = x 0 := by
  have h₀ : (twiceLabel (x 0).1, sumLabel (x 0).1 (x 0).2) = (s.1, s.2.1) := congrFun hread 0
  have h₁ : (sumLabel (x 1).1 (x 1).2, twiceLabel (x 1).2) = (s.2.1, s.2.2) := congrFun hread 1
  have h₂ : (twiceLabel (x 2).2, twiceLabel (x 2).1) = (s.2.2, s.1) := congrFun hread 2
  have first {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : a.val = c.val := congrArg (fun p ↦ p.1.val) h
  have second {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : b.val = d.val := congrArg (fun p ↦ p.2.val) h
  have h0a := first h₀
  have h0b := second h₀
  have h1a := first h₁
  have h1b := second h₁
  have h2a := first h₂
  have h2b := second h₂
  simp only [twiceLabel, sumLabel] at h0a h0b h1a h1b h2a h2b
  intro i
  fin_cases i
  · rfl
  · change x 1 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega
  · change x 2 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega

private theorem triangleAPTensor_eq_indicator (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) :
    triangleAPTensor K q x = if ∃ s : Fin q × Fin q × Fin q, x = triangleWireTerm q s ∧
      (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0 := by
  classical
  unfold triangleAPTensor
  split_ifs with h
  · obtain ⟨s, hs, hp⟩ := h
    rw [Finset.sum_eq_single s]
    · simp [hs,hp]
    · intro t _ hts
      exact ite_eq_right fun hc ↦ hts (triangleWireTerm_injective q (hc.1.symm.trans hs))
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right fun hp ↦ h ⟨s,hp⟩

/-- Projecting to the incident pairs of the indicated progressions supplies
one common independent pair `(s,t)` at the three sites. -/
theorem diagonal_restricts_triangleAPTensor (K : Type*) [Field K] (r : ℕ) :
    Crossing.IsRestriction (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff (triangleAPTensor K (2*r)) := by
  classical
  let Y : Raw.{0} (Fin 3) K := ⟨fun _ ↦ Fin (2*r) × Fin (2*r), fun _ ↦ inferInstance, triangleAPTensor K (2*r)⟩
  apply Raw.restrict_by_read (X := Raw.diagonal (Fin 3) K (Fin r × Fin r)) (Y := Y) readPair
  intro x
  change (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff x = triangleAPTensor K _ (fun i ↦ readPair i (x i))
  rw [Raw.diagonal_coeff_at (0 : Fin 3) x, triangleAPTensor_eq_indicator]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨progression (x 0), funext (fun i ↦ congrArg (readPair i) (h i)), progression_weight _⟩
  · rintro ⟨s, hs, hp⟩
    exact coherent_of_progression x s hs hp

end SpectralBooks
end LinearAlgebra
end OAI
end
