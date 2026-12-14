-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.TensorSemiring
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalRaw
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalEmbedding
import OAI.Fused.B0049
import OAI.LinearAlgebra.SpectralBooks.Spectrum
import OAI.LinearAlgebra.SpectralBooks.NatSpectralExponent
import Mathlib.Data.Fintype.Option
import OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexMatrixTensor
import Mathlib.Data.Matrix.Diagonal
import OAI.LinearAlgebra.SpectralBooks.SiteSpectrum
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Push

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PartialDiagonal
section
/-! # The value of a diagonal supported on a subset of sites

The site set is partitioned into occupied sites `S` and auxiliary sites `O`.
The spectral point and its normalizing diagonal live on the entire set.
Multiplicativity and local coordinate projections force the value on the
partial diagonal to be a fixed power of its dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

noncomputable section

variable (S O K : Type*) [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

/-- A common label on `S`, with one-dimensional slots on `O`. -/
def Raw.supportDiagonal (α : Type) [Fintype α] : Raw.{0} (S ⊕ O) K :=
  Raw.withTrivial O (Raw.diagonal S K α)

/-- The partial diagonals form a multiplicative family of tensor classes. -/
def supportDiagonalHom : ℕ →* TensorClass.{0} (S ⊕ O) K where
  toFun n := ofRaw (Raw.supportDiagonal S O K (Fin n))
  map_one' := by
    have he := (Raw.diagonal_equiv S K (Equiv.ofUnique (Fin 1) PUnit))
    have hu := Raw.diagonal_unit_equivalent.{0} S K
    have h (X Y : Raw.{0} S K) (hXY : X.Equivalent Y) :
        ofRaw (Raw.withTrivial O X) = ofRaw (Raw.withTrivial O Y) :=
      ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts O hXY.1, Raw.withTrivial_restricts O hXY.2⟩
    exact (h _ _ he).trans ((h _ _ hu).trans
      (ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)))
  map_mul' n m := by
    have he := Raw.diagonal_equiv S K (finProdFinEquiv (m := n) (n := m)).symm
    have hm := (Raw.diagonal_product_equivalent (I := S) (K := K) (α := Fin n) (β := Fin m))
    have h (X Y : Raw.{0} S K) (hXY : X.Equivalent Y) :
        ofRaw (Raw.withTrivial O X) = ofRaw (Raw.withTrivial O Y) :=
      ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts O hXY.1, Raw.withTrivial_restricts O hXY.2⟩
    exact (h _ _ he).trans ((h _ _ hm).symm.trans
      (ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O _ _)))

/-- Increasing the number of labels can only increase a partial diagonal. -/
theorem supportDiagonalHom_mono : Monotone (supportDiagonalHom S O K) := by
  intro n m h
  exact Raw.withTrivial_restricts O (Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h))

/-- For any normalized spectral point on all sites, the log value of the
`q`-diagonal on `S` equals the value of the binary diagonal times `log₂ q`.
This applies to arbitrary positive integers, including nonsquares and nonpowers of two. -/
theorem supportDiagonal_log_price
    (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))
    {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (f.val (ofRaw (Raw.supportDiagonal S O K (Fin q))) : ℝ) =
      Real.logb 2 (f.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom f).toMonoidHom.comp (supportDiagonalHom S O K)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact f.property.2.2.2.2 _ _ (supportDiagonalHom_mono S O K hab)

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MaskDiagonal
section
/-! # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

variable {I : Type*} [Fintype I]

abbrev MaskLeg (S : Finset I) (α : Type) (i : I) := i ∈ S → α

/-- A partial diagonal in the ambient site set `I`. -/
noncomputable def Raw.maskDiagonal (K : Type*) [Field K] (S : Finset I) (α : Type) [Fintype α] :
    Raw.{0} I K :=
  ⟨MaskLeg S α, fun _ ↦ Fintype.ofFinite _, Crossing.basisTensor (fun (a : α) i (_ : i ∈ S) ↦ a)⟩

/-- Pairing independent terms in two basis presentations is multiplication
in the tensor semiring, up to the indicated local changes of coordinates. -/
theorem basisTensor_paired_eq_mul {K : Type*} [Field K]
    {A B C : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {J L : Type} [Fintype J] [Fintype L] (a : J → ∀ i, A i) (b : L → ∀ i, B i)
    (c : J × L → ∀ i, C i) (e : ∀ i, C i ≃ A i × B i)
    (h : ∀ s t i, e i (c (s,t) i) = (a s i, b t i)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (I := I) (K := K) ⟨A, inferInstance, Crossing.basisTensor a⟩ *
        ofRaw (I := I) (K := K) ⟨B, inferInstance, Crossing.basisTensor b⟩ := by
  classical
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent e
  intro x
  change Crossing.basisTensor c x = Crossing.basisTensor a (fun i ↦ (e i (x i)).1) *
    Crossing.basisTensor b (fun i ↦ (e i (x i)).2)
  simp only [Crossing.basisTensor, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  have heq : x = c (s, t) ↔ ((fun i ↦ (e i (x i)).1) = a s ∧
      (fun i ↦ (e i (x i)).2) = b t) := by
    constructor
    · rintro rfl
      exact ⟨funext fun i ↦ congrArg Prod.fst (h s t i), funext fun i ↦ congrArg Prod.snd (h s t i)⟩
    · rintro ⟨ha,hb⟩
      funext i
      exact (e i).injective ((Prod.ext (congrFun ha i) (congrFun hb i)).trans (h s t i).symm)
  by_cases ha : (fun i ↦ (e i (x i)).1) = a s <;> simp [heq, ha]

/-- A basis presentation with two independent labels factors into the partial
diagonals on the supports where the labels are read. -/
theorem basisTensor_eq_maskDiagonal_mul {K : Type*} [Field K]
    {C : I → Type} [∀ i, Fintype (C i)] {J L : Type} [Fintype J] [Fintype L]
    (S T : Finset I) (c : J × L → ∀ i, C i)
    (e : ∀ i, C i ≃ MaskLeg S J i × MaskLeg T L i)
    (h : ∀ s t i, e i (c (s,t) i) = (fun _ ↦ s, fun _ ↦ t)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (Raw.maskDiagonal K S J) * ofRaw (Raw.maskDiagonal K T L) := by
  let (i : I) : Fintype (MaskLeg S J i) := (Raw.maskDiagonal K S J).finiteLeg i
  let (i : I) : Fintype (MaskLeg T L i) := (Raw.maskDiagonal K T L).finiteLeg i
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S J) (B := MaskLeg T L)
    (fun a _ _ ↦ a) (fun b _ _ ↦ b) c e h

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BasisSumClass
section
/-! # Finite tagged sums of basis presentations in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {K : Type*} [CommSemiring K]

/-- The raw tensor associated with a list of basis terms, allowing repetitions. -/
abbrev basisRaw {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) : Raw I K :=
  ⟨A, inferInstance, Crossing.basisTensor term⟩

omit [Nonempty I] in
private theorem basisRaw_reindex {S S' : Type} [Fintype S] [Fintype S']
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : S → ∀ i, A i) (b : S' → ∀ i, B i) (e : S ≃ S') (f : ∀ i, A i ≃ B i)
    (hf : ∀ s i, f i (a s i) = b (e s) i) :
    ofRaw (K := K) (basisRaw a) = ofRaw (basisRaw b) := by
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent f ?_)
  intro (x : ∀ i, A i)
  simp only [basisRaw, Crossing.basisTensor]
  apply Fintype.sum_equiv e
  intro s
  have h : (fun i => f i (x i)) = b (e s) ↔ x = a s := by
    simp only [funext_iff, ← hf, Equiv.apply_eq_iff_eq]
  simp only [h]

private theorem push_basis {S X Y : Type*} [Fintype S] [Fintype X]
    [DecidableEq X] [DecidableEq Y] (f : X → Y) (a : S → X) (y : Y) :
    pushCoeff f (fun x => ∑ s, if x = a s then (1 : K) else 0) y =
      ∑ s, if y = f (a s) then 1 else 0 := by
  unfold pushCoeff
  have hx (x : X) : (if f x = y then ∑ s, if x = a s then (1 : K) else 0 else 0) =
      ∑ s, if x = a s then (if f x = y then 1 else 0) else 0 := by
    by_cases h : f x = y <;> simp [h]
  simp_rw [hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [eq_comm]

private def sumTerm {S R : Type} {A B : I → Type}
    (a : S → ∀ i, A i) (b : R → ∀ i, B i) : S ⊕ R → ∀ i, A i ⊕ B i :=
  Sum.elim (fun s i => .inl (a s i)) (fun r i => .inr (b r i))

omit [Nonempty I] in
private theorem basisRaw_sumTerm {S R : Type} [Fintype S] [Fintype R]
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : S → ∀ i, A i) (b : R → ∀ i, B i) :
    ofRaw (K := K) (basisRaw (sumTerm a b)) = ofRaw (basisRaw a) + ofRaw (basisRaw b) := by
  rw [← ofRaw_add]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun i => Equiv.refl (A i ⊕ B i))
  intro (x : ∀ i, A i ⊕ B i)
  let (i : I) : DecidableEq (A i ⊕ B i) := fun _ _ => Classical.propDecidable _
  change Crossing.basisTensor (sumTerm a b) x = sumCoeff (Crossing.basisTensor a) (Crossing.basisTensor b) x
  simp only [Fintype.sum_sum_type, sumCoeff, Crossing.basisTensor]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (push_basis (K := K) (fun (y : ∀ i, A i) i => (Sum.inl (y i) : A i ⊕ B i)) a x).symm
  · exact (push_basis (K := K) (fun (y : ∀ i, B i) i => (Sum.inr (y i) : A i ⊕ B i)) b x).symm

private def sigmaOption {E : Type} (A : Option E → Type) :
    (Σ l, A l) ≃ A none ⊕ (Σ l, A (some l)) where
  toFun
    | ⟨none, a⟩ => .inl a
    | ⟨some l, a⟩ => .inr ⟨l, a⟩
  invFun
    | .inl a => ⟨none, a⟩
    | .inr ⟨l, a⟩ => ⟨some l, a⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

/-- Tagging the basis terms at every site represents the sum of their tensor classes. -/
theorem ofRaw_sumBasis {E : Type} [Fintype E] {S : E → Type}
    [∀ l, Fintype (S l)] {A : E → I → Type} [∀ l i, Fintype (A l i)]
    (term : ∀ l, S l → ∀ i, A l i) :
    ofRaw (K := K) (basisRaw (Crossing.sumBasis term)) = ∑ l, ofRaw (basisRaw (term l)) := by
  revert term
  let P (E : Type) [Fintype E] := ∀ {S : E → Type} [∀ l, Fintype (S l)]
    {A : E → I → Type} [∀ l i, Fintype (A l i)] (term : ∀ l, S l → ∀ i, A l i),
    ofRaw (K := K) (basisRaw (Crossing.sumBasis term)) = ∑ l, ofRaw (basisRaw (term l))
  apply (show P E from ?_)
  apply Fintype.induction_empty_option (P := fun E _ => P E)
  · intro α β _ e ih S _ A _ term
    let : Fintype α := Fintype.ofEquiv β e.symm
    let t (l : α) := term (e l)
    calc
      _ = ofRaw (K := K) (basisRaw (Crossing.sumBasis t)) := Eq.symm <|
        basisRaw_reindex _ _ (Equiv.sigmaCongrLeft e) (fun i => Equiv.sigmaCongrLeft (β := fun l => A l i) e)
          (fun _ _ => rfl)
      _ = _ := (ih t).trans (Fintype.sum_equiv e _ _ (fun _ => rfl))
  · intro S _ A _ term
    rw [Fintype.sum_empty]
    change ofRaw _ = ofRaw (Raw.zero I K)
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (fun i => Equiv.equivOfIsEmpty (Σ l, A l i) PEmpty)
    intro x
    exact isEmptyElim ((x (Classical.arbitrary I)).1)
  · intro α _ ih S _ A _ term
    let t (l : α) := term (some l)
    rw [Fintype.sum_option]
    calc
      _ = ofRaw (K := K) (basisRaw (sumTerm (term none) (Crossing.sumBasis t))) := by
        apply basisRaw_reindex _ _ (sigmaOption S) (fun i => sigmaOption (fun l => A l i))
        rintro ⟨_ | _, _⟩ _ <;> rfl
      _ = _ := by rw [basisRaw_sumTerm, ih t]

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ScalarExtensionSpectrum
section
/-! # Restricting spectral points along scalar extension

Scalar extension applies the field homomorphism to every coefficient and every
local restricting matrix. It therefore induces an order-preserving semiring
homomorphism on tensor classes. A normalized spectral point over an extension
field restricts to a normalized spectral point on the ground tensors, with
simultaneous agreement on all their evaluations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [CommSemiring K] [CommSemiring L]

/-- Apply a scalar homomorphism at every coefficient in the given format. -/
def Raw.mapScalars (h : K →+* L) (X : Raw.{v} I K) : Raw.{v} I L :=
  ⟨X.Leg, X.finiteLeg, fun a => h (X.coeff a)⟩

/-- The original local restrictions supply local restrictions after applying
the homomorphism to each matrix entry. -/
theorem Raw.mapScalars_restricts (h : K →+* L) {X Y : Raw.{v} I K} (hXY : X.Restricts Y) :
    (X.mapScalars h).Restricts (Y.mapScalars h) := by
  obtain ⟨A, hA⟩ := hXY
  refine ⟨fun i x y => h (A i x y), fun x => ?_⟩
  have t := congrArg h (hA x)
  simp only [map_sum, map_mul, map_prod] at t
  exact t

private theorem map_sumCoeff {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (h : K →+* L) (X : (∀ i, A i) → K) (Y : (∀ i, B i) → K) (a : ∀ i, A i ⊕ B i) :
    h (sumCoeff X Y a) = sumCoeff (fun b => h (X b)) (fun b => h (Y b)) a := by
  simp [sumCoeff, pushCoeff, apply_ite h]

variable [Nonempty I]

/-- Scalar extension on the tensor semiring. -/
noncomputable def mapScalars (h : K →+* L) : TensorClass.{v} I K →+* TensorClass.{v} I L where
  toFun := Quotient.map (Raw.mapScalars h) fun _ _ hXY =>
    ⟨Raw.mapScalars_restricts h hXY.1, Raw.mapScalars_restricts h hXY.2⟩
  map_zero' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_zero)
  map_one' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_one)
  map_mul' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a =>
      map_mul h (X.coeff (fun i => (a i).1)) (Y.coeff (fun i => (a i).2))
  map_add' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a => map_sumCoeff h X.coeff Y.coeff a

@[simp] theorem mapScalars_ofRaw (h : K →+* L) (X : Raw.{v} I K) :
    mapScalars h (ofRaw X) = ofRaw (X.mapScalars h) := rfl

/-- Scalar extension preserves the local restriction order. -/
theorem mapScalars_mono (h : K →+* L) :
    Monotone (mapScalars (I := I) h : TensorClass.{v} I K → TensorClass.{v} I L) := by
  intro x y
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Raw.mapScalars_restricts h

/-- A point over the extension evaluates every extended ground tensor at the
value of its pullback point. -/
noncomputable def pullbackSpectrum (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) :
    normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y) := by
  let g := (normalizedSpectrum.toRingHom f).comp (mapScalars h)
  refine ⟨g, g.map_zero, g.map_one, g.map_add, g.map_mul, ?_⟩
  exact fun x y hxy => f.2.2.2.2.2 _ _ (mapScalars_mono h hxy)

@[simp] theorem pullbackSpectrum_apply (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) (X : TensorClass.{v} I K) :
    (pullbackSpectrum h f).val X = f.val (mapScalars h X) := rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MatrixMinors
section
/-! # Identity minors of the matrix multiplication tensor

Fixing the wire opposite a site selects a square submatrix of its flattening
with one row for every local index. The matching-wire rule makes this
submatrix the identity, independently of the scalar characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation.Tensor

variable {K A B C : Type*} [CommSemiring K] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Fix the third wire and read off both indices of the first site. -/
theorem matrixMinor₁ (k : C) :
    Matrix.of (fun x x' : A × B =>
      matrixCoefficients (K := K) A B C x (x'.2, k) (k, x'.1)) = 1 := by
  ext x x'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases ha : x.1 = x'.1 <;> by_cases hb : x.2 = x'.2 <;> simp_all [eq_comm]

/-- Fix the first wire and read off both indices of the second site. -/
theorem matrixMinor₂ (i : A) :
    Matrix.of (fun y y' : B × C =>
      matrixCoefficients (K := K) A B C (i, y'.1) y (y'.2, i)) = 1 := by
  ext y y'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases hb : y.1 = y'.1 <;> by_cases hc : y.2 = y'.2 <;> simp_all [eq_comm]

/-- Fix the second wire and read off both indices of the third site. -/
theorem matrixMinor₃ (j : B) :
    Matrix.of (fun z z' : C × A =>
      matrixCoefficients (K := K) A B C (z'.2, j) (j, z'.1) z) = 1 := by
  ext z z'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases hc : z.1 = z'.1 <;> by_cases ha : z.2 = z'.2 <;> simp_all [eq_comm]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConcreteSpectrum
section
/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The full diagonal indexed by the coefficient positions bounds the tensor class. -/
theorem exists_le_natCast (X : TensorClass.{v} I K) : ∃ n : ℕ, X ≤ n := by
  classical
  induction X using Quotient.inductionOn with
  | _ T =>
    refine ⟨Fintype.card (∀ i, T.Leg i), ?_⟩
    change ofRaw T ≤ (Fintype.card (∀ i, T.Leg i) : TensorClass.{v} I K)
    simpa only [ofRaw_diagonal_eq_natCast, Fintype.card_ulift, Fintype.card_fin] using
        (ofRaw_le_iff.mpr (T.restricts_diagonal I))

/-- The compactness assertion of the spectral comparison proposition with
the genuine tensor semiring and local restriction order. -/
theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

theorem ofRaw_one_le_of_nonzero (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ ofRaw X :=
  X.one_restricts_of_nonzero h

/-- Every normalized spectral point evaluates a nonzero tensor positively. -/
theorem spectral_value_pos
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X : TensorClass.{v} I K} (h : X ≠ 0) : 0 < φ.val X := by
  have hu := φ.property.2.2.2.2 1 X (one_le_of_ne_zero h)
  rw [φ.property.2.1] at hu
  exact zero_lt_one.trans_le hu

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ComparisonBound
section
/-! # Bounding one tensor by copies of a nonzero tensor

A finite upper bound for tensor rank and a restriction to the unit from any
nonzero tensor give Strassen's boundedness condition for the restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance [CommSemiring K] : IsOrderedAddMonoid (TensorClass.{v} I K) where
  add_le_add_left _ _ h _ := add_mono h le_rfl

instance [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

variable [Field K]

/-- Every tensor is a restriction of finitely many copies of any nonzero tensor. -/
theorem exists_le_nsmul_of_ne_zero (X Y : TensorClass.{v} I K) (hY : Y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ X ≤ n • Y := by
  obtain ⟨r, hr⟩ := exists_le_natCast X
  have h : (r : TensorClass.{v} I K) ≤ r • Y := by
    simpa only [nsmul_one] using nsmul_le_nsmul_right (one_le_of_ne_zero hY) r
  refine ⟨r + 1, Nat.succ_pos _, (hr.trans h).trans ?_⟩
  simpa only [succ_nsmul, add_zero] using add_mono (le_refl (r • Y)) (zero_le_tensor Y)

/-- In multiplicative notation, the upper bound is a natural diagonal times the source. -/
theorem exists_le_natCast_mul_of_ne_zero (X Y : TensorClass.{v} I K) (hY : Y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ X ≤ (n : TensorClass.{v} I K) * Y := by
  simpa only [nsmul_eq_mul] using exists_le_nsmul_of_ne_zero X Y hY

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Padding
section
/-! # A uniform dyadic format for finite-site tensors

Padding each local basis by zeros allows every moving mark to have the same
power-of-two dimension. The projection back to the original coordinates is
a local restriction even when some local basis, or the site set, is empty.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]

/-- Mutual restriction preserves nonvanishing, including for empty site sets. -/
theorem Equivalent.coeff_ne_zero_iff {T U : Raw I K} (h : T.Equivalent U) :
    T.coeff ≠ 0 ↔ U.coeff ≠ 0 := by
  apply not_congr
  rw [← ofRaw_eq_zero_iff T, ← ofRaw_eq_zero_iff U, ofRaw_eq_iff.mpr h]

/-- Embed every local basis into a common dyadic index set and pad by zeros.
The exponent is positive, even for a tensor with no sites. -/
theorem exists_dyadic_padding (T : Raw.{0} I K) :
    ∃ k : ℕ, 0 < k ∧ ∃ U : Raw.{0} I K,
      (∀ i, Fintype.card (U.Leg i) = 2 ^ k) ∧ T.Equivalent U := by
  classical
  let d := Finset.univ.sup (fun i => Fintype.card (T.Leg i))
  let k := d + 1
  have hd (i : I) : Fintype.card (T.Leg i) ≤ d :=
    Finset.le_sup (f := fun i => Fintype.card (T.Leg i)) (Finset.mem_univ i)
  let e (i : I) : T.Leg i ↪ Fin (2 ^ k) :=
    (Fintype.equivFin (T.Leg i)).toEmbedding.trans
      (Fin.castLEEmb ((hd i).trans ((Nat.le_succ d).trans k.lt_two_pow_self.le)))
  let U : Raw.{0} I K := ⟨fun _ => Fin (2 ^ k), fun _ => inferInstance,
    pushCoeff (fun x i => e i (x i)) T.coeff⟩
  exact ⟨k, Nat.succ_pos _, U, fun _ => Fintype.card_fin _, equivalent_pushCoeff e T.coeff⟩

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
