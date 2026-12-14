-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.PrivateProducts
import OAI.Fused.B0051
import OAI.Fused.B0078x1

-- SOURCE OAI.LinearAlgebra.SpectralBooks.DoublingSelection
section
/-! # Price selection on the tensor semiring of an actual field

All tensors, including those occupying auxiliary sites, are priced on the same
restriction quotient. The only ordinary-sum estimate used in the selection is
for a positive binary diagonal power times one tensor private to each side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch
open scoped NNReal

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- The binary diagonal on a private side, retaining a basis at the common site. -/
def privateDiagonal (K : Type*) [Field K] (B : Type) : PrivateData K B where
  Center := Fin 2
  Leg _ := Fin 2
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff := diagonalCoeff
  coeff_ne h := by
    simpa [diagonalCoeff] using congrFun (congrFun h 0) (fun _ => 0)

/-- The compactness step of doubling, with all semiring and restriction data
instantiated. Its two inputs from tensor comparison are explicitly named.
Private agreement is needed here at the anchor on the first side to fix the
common scale. Agreement at all other private tensors is used in proving the
ordinary-sum estimate `stretch`. -/
theorem doubling_of_class_stretch
    (strict : StrictSpectralComparison.{0} (BookSite B C ⊕ O) K)
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hD : 0 < a ((privateDiagonal K B).left O C))
    (hag : b ((privateDiagonal K B).left O C) = a ((privateDiagonal K B).left O C))
    (stretch : ∀ {k L : ℕ}, 0 < k →
      ∀ (p : PrivateData K B) (q : PrivateData K C)
        (Z : Fin L → NonzeroProduct.{0} (BookSite B C ⊕ O) K),
      let x := k • jointDiagonal K B C O + p.left O C + q.right O B
      ClassOrdinarySum x L Z → ∃ l,
        (lam • a + b + c) x ≤ (lam • a + b + c) (Z l) +
          ((lam + 1) * a ((privateDiagonal K B).left O C) +
            a ((privateDiagonal K C).right O B)) * Real.logb 2 L) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ,
      IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) := by
  have hne : (normalizedSpectrum
      (S := TensorClass.{0} (BookSite B C ⊕ O) K) (· ≤ ·)).Nonempty := by
    rcases ha with hz | ⟨f, _, _, _⟩
    · simp [hz] at hD
    · exact ⟨f.val, f.property⟩
  have h₂ : (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ∈ nonzeroClasses _ _ := by
    obtain ⟨v, hv⟩ := hne
    let f := normalizedSpectrum.toRingHom ⟨v, hv⟩
    change (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ≠ 0
    intro heq
    have hbad := congrArg f heq
    rw [map_ofNat, map_zero] at hbad
    norm_num at hbad
  have hcost : 0 ≤ (lam + 1) * a ((privateDiagonal K B).left O C) +
      a ((privateDiagonal K C).right O B) :=
    add_nonneg (mul_nonneg (by positivity) hD.le) (ha.nonneg _)
  have hanchor : 0 < (lam • a + b + c) ((privateDiagonal K B).left O C) := by
    change 0 < lam * _ + b _ + c _
    rw [hag]
    linarith only [hD, mul_nonneg hlam hD.le, hc.nonneg ((privateDiagonal K B).left O C)]
  obtain ⟨g, hg, hle, heq⟩ := spectral_price_of_permutation_stretch unit_le_nonzeroClass h₂
    exists_le_natCast hne ClassOrdinarySum (expandedStrictComparison_of_strict strict)
    (targetProducts K B C O) (jointDiagonal K B C O) ((privateDiagonal K B).left O C)
    (left_mem _) a b c ha hb hc lam _ hlam hcost hanchor (by
      intro x hx m L Z hm hZ
      obtain ⟨k, hk, p, q, heq⟩ := power_target hx hm
      rw [heq] at hZ ⊢
      exact stretch hk p q Z hZ)
  exact ⟨g, hg, hle, fun p => heq _ (left_mem p), fun q => heq _ (right_mem q), heq _ diagonal_mem⟩

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationStretch.StretchTargetClass
section
/-! # The class of a stretch target

The finite coordinate expression for the permutation stretch represents the
product of the shared diagonal and both private factors in the tensor
semiring. Adjoining one-dimensional auxiliary sites preserves this product.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
namespace PermutationStretch
open SiteTensor SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  {U V : Type} [Fintype U] [Fintype V] {X : B → Type} {Y : C → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- The two private factors differ from their local product only by
one-dimensional slots on their opposite sides. -/
theorem ofRaw_joinedPrivate (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (joinedPrivate P Q)) =
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (joinedPrivate P Q)).Leg i ≃
      ((bookRaw (placeB C P)).mul (bookRaw (placeC B Q))).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl b) => (Equiv.prodUnique (X b) Unit).symm
    | .inr (.inr c) => (Equiv.uniqueProd (Y c) Unit).symm
  exact Raw.reindex_equivalent e (fun _ => rfl)

/-- The one-copy shared target as an actual tensor semiring product. -/
theorem ofRaw_sharedTarget (R : Type) [Fintype R] (P : U → (∀ b, X b) → K)
    (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (sharedTarget (R := R) P Q)) = ofRaw (bookRaw (diagAll (K := K) B C R)) *
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  have he : sharedTarget (R := R) P Q = splitProduct (diagAll B C R) (joinedPrivate P Q) := by
    funext u x y
    simp only [sharedTarget, splitProduct, diagAll, joinedPrivate, mul_assoc]
  rw [he, bookRaw_splitProduct, ofRaw_mul, ofRaw_joinedPrivate, mul_assoc]

/-- Inserting trivial auxiliary sites identifies the target with a power of
the binary diagonal times the two private tensors. -/
theorem ofRaw_withTrivial_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (Raw.withTrivial O (bookRaw (sharedTarget (R := Fin (2^k)) P Q))) =
      ofRaw (Raw.withTrivial O (bookRaw (diagAll (K := K) B C (Fin 2)))) ^ k *
        ofRaw (Raw.withTrivial O (bookRaw (placeB C P))) *
        ofRaw (Raw.withTrivial O (bookRaw (placeC B Q))) := by
  have he : ofRaw (bookRaw (diagAll (K := K) B C (Fin (2^k)))) =
      ofRaw (bookRaw (diagAll (K := K) B C (Fin 2))) ^ k := by
    simp only [ofRaw_bookRaw_diagAll, ofRaw_diagonal_fin_eq_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h := congrArg (withTrivialHom O) (ofRaw_sharedTarget (Fin (2^k)) P Q)
  rwa [he, map_mul, map_mul, map_pow] at h

/-- The additive notation for nonzero products used in clearing private
denominators is represented by the shared coefficient tensor. -/
theorem bookProduct_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : BookFactors.PrivateData K B) (Q : BookFactors.PrivateData K C) :
    BookFactors.bookProduct O (sharedTarget (R := Fin (2^k)) P.coeff Q.coeff)
      (sharedTarget_ne_zero P.coeff_ne Q.coeff_ne) =
      k • BookFactors.jointDiagonal K B C O + P.left O C + Q.right O B := by
  apply Additive.ext <| Subtype.ext ?_
  exact ofRaw_withTrivial_sharedTarget k P.coeff Q.coeff

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.GridPrivateFormat
section
/-! # Recognizing the private tensors in a doubled-grid selection

When a nonzero coefficient tensor has subsingleton legs outside a private
page, those legs are one-dimensional. Reading its coefficients on the
remaining sites recovers a private tensor with exactly the same class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

open PermutationStretch

variable {B C O : Type} [Fintype B] [Fintype C] [Fintype O] {K : Type*} [Field K]

private def equivSingletonLeg {A D : Type} [Unique A] (d : D) (h : Subsingleton D) : A ≃ D :=
  ⟨fun _ ↦ d, fun _ ↦ default, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ h.elim _ _⟩

/-- A nonzero raw tensor trivial on the right page and auxiliary sites is a left private class. -/
theorem exists_privateData_left_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hC : ∀ c, Subsingleton (T.Leg (.inl (.inr (.inr c)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K B, classOfProduct (P.left O C) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ b : B, T.Leg (.inl (.inr (.inl b)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => x b
    | .inl (.inr (.inr c)) => a (.inl (.inr (.inr c)))
    | .inr o => a (.inr o)
  let P : PrivateData K B := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun b ↦ T.Leg (.inl (.inr (.inl b)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun b ↦ a (.inl (.inr (.inl b)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeB C P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hC c)
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

/-- A nonzero raw tensor trivial on the left page and auxiliary sites is a right private class. -/
theorem exists_privateData_right_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hB : ∀ b, Subsingleton (T.Leg (.inl (.inr (.inl b)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K C, classOfProduct (P.right O B) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ c : C, T.Leg (.inl (.inr (.inr c)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => a (.inl (.inr (.inl b)))
    | .inl (.inr (.inr c)) => x c
    | .inr o => a (.inr o)
  let P : PrivateData K C := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun c ↦ T.Leg (.inl (.inr (.inr c)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun c ↦ a (.inl (.inr (.inr c)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeC B P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hB b)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI
end
