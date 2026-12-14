-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0118x0
import OAI.Fused.B0052
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.Fused.B0116x0
import OAI.Fused.B0094x3
import OAI.Fused.B0126x0

-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireCollapse
section
/-!
# Zero wire distances imply the two collapsed placement laws

The ambient site set contains the book and an arbitrary finite set of auxiliary
sites. The binary wires and all logarithmic prices are evaluated at that full
site set. Moving private legs uses the tensor transport inequalities and leaves
a scalar slot at every auxiliary site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Foundation SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- Every wire from the common site to a site of the right-hand family has zero price. -/
def WireCollapseC (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ) : Prop :=
  ∀ c : C, classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
    ![.inl (.inl ()), .inl (.inr (.inr c))])) = 0

/-- Every wire from the common site to a site of the left-hand family has zero price. -/
def WireCollapseB (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ) : Prop :=
  ∀ b : B, classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
    ![.inl (.inl ()), .inl (.inr (.inl b))])) = 0

/-- The zero-distance transport inequality on supported tensors, stated on
the original price of nonzero tensor classes. -/
private theorem supported_group_price {S : Type} [Fintype S] [Nonempty S]
    (g : NonzeroProduct.{0} (S ⊕ O) K →+ ℝ) (hg : IsSpectralPrice unit_le_nonzeroClass g)
    (T : Raw.{0} S K) (σ : S → S)
    (hwire : ∀ i, σ i ≠ i → classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
      ![.inl (σ i), .inl i])) = 0) :
    classPrice g (ofRaw (Raw.withTrivial O (T.group σ))) =
      classPrice g (ofRaw (Raw.withTrivial O T)) := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · simp
  · rw [← ofRaw_eq_iff.mpr (T.group_support_equivalent σ O),
      ← ofRaw_eq_iff.mpr (T.group_inl_equivalent O)]
    simp only [classPrice_scaled_log]
    apply rawLogPrice_eq_of_collapsed φ c hc.le T (fun i => Sum.inl (σ i)) Sum.inl
    intro i
    by_cases hi : σ i = i
    · rw [hi]
      exact rawWireDistance_self φ c hc.le _
    · simpa only [rawWireDistance, rawLogPrice, classPrice_scaled_log] using hwire i hi

private theorem supported_eq_of_equivalent {S : Type} [Fintype S] [Nonempty S]
    (g : NonzeroProduct.{0} (S ⊕ O) K →+ ℝ) {T U : Raw.{0} S K} (h : T.Equivalent U) :
    classPrice g (ofRaw (Raw.withTrivial O T)) = classPrice g (ofRaw (Raw.withTrivial O U)) :=
  congrArg (classPrice g) (congrArg (withTrivialHom O) (ofRaw_eq_iff.mpr h))

variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
  (hg : IsSpectralPrice unit_le_nonzeroClass g)

/-- Zero binary-wire price to each right-hand site allows arbitrary linear operations
after grouping the entire right-hand family at the center. -/
theorem wireCollapseC_monoGroupedC (h : WireCollapseC g) :
    (SitePriceEval.ofSupportedClassPrice g hg).MonoGroupedC := by
  apply (SitePriceEval.monoGroupedC_iff_groupingInvariant _).2
  intro U X Y _ _ _ T
  change classPrice g (ofRaw (Raw.withTrivial O (bookRaw (groupRight T)))) = _
  rw [← supported_eq_of_equivalent g (bookRaw_group_collapseRight T)]
  apply supported_group_price g hg
  rintro (u | (b | c)) hi
  · cases u
    exact (hi rfl).elim
  · exact (hi rfl).elim
  · exact h c

/-- Zero binary-wire price to each left-hand site gives the symmetric grouped law. -/
theorem wireCollapseB_monoGroupedB (h : WireCollapseB g) :
    (SitePriceEval.ofSupportedClassPrice g hg).MonoGroupedB := by
  apply (SitePriceEval.monoGroupedB_iff_groupingInvariant _).2
  intro U X Y _ _ _ T
  change classPrice g (ofRaw (Raw.withTrivial O (bookRaw (groupLeft T)))) = _
  rw [← supported_eq_of_equivalent g (bookRaw_group_collapseLeft T)]
  apply supported_group_price g hg
  rintro (u | (b | c)) hi
  · cases u
    exact (hi rfl).elim
  · exact h b
  · exact (hi rfl).elim

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.StretchSpectral
section
/-! # The permutation-stretch estimate for spectral prices over a field

All prices here are scaled logarithms of normalized spectral points on the
same tensor semiring, including its auxiliary sites. The ordinary summands may
start in an arbitrary representative of the target restriction class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

namespace SiteTensor
open BookFactors PermutationStretch SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- Lemma `stretch` for any shared diagonal dimension `R > 0`, in an arbitrary
representative of the nonzero class of the diagonal times the private tensors. -/
theorem ClassOrdinarySum.stretch_in_format {a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ}
    (ha : IsSpectralPrice unit_le_nonzeroClass a) (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC) (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ P : PrivateData K B, b (P.left O C) = a (P.left O C))
    (hagC : ∀ Q : PrivateData K C, c (Q.right O B) = a (Q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    {R L : ℕ} (hR : 0 < R) (P : PrivateData K B) (Q : PrivateData K C) (Z : Fin L → _)
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K}
    (hformat : ofRaw (Raw.withTrivial O (bookRaw (sharedTarget (R := Fin R) P.coeff Q.coeff))) = classOfProduct A)
    (hs : ClassOrdinarySum A L Z) :
    ∃ l, (lam • a + b + c) A ≤ (lam • a + b + c) (Z l) +
      ((lam + 1) * a ((privateDiagonal K B).left O C) + a ((privateDiagonal K C).right O B)) * Real.logb 2 L := by
  let ap := ofSupportedClassPrice a ha
  let bp := ofSupportedClassPrice b hb
  let cp := ofSupportedClassPrice c hc
  let S := sharedTarget (R := Fin R) P.coeff Q.coeff
  let H := lam • a + b + c
  have hB : bp.AgreesB ap := by
    intro U X _ _ T hn
    let p : PrivateData K B := ⟨U, X, inferInstance, inferInstance, T, hn⟩
    exact (ofSupportedClassPrice_agrees b hb _ (p.left O C) rfl).trans
      ((hagB p).trans (ofSupportedClassPrice_agrees a ha _ (p.left O C) rfl).symm)
  have hC : cp.AgreesC ap := by
    intro U Y _ _ T hn
    let q : PrivateData K C := ⟨U, Y, inferInstance, inferInstance, T, hn⟩
    exact (ofSupportedClassPrice_agrees c hc _ (q.right O B) rfl).trans
      ((hagC q).trans (ofSupportedClassPrice_agrees a ha _ (q.right O B) rfl).symm)
  have hdAll : ap.value (diagAll (K := K) B C (Fin 2)) = a (jointDiagonal K B C O) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  have hdB : ap.value (diagB (K := K) B C (Fin 2)) = a ((privateDiagonal K B).left O C) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  have hdC : ap.value (diagC (K := K) B C (Fin 2)) = a ((privateDiagonal K C).right O B) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  apply hs.exists_selected_of_book_format S hformat H
    (fun {x y} hxy => add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha.mono hxy) hlam) (hb.mono hxy)) (hc.mono hxy))
    (fun T => lam * ap.value T + (bp.value T + cp.value T))
  · intro T t ht
    change lam * (ofSupportedClassPrice a ha).value T +
      ((ofSupportedClassPrice b hb).value T + (ofSupportedClassPrice c hc).value T) = lam * a t + b t + c t
    rw [ofSupportedClassPrice_agrees a ha T t ht, ofSupportedClassPrice_agrees b hb T t ht,
      ofSupportedClassPrice_agrees c hc T t ht, add_assoc]
  · exact add_nonneg (mul_nonneg (by positivity) (ha.nonneg _)) (ha.nonneg _)
  · intro N hN T hT he
    have hh := permutationStretch_of_collapses hR hN hlam ap bp cp
      (ofSupportedClassPrice_binaryProductAdditive a ha) (ofSupportedClassPrice_binaryProductAdditive b hb)
      (ofSupportedClassPrice_binaryProductAdditive c hc) (ofSupportedClassPrice_ordinarySumBound_diagAll a ha)
      (ofSupportedClassPrice_ordinarySumBound_diagAll c hc) hbc hcb hB hC (hdAll.trans (hD.trans hdB.symm))
      P.coeff Q.coeff P.coeff_ne Q.coeff_ne T hT he
    obtain ⟨i, hi⟩ := hh
    exact ⟨i, by simpa only [hdAll, hD, hdC] using hi⟩

/-- Lemma `stretch`, on actual tensor classes, for a power of the binary joint
diagonal and two arbitrary nonzero private tensors. Collapse is expressed by
monotonicity under linear maps at the grouped site. -/
theorem ClassOrdinarySum.stretch {a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ}
    (ha : IsSpectralPrice unit_le_nonzeroClass a) (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC) (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ P : PrivateData K B, b (P.left O C) = a (P.left O C))
    (hagC : ∀ Q : PrivateData K C, c (Q.right O B) = a (Q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    {k L : ℕ} (P : PrivateData K B) (Q : PrivateData K C) (Z : Fin L → _)
    (hs : ClassOrdinarySum (k • jointDiagonal K B C O + P.left O C + Q.right O B) L Z) :
    let A := k • jointDiagonal K B C O + P.left O C + Q.right O B
    ∃ l, (lam • a + b + c) A ≤ (lam • a + b + c) (Z l) +
      ((lam + 1) * a ((privateDiagonal K B).left O C) + a ((privateDiagonal K C).right O B)) * Real.logb 2 L := by
  exact ClassOrdinarySum.stretch_in_format ha hb hc hlam hbc hcb hagB hagC hD
    (R := 2^k) (by positivity) P Q Z (congrArg classOfProduct (bookProduct_sharedTarget (O := O) k P Q)) hs

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end
