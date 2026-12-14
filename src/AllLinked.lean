import MatrixLinked
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-!
MO-444412. XIE JIN, assisted by OpenAI Codex.
Apply the plane existence result over ℂ. No convexity assumption is needed.
-/
namespace Geo
open OMA.S_mo_444412
open OAI.LinearAlgebra.SpectralBooks

noncomputable def planeComplex : SpectralPlacementPrices ℂ Plane2 :=
  Classical.choose (matrix_spectral_plane ℂ)

/-- Exactly the existence input used in the conditional proof, over the complex numbers. -/
theorem plane_exists : Nonempty (SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨planeComplex⟩

theorem linked_array :
    ∃ K : ℕ, ∀ k ≥ K, ∀ s : Space (k^1000) (k^500) (k^998),
      AlgebraicIndependent ℚ s → k*k^2000 ≤ k*rank (asArray s) + k^2000 :=
  only_plane planeComplex

theorem linked_block : SingleBlock.BlockBound := block_via_plane planeComplex

theorem linked_result : ¬ OMA.S_mo_444412.weakStatement :=
  question_via_plane planeComplex

theorem linked_not_H2 : ¬ OMA.R_mo_444412_R1.H2 := not_H2_via_plane planeComplex


/-- Directly unfold the question, quantifying over complex 3-tensors. -/
theorem explicit_negative :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ)
      (T₁ : Tensor3 a₁ b₁ c₁) (T₂ : Tensor3 a₂ b₂ c₂),
      (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂) :=
  linked_result

/-- A witness pair exists for every proposed positive universal improvement. -/
theorem arbitrarily_close (ε : ℝ) (hε : 0 < ε) :
    ∃ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ)
      (T₁ : Tensor3 a₁ b₁ c₁) (T₂ : Tensor3 a₂ b₂ c₂),
      (rank (dsum T₁ T₂) : ℝ) < (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) := by
  by_contra h
  apply explicit_negative
  refine ⟨ε, hε, ?_⟩
  intro a b c d e f X Y
  exact le_of_not_gt fun hlt => h ⟨a,b,c,d,e,f,X,Y,hlt⟩

end Geo

#check OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane
#check Geo.plane_exists
#check Geo.planeComplex
#check Geo.matrix_bound
#check Geo.linked_array
#check Geo.linked_block
#check Geo.linked_result
#check Geo.linked_not_H2
#print axioms OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane
#print axioms Geo.plane_exists
#print axioms Geo.planeComplex
#print axioms Geo.matrix_bound
#print axioms Geo.linked_array
#print axioms Geo.linked_block
#print axioms Geo.linked_result
#print axioms Geo.linked_not_H2

#check Geo.explicit_negative
#check Geo.arbitrarily_close
#print axioms Geo.explicit_negative
#print axioms Geo.arbitrarily_close
