-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Analysis.AffineBernstein.SphereIsometry

-- SOURCE OAI.LinearAlgebra.SpectralBooks.VNP.WeightedClosing
section
/-! # Closing the weighted contraction at a boundary point

This file proves the concluding finite identities of Sections 10 and 11 of the VNP companion.
Each monomial carries a matrix depending linearly on its coefficient. The live program and
substituted contractions are compared only after all assignments contributing to a monomial
have been added. All identities hold in positive characteristic as well as characteristic zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace VNP

open MvPolynomial Matrix

noncomputable section

variable {K E ι σ τ : Type*} [Field K] [Field E] [Algebra K E]

/-- Apply the matrix weight for each monomial and add. The weights are indexed by exponents
and are linear over the prime field in the application to the signed witness. -/
def pinMatrix (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (P : MvPolynomial σ E) : Matrix ι ι K :=
  (Finsupp.lsum K W) P.coeff

@[simp] theorem pinMatrix_monomial (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (μ : σ →₀ ℕ) (a : E) :
    pinMatrix W (monomial μ a) = W μ a := by
  apply Finsupp.lsum_single

@[simp] theorem pinMatrix_sum {η : Type*} (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K)
    (s : Finset η) (P : η → MvPolynomial σ E) :
    pinMatrix W (∑ j ∈ s, P j) = ∑ j ∈ s, pinMatrix W (P j) := by
  have he : (∑ j ∈ s, P j).coeff = ∑ j ∈ s, (P j).coeff := by
    ext; simp
  simp only [pinMatrix, he, map_sum]

/-- One designated nonzero residue makes the two finite contraction identities incompatible. -/
theorem weighted_diagonal_impossible [Fintype ι] [DecidableEq ι] (Ω Z : ι → K)
    (H : ι) (hH : Ω H ≠ 0) (M : Matrix ι ι K)
    (hrow : ∀ i, ∑ j, M i j * Ω j = Z i * Ω i)
    (hprogram : ∀ j, Z j = (if j = H then 1 else 0) + ∑ i, M i j) : False := by
  have h : (∑ j, Z j * Ω j) = Ω H + ∑ j, Z j * Ω j := calc
    _ = ∑ j, ((if j = H then 1 else 0) + ∑ i, M i j) * Ω j :=
      Finset.sum_congr rfl fun j _ => congrArg (· * Ω j) (hprogram j)
    _ = Ω H + ∑ j, ∑ i, M i j * Ω j := by
      simp [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul]
    _ = _ := by rw [Finset.sum_comm (f := fun j i => M i j * Ω j)]; simp_rw [hrow]
  apply hH
  exact add_right_cancel (show Ω H + (∑ j, Z j * Ω j) = 0 + _ by rw [zero_add]; exact h.symm)

/-- The finite contraction argument of the border stretch theorem. `F i` is the polynomial
of queried entries before any wire shortening. Its substitution by `Y` has an exact expansion
into weighted assignments, after all wires have been shortened. The live query is `F i(c)`.
This statement allows coefficients of the assignments to lie in an extension field. -/
theorem boundary_program_impossible [Fintype ι] [DecidableEq ι]
    (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (Ω : ι → K) (H : ι) (hH : Ω H ≠ 0)
    (Y : τ → MvPolynomial σ E) (c : τ → K) (F : ι → MvPolynomial τ K)
    (L : ℕ) (degree : ∀ i, ((aeval Y) (F i)).totalDegree ≤ L)
    (hpins : ∀ G : MvPolynomial τ K, ((aeval Y) G).totalDegree ≤ L →
      pinMatrix W ((aeval Y) G) *ᵥ Ω = eval c G • Ω)
    (A : ι → Type*) [∀ i, Fintype (A i)] (μ : (i : ι) → A i → σ →₀ ℕ)
    (a : (i : ι) → A i → E)
    (hexp : ∀ i, (aeval Y) (F i) = ∑ e, monomial (μ i e) (a i e))
    (hprogram : ∀ j, eval c (F j) = (if j = H then 1 else 0) +
      ∑ i, ∑ e, W (μ i e) (a i e) i j) : False := by
  let M : Matrix ι ι K := fun i j => pinMatrix W ((aeval Y) (F i)) i j
  apply weighted_diagonal_impossible Ω (fun i => eval c (F i)) H hH M
  · intro i
    exact congrFun (hpins (F i) (degree i)) i
  · intro j
    rw [hprogram j]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [M, hexp, Matrix.sum_apply]

end
end VNP

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WidthSphere
section
/-! # Surface measure in the flat diagonal law

The area measure on the unit sphere is scaled by the reciprocal of the mean
support of a unit segment, so that every segment has width equal to its length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric AffineBernstein
open scoped ENNReal InnerProductSpace

section
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

/-- The support integral of a unit segment against surface area. -/
def segmentMoment (e : S) := ∫ n : S, max 0 ⟪(n : E), (e : E)⟫_ℝ ∂σ₀

theorem segmentMoment_pos (e : S) : 0 < segmentMoment e := by
  have he : ‖(e : E)‖ = 1 := by simp
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e)
  · exact continuous_const.max (continuous_subtype_val.inner continuous_const)
  · exact HasCompactSupport.of_compactSpace _
  · exact fun _ ↦ le_max_left _ _
  · simp [he]

theorem segmentMoment_eq (u v : S) : segmentMoment u = segmentMoment v := by
  let g := Submodule.reflection (ℝ ∙ ((u : E) - v))ᗮ
  have huv : g u = v := Submodule.reflection_sub (by simp)
  have h := (linearIsometrySphere_measurePreserving g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : S ↦ max 0 ⟪(n : E), (v : E)⟫_ℝ)
  unfold segmentMoment
  convert h using 1
  apply integral_congr_ae
  filter_upwards with n
  simp [← huv, g.inner_map_map]

/-- The rotation-invariant surface measure in the sphere formula for mean width. -/
def widthSphereMeasure (e : S) : Measure S := ENNReal.ofReal (segmentMoment e)⁻¹ • σ₀

theorem widthSphereMeasure_eq (e v : S) : widthSphereMeasure e = widthSphereMeasure v := by
  simp only [widthSphereMeasure, segmentMoment_eq e v]

instance (e : S) : IsFiniteMeasure (widthSphereMeasure e) :=
  Measure.smul_finite σ₀ ENNReal.ofReal_ne_top

instance (e : S) : Measure.IsOpenPosMeasure (widthSphereMeasure e) :=
  Measure.isOpenPosMeasure_smul σ₀ (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (segmentMoment_pos e)))

theorem widthSphereMeasure_rotation (e : S) (g : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (linearIsometrySphereHomeomorph g) (widthSphereMeasure e) (widthSphereMeasure e) :=
  (linearIsometrySphere_measurePreserving g).smul_measure _

theorem widthSphereMeasure_segment (e v : S) :
    ∫ n : S, max 0 ⟪(n : E), (v : E)⟫_ℝ ∂widthSphereMeasure e = 1 := by
  rw [widthSphereMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le)]
  change (segmentMoment e)⁻¹ * segmentMoment v = 1
  rw [segmentMoment_eq v e, inv_mul_cancel₀ (segmentMoment_pos e).ne']

theorem widthSphereMeasure_segment_from_zero (e : S) (v : E) :
    ∫ n : S, max 0 ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  let w : S := ⟨NormedSpace.normalize v, by simp [NormedSpace.norm_normalize hv]⟩
  have hw : ‖v‖ • (w : E) = v := NormedSpace.norm_smul_normalize v
  calc
    _ = ∫ n : S, ‖v‖ * max 0 ⟪(n : E), (w : E)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      conv_lhs => rw [← hw, real_inner_smul_right]
      rw [mul_max_of_nonneg _ _ (norm_nonneg v), mul_zero]
    _ = _ := by rw [integral_const_mul, widthSphereMeasure_segment, mul_one]

theorem widthSphereMeasure_inner (e : S) (v : E) :
    ∫ n : S, ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = 0 := by
  let g : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have h := (widthSphereMeasure_rotation e g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : S ↦ ⟪(n : E), v⟫_ℝ)
  simp [g, integral_neg] at h
  linarith

theorem widthSphereMeasure_segment_length (e : S) (x y : E) :
    ∫ n : S, max ⟪(n : E), x⟫_ℝ ⟪(n : E), y⟫_ℝ ∂widthSphereMeasure e = dist x y := by
  have hsub : Continuous (fun n : S ↦ max 0 ⟪(n : E), (y - x)⟫_ℝ) :=
    continuous_const.max (continuous_subtype_val.inner continuous_const)
  have hx : Continuous (fun n : S ↦ ⟪(n : E), x⟫_ℝ) := continuous_subtype_val.inner continuous_const
  calc
    _ = ∫ n : S, ⟪(n : E), x⟫_ℝ + max 0 ⟪(n : E), (y - x)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      rw [inner_sub_right, add_max, add_zero, add_sub_cancel]
    _ = _ := by
      rw [integral_add (hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hsub.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        widthSphereMeasure_inner, widthSphereMeasure_segment_from_zero, zero_add, dist_eq_norm, norm_sub_rev]

end
end

end SpectralBooks
end LinearAlgebra
end OAI
end
