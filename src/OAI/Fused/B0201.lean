-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0057
import OAI.Fused.B0046x4
import OAI.Fused.B0185
import OAI.Fused.B0043x0
import OAI.Fused.B0040
import OAI.Fused.B0045
import OAI.Fused.B0097x2
import Mathlib.Data.Finset.Preimage
import OAI.Fused.B0004
import OAI.Fused.B0053
import OAI.Fused.B0118x0
import OAI.Fused.B0147
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import OAI.Fused.B0170
import OAI.Fused.B0173
import OAI.Fused.B0058x1
import OAI.Fused.B0116x0
import OAI.Fused.B0097x1
import OAI.Fused.B0156x1
import OAI.Fused.B0164
import OAI.Fused.B0133
import OAI.Fused.B0167

-- SOURCE OAI.LinearAlgebra.SpectralBooks.AngularWidth
section
/-! # Gaussian and spherical forms of mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
section

section Coordinates
open SphericalPerceptronFreeEnergy

private theorem exists_gaussian_radial_factor (d : ℕ) :
    ∃ k : ℝ, ∀ (f : Spin (d+1) → ℝ) (_ : Measurable f)
      (_ : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x),
      (∫ x, f x ∂stdGaussian (Spin (d+1))) =
        k * ∫ n : sphere (0 : Spin (d+1)) 1, f n.1 ∂(volume : Measure (Spin (d+1))).toSphere := by
  let R := Set.Ioi (0 : ℝ)
  let S := sphere (0 : Spin (d+1)) 1
  let μ := gaussianRadiusLaw d
  let ν := (volume : Measure (Spin (d+1))).toSphere
  let ρ : Measure (R × S) := μ.prod (unitSphereLaw (d+1))
  let scale : R × S → Spin (d+1) := fun p ↦ p.1.1 • p.2.1
  have hm : Measurable scale := measurable_fst.subtype_val.smul measurable_snd.subtype_val
  have he : ρ.map scale = stdGaussian (Spin (d+1)) := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hm, stdGaussian_polar_lintegral d g hg]
    exact lintegral_prod _ (hg.comp hm).aemeasurable
  refine ⟨(∫ r : R, r.1 ∂μ) * (ν Set.univ)⁻¹.toReal, ?_⟩
  intro f hf hscale
  rw [← he, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ p : R × S, f (p.1.1 • p.2.1) ∂μ.prod _) = _
  have hsplit (p : R × S) : f (p.1.1 • p.2.1) = p.1.1 * f p.2.1 := hscale _ p.1.2 _
  simp only [hsplit]
  rw [integral_prod_mul (fun r : R ↦ r.1) (fun n : S ↦ f n.1), unitSphereLaw, integral_smul_measure, smul_eq_mul, mul_assoc]

end Coordinates

open AffineBernstein
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

private theorem exists_gaussian_factor (e : S) :
    ∃ k : ℝ, ∀ (f : E → ℝ) (_ : Measurable f)
      (_ : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x),
      (∫ x, f x ∂stdGaussian E) = k * ∫ n : S, f n.1 ∂σ₀ := by
  have hne : (e : E) ≠ 0 := by
    intro h
    have he : ‖(e : E)‖ = 1 := by simp
    simp [h] at he
  let _ : Nontrivial E := ⟨_, _, hne⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  let g : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] E := by
    change EuclideanSpace ℝ (Fin d.succ) ≃ₗᵢ[ℝ] E
    rw [← hd]
    exact (stdOrthonormalBasis ℝ E).repr.symm
  obtain ⟨k, hk⟩ := exists_gaussian_radial_factor d
  refine ⟨k, fun f hf hscale ↦ ?_⟩
  have hgm : MeasurePreserving g (stdGaussian _) (stdGaussian E) :=
    ⟨g.continuous.measurable, stdGaussian_map g⟩
  have h₁ := hgm.integral_comp g.toHomeomorph.measurableEmbedding f
  have h₂ := (linearIsometrySphere_measurePreserving g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : S ↦ f n.1)
  rw [← h₁, ← h₂]
  exact hk (f ∘ g) (hf.comp g.continuous.measurable) (fun r hr x ↦ by
    simp only [Function.comp_apply, map_smul, hscale r hr])

/-- The normalized spherical integral agrees with the Gaussian width integral for
any measurable, positively homogeneous integrand of degree one. -/
theorem gaussian_integral_eq_widthSphereMeasure (e : S) (f : E → ℝ) (hf : Measurable f)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r * f x) :
    Real.sqrt (2 * Real.pi) * (∫ x, f x ∂stdGaussian E) =
      ∫ n : S, f n.1 ∂widthSphereMeasure e := by
  classical
  obtain ⟨k, hk⟩ := exists_gaussian_factor e
  let seg (x : E) := max 0 ⟪x, (e : E)⟫
  have hseg : Real.sqrt (2 * Real.pi) * (∫ x, seg x ∂stdGaussian E) = 1 := by
    simpa only [meanWidth, support, Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_singleton, inner_zero_right, dist_zero_left, seg,
      mem_sphere_zero_iff_norm.mp e.prop] using meanWidth_pair (0 : E) (e : E)
  have hmoment := hk seg (measurable_const.max (by fun_prop)) (fun r hr x ↦ by
    simp [seg, real_inner_smul_left, mul_max_of_nonneg _ _ hr.le])
  change (∫ x, seg x ∂stdGaussian E) = k * segmentMoment e at hmoment
  rw [hmoment, ← mul_assoc] at hseg
  have hcal : Real.sqrt (2 * Real.pi) * k = (segmentMoment e)⁻¹ := by
    rw [← one_div, eq_div_iff (segmentMoment_pos e).ne']
    exact hseg
  rw [hk f hf hscale, ← mul_assoc, hcal, widthSphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le), smul_eq_mul]

/-- The two definitions of mean width in the flat diagonal law. -/
theorem meanWidth_eq_sphereIntegral (e : S) (T : Finset E) (hT : T.Nonempty) :
    meanWidth T hT = ∫ n : S, support T hT n.1 ∂widthSphereMeasure e := by
  apply gaussian_integral_eq_widthSphereMeasure
  · have heq : support T hT = T.sup' hT (fun x u ↦ ⟪u, x⟫) := by
      funext u
      exact (Finset.sup'_apply hT (fun (x u : E) ↦ ⟪u, x⟫) u).symm
    rw [heq]
    exact Finset.sup'_induction hT _ (p := fun f : E → ℝ ↦ Measurable f)
      (fun _ hg _ hh ↦ hg.max hh) (fun x _ ↦ by fun_prop)
  · intro r hr x
    unfold support
    simp only [real_inner_smul_left]
    exact (Finset.apply_sup'_eq_sup'_comp hT (r * ·)
      (fun b c ↦ mul_max_of_nonneg b c hr.le) (f := fun v ↦ ⟪x, v⟫)).symm

/-- The normal-cone increment on the unit sphere in the width-marginal formula. -/
theorem gaussian_normalConeIntegral_eq_sphereIntegral (e : S) (T : Finset E) (v : E) :
    Real.sqrt (2 * Real.pi) * (∫ w in normalConeAtZero T, max ⟪w, v⟫ 0 ∂stdGaussian E) =
      ∫ n : S in Subtype.val ⁻¹' normalConeAtZero T,
        max ⟪(n : E), v⟫ 0 ∂widthSphereMeasure e := by
  classical
  let C := normalConeAtZero T
  have hm : MeasurableSet C := measurableSet_normalConeAtZero T
  have hs (r : ℝ) (hr : 0 < r) (x : E) : r • x ∈ C ↔ x ∈ C := by
    change (∀ v ∈ T, ⟪r • x, v⟫ ≤ 0) ↔ (∀ v ∈ T, ⟪x, v⟫ ≤ 0)
    simp only [real_inner_smul_left, mul_nonpos_iff, hr.le, not_le_of_gt hr,
      true_and, false_and, or_false]
  have h := gaussian_integral_eq_widthSphereMeasure e
    (C.indicator fun w ↦ max ⟪w, v⟫ 0) ((by fun_prop : Measurable (fun w ↦ max ⟪w, v⟫ 0)).indicator hm)
    (fun r hr x ↦ by
      by_cases hx : x ∈ C
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hs r hr x).2 hx),
          real_inner_smul_left, mul_max_of_nonneg _ _ hr.le]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hs r hr x).1 hx)])
  rw [← integral_indicator hm, ← integral_indicator (hm.preimage measurable_subtype_coe)]
  exact h

/-- Translation adds a linear function to the support. Its Gaussian expectation vanishes. -/
theorem meanWidth_translate [DecidableEq E] (T : Finset E) (hT : T.Nonempty) (a : E) :
    meanWidth (T.image (· + a)) (hT.image _) = meanWidth T hT := by
  have heq (u : E) : support (T.image (· + a)) (hT.image _) u =
      support T hT u + ⟪u, a⟫ := by
    simp only [support, Finset.sup'_image, Function.comp_apply, inner_add_right,
      Finset.sup'_add]
  have hlin : (∫ u, ⟪u, a⟫ ∂stdGaussian E) = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [meanWidth, heq, integral_add (integrable_support T hT)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), hlin, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases. -/
theorem meanWidth_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h := integral_map p.continuous.aemeasurable
    (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [meanWidth, heq, h]

/-- The support-integral mean width is invariant under affine isometric embeddings. -/
theorem meanWidth_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  have heq : T.image i = (T.image i.linearIsometry).image (· + i 0) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa using i.map_vadd (0 : E) x
  rw [show meanWidth (T.image i) (hT.image _) =
      meanWidth ((T.image i.linearIsometry).image (· + i 0)) ((hT.image _).image _) by simp only [← heq],
    meanWidth_translate _ (hT.image _) _, meanWidth_linearIsometry i.linearIsometry T hT]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookMarginal
section
/-!
# The two outward width increments

For a finite configuration containing the origin, dilating its old sites sends
the width increment for a new site to an integral on the normal cone.
Submodularity lets us include the additional tangent direction in this cone
when the contracted sites can be added at no cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Classical

section Width

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The limit of the width increment, integrated over the supporting directions. -/
def sphereMarginal [MeasurableSpace (Metric.sphere (0 : V) 1)]
    (σ : Measure (Metric.sphere (0 : V) 1)) (S : Finset V) (v : V) : ℝ :=
  ∫ n in Subtype.val ⁻¹' normalConeAtZero S, max 0 ⟪(n : V), v⟫_ℝ ∂σ

/-- Adjoining a direction cuts the old supporting normals by its hemisphere. -/
theorem sphereMarginal_insert [MeasurableSpace (Metric.sphere (0 : V) 1)]
    (σ : Measure (Metric.sphere (0 : V) 1)) (S : Finset V) (v X : V) :
    sphereMarginal σ (insert X S) v =
      ∫ n in (Subtype.val ⁻¹' normalConeAtZero S) ∩ {n | ⟪(n : V), X⟫_ℝ ≤ 0},
        max 0 ⟪(n : V), v⟫_ℝ ∂σ := by
  have heq : (Subtype.val : Metric.sphere (0 : V) 1 → V) ⁻¹' normalConeAtZero (insert X S) =
      (Subtype.val ⁻¹' normalConeAtZero S) ∩ {n | ⟪(n : V), X⟫_ℝ ≤ 0} := by
    ext n
    simp [normalConeAtZero, and_comm]
  simp only [sphereMarginal, heq]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The finite width difference from adjoining `v` to `a • S`. -/
def widthIncrement (S : Finset V) (hS : S.Nonempty) (v : V) (a : ℝ) : ℝ :=
  meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
    meanWidth (S.image (a • ·)) (hS.image _)

omit [BorelSpace V] in
/-- Rescaling about the occupied origin identifies the right difference quotient
with a width increment at reciprocal dilation. -/
theorem widthIncrement_inv (S : Finset V) (hS : S.Nonempty) (v : V) {h : ℝ}
    (hh : 0 < h) :
    (meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _) - meanWidth S hS) / h =
      widthIncrement S hS v h⁻¹ := by
  have heq := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hh.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hh.ne'] at heq
  rw [widthIncrement, heq, meanWidth_smul S hS (inv_nonneg.mpr hh.le)]
  ring

/-- Equation `eq:width-marginal` for the manuscript's normalized sphere measure. -/
theorem tendsto_widthIncrement_sphere (b : Metric.sphere (0 : V) 1) {S : Finset V}
    (h0 : 0 ∈ S) (v : V) :
    Tendsto (widthIncrement S ⟨0, h0⟩ v) atTop (𝓝 (sphereMarginal (widthSphereMeasure b) S v)) := by
  have hl := tendsto_meanWidth_insert_smul_sub h0 v
  rw [gaussian_normalConeIntegral_eq_sphereIntegral b S v] at hl
  unfold widthIncrement
  simpa only [sphereMarginal, max_comm (0 : ℝ)] using hl

/-- Independence removes the point on the other page from the old diagonal.
The old flat then gives the first width increment. The contracted configurations
`A M i` have the tangent width as their rescaled limit. Together with
submodularity and enclosure of these sites at no cost, these facts imply the
comparison of normal-cone integrals in the book proof. -/
theorem sphereMarginal_le_with_tangent (b : Metric.sphere (0 : V) 1) {α ι : Type*} [DecidableEq α]
    (δ : Finset α → ℝ) (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {l : Filter ι} [l.NeBot] (h : ι → ℝ) (hh : Tendsto h l (𝓝[>] 0))
    (P : Finset α) (z : ι → α) (A : ℝ → ι → Finset α)
    {S : Finset V} (h0 : 0 ∈ S) (v X : V)
    (hflat : ∀ᶠ i in l, δ (insert (z i) P) - δ P =
      meanWidth (insert (h i • v) S) (Finset.insert_nonempty _ _) -
        meanWidth S ⟨0, h0⟩)
    (hadd : ∀ M > 0, ∀ᶠ i in l, (A M i).Nonempty ∧ δ (P ∪ A M i) = δ P)
    (htangent : ∀ M > 0, Tendsto (fun i => (δ (insert (z i) (A M i)) - δ (A M i)) / h i)
      l (𝓝 (widthIncrement (insert X S) (Finset.insert_nonempty _ _) v M))) :
    sphereMarginal (widthSphereMeasure b) S v ≤ sphereMarginal (widthSphereMeasure b) (insert X S) v := by
  have hlim : Tendsto (fun i => (δ (insert (z i) P) - δ P) / h i) l
      (𝓝 (sphereMarginal (widthSphereMeasure b) S v)) := by
    apply ((tendsto_widthIncrement_sphere b h0 v).comp (tendsto_inv_nhdsGT_zero.comp hh)).congr'
    filter_upwards [hflat, hh.eventually self_mem_nhdsWithin] with i hi hh'
    rw [hi]
    exact (widthIncrement_inv S ⟨0, h0⟩ v hh').symm
  apply ge_of_tendsto (tendsto_widthIncrement_sphere b (Finset.mem_insert_of_mem h0) v)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  apply le_of_tendsto_of_tendsto hlim (htangent M hM)
  filter_upwards [hadd M hM, hh.eventually self_mem_nhdsWithin] with i hi hi0
  apply div_le_div_of_nonneg_right _ (le_of_lt (show 0 < h i from hi0))
  have hinc := intersectingSubmodular_union_increment hsub hmono hi.1
    (Finset.subset_union_right (s₁ := P)) {z i}
  have hpinc := hmono (Finset.insert_nonempty (z i) P)
    (Finset.insert_subset_insert (z i) (Finset.subset_union_left (s₂ := A M i)))
  simp only [Finset.union_singleton, hi.2] at hinc
  linarith

end Width

section CornerCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The occupied origin and the centered corners of the common cube. -/
def centeredCorners (C : Finset E) (y : E) : Finset (Lift E) :=
  insert 0 (C.image fun z => horizontal (z - y))

omit [InnerProductSpace ℝ E] in
theorem zero_mem_centeredCorners (C : Finset E) (y : E) : 0 ∈ centeredCorners C y :=
  Finset.mem_insert_self _ _

/-- Passing to the convex hull preserves the supporting normal directions. -/
theorem normalCone_convexHull (C : Set E) (y : E) :
    normalCone (convexHull ℝ C) y = normalCone C y := by
  ext n
  constructor
  · exact fun h z hz => h z (subset_convexHull ℝ C hz)
  · intro hn z hz
    let u := (n : Lift E).fst
    have hf (x : E) : ⟪(n : Lift E), horizontal (x - y)⟫_ℝ = ⟪u, x⟫_ℝ - ⟪u, y⟫_ℝ := by
      simp [horizontal, u, inner_sub_right]
    rw [hf, sub_nonpos]
    apply convexHull_min (t := {x | ⟪u, x⟫_ℝ ≤ ⟪u, y⟫_ℝ}) _ _ hz
    · intro w hw
      exact sub_nonpos.mp ((hf w) ▸ (hn w hw))
    · exact convex_halfSpace_le (.mk (fun a b => inner_add_right _ _ _)
        (fun r a => real_inner_smul_right _ _ _)) _

theorem centeredCorners_normalCone (C : Finset E) (y : E) :
    (Subtype.val : LiftSphere E → Lift E) ⁻¹' normalConeAtZero (centeredCorners C y) =
      normalCone (convexHull ℝ (C : Set E)) y := by
  rw [normalCone_convexHull]
  ext n
  simp [normalConeAtZero, centeredCorners, normalCone]

/-- The finite configuration after adding the opposite-page tangent vector
has the old normal cone intersected with one more closed hemisphere. -/
theorem centeredCorners_normalCone_insert (C : Finset E) (y : E) (X : Lift E) :
    (Subtype.val : LiftSphere E → Lift E) ⁻¹' normalConeAtZero (insert X (centeredCorners C y)) =
      normalCone (convexHull ℝ (C : Set E)) y ∩ {n | ⟪(n : Lift E), X⟫_ℝ ≤ 0} := by
  rw [← centeredCorners_normalCone]
  ext n
  simp [normalConeAtZero, and_comm]

/-- At an exterior point of the common cube, the comparison for its finite
corner configurations implies the unit-gradient and sign conclusions used at
the facet. The cube can be any polytope presented by its finite corner set. -/
theorem unit_gradient_of_corner_marginal
    [FiniteDimensional ℝ E] [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (C : Finset E) {y e g : E} {r : ℝ} (he : ‖e‖ = 1) (hr : 0 < r) (hg : ‖g‖ ≤ 1)
    (hbelow : ∀ z ∈ C, ⟪e, z - y⟫_ℝ < 0)
    (hcmp : sphereMarginal σ (centeredCorners C y) (horizontal e) ≤
      sphereMarginal σ (insert (liftedDirection g r) (centeredCorners C y)) (horizontal e)) :
    ‖g‖ = 1 ∧ 0 ≤ ⟪e, g⟫_ℝ := by
  apply unit_gradient_of_outward_integral σ C.finite_toSet.isCompact he hr hg hbelow
  simpa only [sphereMarginal, centeredCorners_normalCone, centeredCorners_normalCone_insert,
    normalCone_convexHull, outwardWeight] using hcmp

end CornerCone

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FlatLaw
section
/-! # The flat diagonal law on an arbitrary convex Euclidean patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical RealInnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On every convex Euclidean patch satisfying the diagonal price laws, the
price of a nonempty finite configuration equals its normalized Gaussian mean width. -/
theorem flatDiagonalLaw {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
    (hC : Convex ℝ C) (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S hS := by
  let K := convexHull ℝ (S : Set E)
  have hSK : (S : Set E) ⊆ K := subset_convexHull ℝ (S : Set E)
  have hKC : K ⊆ C := convexHull_min hSC hC
  obtain ⟨i, hrange, hint⟩ := exists_centered_affinePatch (convex_convexHull ℝ (S : Set E))
    (hS.to_set.mono hSK)
  let P := S.preimage i i.injective.injOn
  have himage : P.image i = S := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun _ hx ↦ hrange (hSK hx)
  have h0K : (0 : (affineSpan ℝ K).direction) ∈ i ⁻¹' K := interior_subset hint
  have hup : (↑(insert 0 P) : Set (affineSpan ℝ K).direction) ⊆ i ⁻¹' C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hKC h0K
    · exact hSC (Finset.mem_preimage.mp hx)
  have hh := centeredFlatDiagonalLaw (H.comp_affineIsometry i) (hC.affine_preimage i.toAffineMap)
    (interior_mono (Set.preimage_mono hKC) hint) (insert 0 P) (Finset.mem_insert_self _ _) hup
  have hi : (insert 0 P).image i = insert (i 0) S := by rw [Finset.image_insert, himage]
  have hprice := H.jointlyConvex.price_insert_of_mem_convexHull hC
    (fun _ _ _ h _ ↦ H.monotone h) S hS hSC h0K
  calc
    δ S = δ ((insert 0 P).image i) := by rw [hi, hprice]
    _ = meanWidth (insert 0 P) (Finset.insert_nonempty _ _) := hh
    _ = meanWidth ((insert 0 P).image i) ((Finset.insert_nonempty _ _).image _) :=
      (meanWidth_affineIsometry i _ (Finset.insert_nonempty _ _)).symm
    _ = meanWidth S hS := by
      have hmem : (({i 0} : Finset E) : Set E) ⊆ K := by
        simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact h0K
      simpa only [hi, Finset.union_singleton] using meanWidth_union_of_subset_convexHull hS hmem

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
section
/-! # The flat diagonal law for spectral placement prices

Synchronized geodesic convexity is the geometric input. Monotonicity,
intersecting submodularity, and the triangle semiperimeter upper bound follow
from the evaluations of the concrete tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

theorem IntersectingSubmodular.image_of_monotone {A B : Type*} {δ : Finset B → ℝ}
    (h : IntersectingSubmodular δ) (hmono : Monotone δ) (f : A → B) :
    IntersectingSubmodular (fun S : Finset A ↦ δ (S.image f)) := by
  intro S T hST
  have hsub := Finset.image_inter_subset f S T
  have hi := h (A := S.image f) (B := T.image f) ((hST.image f).mono hsub)
  dsimp only
  rw [Finset.image_union]
  exact (add_le_add_right (hmono hsub) _).trans hi

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)

/-- Joint price convexity for the binary common diagonal along geodesics.
This is the specialization of the cited joint convexity theorem to a placed
diagonal tensor. -/
def JointlyConvexDiagonal : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p q : I → X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    P.price (Raw.diagonal I K (Fin 2)) (fun i ↦ CATZero.segment hX (p i) (q i) t) ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean convex combinations in the patch follow the unique geodesics.
The price of their binary diagonal is therefore jointly convex. -/
theorem jointlyConvexPriceOn_chart (hjoint : P.JointlyConvexDiagonal hX) {C : Set E}
    (hc : Convex ℝ C) {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) :
    JointlyConvexPriceOn C (fun S ↦ P.diagonal (S.image e)) := by
  intro T hT hTC a b ha hb hab
  let : Nonempty T := hT.to_subtype
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hba : 1-b = a := by linarith
  have hcomb (p : T) : CATZero.segment hX (e p.val.1) (e p.val.2) b = e (a • p.val.1 + b • p.val.2) := by
    obtain ⟨hx,hy⟩ := hTC _ p.property
    rw [← hba, ← AffineMap.lineMap_apply_module]
    have hz := hc.lineMap_mem hx hy ht
    symm
    apply CATZero.eq_segment_of_dist hX ht
    · rw [he _ hx _ hz, he _ hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hb]
    · rw [he _ hz _ hy, he _ hx _ hy, dist_comm (AffineMap.lineMap _ _ _), dist_right_lineMap,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h := hjoint (I := T) (fun p ↦ e p.val.1) (fun p ↦ e p.val.2) b ht
  simp only [hcomb, P.price_binaryDiagonal_eq, hba] at h
  have him (f : E × E → E) :
      Finset.univ.image (fun p : T ↦ e (f p.val)) = (T.image f).image e := by
    ext x
    simp
  simpa only [him (fun p ↦ a • p.1 + b • p.2), him Prod.fst, him Prod.snd] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Flat diagonal law on a convex Euclidean patch, from the spectral geometry
inputs for that patch and intersecting submodularity of the ambient diagonal. -/
theorem flatDiagonalLaw_chart_of_submodular
    (hsub : IntersectingSubmodular P.diagonal) (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (htriangle : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
      P.diagonal {e a, e b, e c} = (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    hsub.image_of_monotone P.diagonal_mono e, P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by simpa using (htriangle a ha b hb c hc).le⟩

/-- The flat diagonal law for a genuine spectral price over any field, given
synchronized geodesic convexity of its placed binary diagonal. -/
theorem flatDiagonalLaw_chart (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    P.intersectingSubmodular.image_of_monotone P.diagonal_mono e,
    P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by
      simpa [he a ha b hb, he b hb c hc, he c hc a ha] using
        P.diagonal_triangle_le_half_perimeter (e a) (e b) (e c)⟩

/-- The specialization to a complete Euclidean flat in a spectral space. -/
theorem flatDiagonalLaw_isometry (hjoint : P.JointlyConvexDiagonal hX)
    {e : E → X} (he : Isometry e) (S : Finset E) (hS : S.Nonempty) :
    P.diagonal (S.image e) = meanWidth S hS :=
  P.flatDiagonalLaw_chart hX hjoint convex_univ (fun x _ y _ ↦ he.dist_eq x y)
    S hS (subset_univ _)

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookPriceFlat
section
/-! # The increment on the old page

Independence removes the opposite-page point from the difference of prices.
The flat law on the original chart and invariance of mean width under
translation and isometric embedding then give the required lifted increment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Book

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def horizontalLinearIsometry : E →ₗᵢ[ℝ] Lift E where
  toFun := horizontal
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    change (u + v, (0 : ℝ)) = (u + v, 0 + 0)
    simp
  map_smul' r u := by
    apply WithLp.ofLp_injective 2
    change (r • u, (0 : ℝ)) = (r • u, r • 0)
    simp
  norm_map' v := by simp [horizontal]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem meanWidth_centeredHorizontal (T : Finset E) (hT : T.Nonempty) (y : E) :
    meanWidth (T.image fun z => horizontal (z - y)) (hT.image _) = meanWidth T hT := by
  have h := meanWidth_linearIsometry (horizontalLinearIsometry (E := E))
    (T.image (· + -y)) (hT.image _)
  rw [meanWidth_translate T hT] at h
  change meanWidth ((T.image (· + -y)).image horizontal) _ = _ at h
  simpa only [Finset.image_image, Function.comp_def, sub_eq_add_neg] using h

/-- The finite old configuration includes the center `y`, the points of `C`
in the chart, and the point `x` in the other page. -/
def oldConfiguration {X : Type*} (c : E → X) (x : X) (C : Finset E) (y : E) : Finset X :=
  insert x ((insert y C).image c)

/-- The `hflat` identity of the outward increment. The additive constant
`k` is the price of adjoining `x` over the corners, independent of the
other chart sites by equation `eq:book-independence`. -/
theorem price_increment_on_old_page {X : Type*}
    (δ : Finset X → ℝ) (c : E → X) (x : X) {U : Set E} (C : Finset E) (k : ℝ)
    (hC : (C : Set E) ⊆ U)
    (hflat : ∀ T : Finset E, ∀ hT : T.Nonempty, (T : Set E) ⊆ U →
      δ (T.image c) = meanWidth T hT)
    (hind : ∀ T : Finset E, C ⊆ T → (T : Set E) ⊆ U →
      δ (insert x (T.image c)) = δ (T.image c) + k)
    (y e : E) (h : ℝ) (hy : y ∈ U) (hz : y + h • e ∈ U) :
    δ (insert (c (y + h • e)) (oldConfiguration c x C y)) - δ (oldConfiguration c x C y) =
      meanWidth (insert (h • horizontal e) (centeredCorners C y)) (Finset.insert_nonempty _ _) -
        meanWidth (centeredCorners C y) (Finset.insert_nonempty _ _) := by
  let T := insert y C
  let z := y + h • e
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hCT : C ⊆ T := Finset.subset_insert _ _
  have hTU : (T : Set E) ⊆ U := by simpa [T] using Set.insert_subset hy hC
  have hzU : (↑(insert z T) : Set E) ⊆ U := by simpa only [Finset.coe_insert] using Set.insert_subset hz hTU
  have hOld := hind T hCT hTU
  have hNew := hind (insert z T) (hCT.trans (Finset.subset_insert _ _)) hzU
  have hW := meanWidth_centeredHorizontal T hT y
  have hW' := meanWidth_centeredHorizontal (insert z T) (Finset.insert_nonempty _ _) y
  have hA : T.image (fun w => horizontal (w - y)) = centeredCorners C y := by
    simpa only [T, Finset.image_insert, sub_self] using
      show insert (horizontal (0 : E)) (C.image fun w => horizontal (w - y)) = centeredCorners C y from rfl
  have hB : (insert z T).image (fun w => horizontal (w - y)) =
      insert (h • horizontal e) (centeredCorners C y) := by
    rw [Finset.image_insert, hA]
    congr 1
    change horizontal (y + h • e - y) = h • horizontal e
    simp [horizontal, ← WithLp.toLp_smul]
  rw [show meanWidth (centeredCorners C y) (Finset.insert_nonempty _ _) = meanWidth T hT by
    simpa only [hA] using hW]
  rw [show meanWidth (insert (h • horizontal e) (centeredCorners C y)) (Finset.insert_nonempty _ _) =
      meanWidth (insert z T) (Finset.insert_nonempty _ _) by simpa only [hB] using hW']
  rw [← hflat T hT hTU, ← hflat (insert z T) (Finset.insert_nonempty _ _) hzU]
  change δ (insert (c z) (insert x (T.image c))) - δ (insert x (T.image c)) = _
  rw [Finset.insert_comm, ← Finset.image_insert, hOld, hNew]
  ring

variable {X : Type*}

/-- The contracted configuration at fraction `t`, based at the chart point `y`. -/
def contractedSites (γ : X → X → ℝ → X) (y : X) (P : Finset X) (t : ℝ) : Finset X :=
  insert y (P.image fun q => γ y q t)

/-- Contracting occupied sites toward an occupied center costs nothing to
adjoin. Each contraction lies between two of the original sites. -/
theorem price_union_contractedSites (δ : Finset X → ℝ) (γ : X → X → ℝ → X)
    (hseg : ∀ (T : Finset X) (u v : X), u ∈ T → v ∈ T → ∀ t ∈ Icc (0 : ℝ) 1,
      δ (insert (γ u v t) T) = δ T)
    (P : Finset X) {y : X} (hy : y ∈ P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    δ (P ∪ contractedSites γ y P t) = δ P := by
  have h (T : Finset X) (hT : T ⊆ P) : δ (P ∪ T.image (fun q => γ y q t)) = δ P := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T _ ih =>
      rw [Finset.image_insert, Finset.union_insert, hseg _ y q
        (Finset.mem_union_left _ hy)
        (Finset.mem_union_left _ (hT (Finset.mem_insert_self _ _))) _ ht]
      exact ih ((Finset.subset_insert _ _).trans hT)
  unfold contractedSites
  rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hy)]
  exact h P (Finset.Subset.refl _)

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookTangentMarginal
section
/-!
# The contracted configurations in the tangent hull

The original points at fraction `hM` toward the corners and toward `x` have
bounded representatives in the rescaled ultralimit. The flat law on the
Euclidean hull computes the two limits of their diagonal prices, before and
after adjoining the point displaced by `he`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace Classical

private theorem image_univ_subtype {U V : Type*} (T : Finset U) (f : U → V) :
    (Finset.univ.image fun p : T ↦ f p.val) = T.image f := by
  ext v
  simp

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace (Lift E)]

/-- The contraction of the occupied center, all corners, and the opposite
point realizes the width increment in `eq:book-marginal`. The flat-law
hypothesis applies to finite configurations in isometrically embedded
Euclidean apex hulls of the limiting price. -/
theorem tendsto_contractedSites_widthIncrement (hX : CATZero X) (ω : Ultrafilter ℕ)
    (hω : (ω : Filter ℕ) ≤ atTop) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X) (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y)
    (C : Finset E) (hC : (C : Set E) ⊆ U) (e : E) {M : ℝ} (hM : 0 ≤ M)
    (δ : Finset X → ℝ) (hz : ∀ p, δ {p} = 0) (hmove : DiagonalTransport δ)
    (hflat : ∀ (a : E) (H : ℝ) (F : flatApexHull a H → Blowup ω hs (φ y)), Isometry F →
      ∀ (V : Finset (flatApexHull a H)) (hV : V.Nonempty),
      blowupDiagonal ω hs (φ y) δ (V.image F) = meanWidth (V.image Subtype.val) (hV.image _)) :
    let S := insert (liftedDirection g (dist (φ y) x)) (centeredCorners C y)
    Tendsto (fun n ↦
      let A := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
      (δ (insert (φ (y + s n • e)) A) - δ A) / s n) (ω : Filter ℕ)
      (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M)) := by
  let Xy := liftedDirection g (dist (φ y) x)
  let A := M • Xy
  let B := flatApexHull A.fst A.snd
  let apex : B := ⟨A, flatApexHull_apex_mem _ _⟩
  let base (v : E) : B := ⟨horizontal v, flatApexHull_base_mem _ _ _⟩
  let ray := raySection (φ := φ) (y := y) ω hs hX x hM
  let page := pageSection ω hs hφ hy
  obtain ⟨F, hF, hbase, hapex⟩ := exists_tangentHull_isometry ω hs hφ hy hX x hM hω h₀ hg
  let Pair := BlowupSection ω hs (φ y) × B
  let horizontalPair (v : E) : Pair := (page v, base v)
  let rayPair : Pair := (ray, apex)
  let R : Finset Pair := insert rayPair (insert (horizontalPair 0)
    (C.image (fun z ↦ horizontalPair (M • (z - y)))))
  let S := insert Xy (centeredCorners C y)
  let raw (n : ℕ) (p : Pair) := (p.1.val n).val
  let coords (p : Pair) : Lift E := p.2.val
  have paired (p : Pair) (hp : p ∈ insert (horizontalPair e) R) : MetricLimit.point p.1 = F p.2 := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (hbase e).symm
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hapex.symm
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (hbase 0).symm
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hbase _).symm
  have limit (T : Finset Pair) (hT : T.Nonempty) (hsub : T ⊆ insert (horizontalPair e) R) :
      Tendsto (fun n ↦ δ (T.image (raw n)) / s n) (ω : Filter ℕ)
        (𝓝 (meanWidth (T.image coords) (hT.image _))) := by
    let := hT.to_subtype
    let z (p : T) := p.val.1
    have hc := tendsto_blowupDiagonal ω hs (φ y) δ hz hmove.finite z
    have hl : (Finset.univ.image fun p : T ↦ MetricLimit.point (z p)) = (T.image Prod.snd).image F := by
      rw [Finset.image_image, ← image_univ_subtype T (F ∘ Prod.snd)]
      exact Finset.image_congr fun p _ ↦ paired p.val (hsub p.prop)
    rw [hl, hflat _ _ F hF _ (hT.image Prod.snd)] at hc
    have heval (n : ℕ) :
        Finset.univ.image (fun i ↦ ((z i).val n).val) = T.image (raw n) :=
      image_univ_subtype T (raw n)
    simpa only [heval, Finset.image_image, Function.comp_def, coords] using hc
  have hnR : R.Nonempty := Finset.insert_nonempty _ _
  let Cₙ (n : ℕ) := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
  have rawEq : ∀ᶠ n in atTop, R.image (raw n) = Cₙ n := by
    have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
    filter_upwards [eventually_raySection (φ := φ) (y := y) ω hs hX x hM h₀,
      eventually_pageSection ω hs hφ hy h₀ (0 : E),
      (C.eventually_all).mpr (fun z hz ↦ eventually_pageSection_segment ω hs hφ hy hX
        hM h₀ (hC hz)), hscale.eventually_lt_const zero_lt_one] with n hr hc hz hn
    have hself : CATZero.segment hX (φ y) (φ y) (s n * M) = φ y :=
      dist_eq_zero.mp (by rw [dist_comm, CATZero.segment_left hX _ _
        ⟨mul_nonneg (hs n).le hM, hn.le⟩, dist_self, mul_zero])
    simp only [raw, R, Cₙ, contractedSites, oldConfiguration, Finset.image_insert,
      Finset.image_image, Function.comp_def, rayPair, horizontalPair, ray, page, hr, hc,
      smul_zero, add_zero, hself]
    rw [Finset.image_congr hz]
    simp [Finset.insert_comm]
  have Rcoords : R.image coords = S.image (M • ·) := by
    simp only [coords, R, S, Finset.image_insert, Finset.image_image, Function.comp_def,
      centeredCorners, horizontalPair, rayPair, base, apex, A, smul_zero]
    have hzero : horizontal (0 : E) = 0 := rfl
    have hsm (z : E) : horizontal (M • z) = M • horizontal z := by
      apply (WithLp.equiv 2 _).injective
      exact Prod.ext rfl (by simp [horizontal])
    simp only [hzero, hsm]
  have rc := limit R hnR (Finset.subset_insert (horizontalPair e) R)
  have re := limit (insert (horizontalPair e) R) (Finset.insert_nonempty _ _) (Finset.Subset.refl _)
  have he : (insert (horizontalPair e) R).image coords = insert (horizontal e) (S.image (M • ·)) := by
    rw [Finset.image_insert, Rcoords]
  simp only [he, Rcoords] at rc re
  have hwidth : meanWidth (insert (horizontal e) (S.image (M • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (M • ·)) ((Finset.insert_nonempty _ _).image _) =
      widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M := by
    unfold widthIncrement
    congr!
  have hw := re.sub rc
  rw [hwidth] at hw
  apply hw.congr'
  filter_upwards [hω rawEq, hω (eventually_pageSection ω hs hφ hy h₀ e)] with n hr hpe
  simp only [Finset.image_insert, hr, raw, horizontalPair, page, hpe, Cₙ, sub_div]

/-- The contracted limit for the actual spectral-space diagonal follows from
the flat law on convex Euclidean hulls over the same field. -/
theorem spectral_contractedSites_widthIncrement {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (hX : CATZero X) (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X) (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y)
    (C : Finset E) (hC : (C : Set E) ⊆ U) (e : E) {M : ℝ} (hM : 0 ≤ M)
    (hflat : ∀ (a : E) (H : ℝ) (Q : SpectralPlacementPrices K (flatApexHull a H))
      (T : Finset (flatApexHull a H)) (hT : T.Nonempty),
      Q.diagonal T = meanWidth (T.image Subtype.val) (hT.image _)) :
    let S := insert (liftedDirection g (dist (φ y) x)) (centeredCorners C y)
    Tendsto (fun n ↦
      let A := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
      (P.diagonal (insert (φ (y + s n • e)) A) - P.diagonal A) / s n) (ω : Filter ℕ)
      (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M)) := by
  apply tendsto_contractedSites_widthIncrement hX ω hω hs h₀ hφ hy x hg C hC e hM
    P.diagonal P.diagonal_singleton (fun _ ↦ P.diagonal_transport)
  intro a H F hF V hV
  rw [blowupDiagonal_spectralPrices _ _ _ _ _ (hV.image F),
    ← SpectralPlacementPrices.diagonal_pullback _ F hF]
  exact hflat a H _ V hV

/-- On an isometrically embedded Euclidean hull, the field's spectral diagonal
has its normalized width over every field. Geodesic convexity is inherited
from the original price before rescaling. -/
theorem blowupDiagonal_flatApexHull {X E K : Type} [Field K] [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Lift E)] [BorelSpace (Lift E)]
    (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)
    (a : E) (H : ℝ) (F : flatApexHull a H → Blowup ω hs o) (hF : Isometry F)
    (V : Finset (flatApexHull a H)) (hV : V.Nonempty) :
    blowupDiagonal ω hs o P.diagonal (V.image F) = meanWidth (V.image Subtype.val) (hV.image _) := by
  let Q := blowupSpectralPrices ω hs o P
  let hB := blowup_catZero hX ω hs o
  have hQ : Q.JointlyConvexDiagonal hB := fun x y t ht ↦
    blowupSpectralPrices_jointConvex ω hs o P hX _ hjoint x y ht
  let C := flatApexHull a H
  let f (v : Lift E) := if h : v ∈ C then F ⟨v, h⟩ else F ⟨_, flatApexHull_apex_mem a H⟩
  have hf (v : C) : f v.val = F v := dite_eq_left v.prop
  have hd (v : Lift E) (hv : v ∈ C) (w : Lift E) (hw : w ∈ C) :
      dist (f v) (f w) = dist v w := by
    rw [hf ⟨v,hv⟩, hf ⟨w,hw⟩, hF.dist_eq]; rfl
  have hVC : (↑(V.image Subtype.val) : Set (Lift E)) ⊆ C := by
    rintro _ hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact v.prop
  rw [blowupDiagonal_spectralPrices _ _ _ _ _ (hV.image F)]
  have h := Q.flatDiagonalLaw_chart hB hQ (convex_convexHull _ _) hd
    (V.image Subtype.val) (hV.image _) hVC
  simpa only [Finset.image_image, Function.comp_def, hf] using h

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookFacetPrice
section
/-!
# Outward comparison for a doubled cube

The old increment is computed in page coordinates, and contracted placements
have limiting prices in the tangent hull. These data give the normal-cone
inequality required by the cross-distance theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Classical

variable {X : Type*}

private theorem evaluate_insert_congr {V A : Type*}
    (f : (T : Finset V) → T.Nonempty → A) {d₁ d₂ : DecidableEq V} {v : V} {T : Finset V}
    {h₁ : (@insert V _ (@Finset.instInsert V d₁) v T).Nonempty}
    {h₂ : (@insert V _ (@Finset.instInsert V d₂) v T).Nonempty} :
    f (@insert V _ (@Finset.instInsert V d₁) v T) h₁ =
      f (@insert V _ (@Finset.instInsert V d₂) v T) h₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

section Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 700000 in
/-- At each exterior differentiability point, the tangent price is the limiting
price of the configurations at fractions `hM`, divided by `h`. The flat page
law, corner independence and the segment property then yield
`FacetOutwardComparison` for the chart's distance to the fixed opposite point. -/
theorem facetOutwardComparison_of_contracted_prices [MetricSpace X]
    (δ : Finset X → ℝ) (γ : X → X → ℝ → X) (c : E → X) (x : X) (i : ι)
    (b : LiftSphere E)
    (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T : Finset X⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hseg : ∀ (T : Finset X) (u v : X), u ∈ T → v ∈ T → ∀ t ∈ Icc (0 : ℝ) 1,
      δ (insert (γ u v t) T) = δ T)
    (hflat : ∀ T : Finset E, ∀ hT : T.Nonempty, (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image c) = meanWidth T hT)
    (k : ℝ) (hind : ∀ T : Finset E, coordinateCubeCorners ι 1 ⊆ T →
      (T : Set E) ⊆ coordinateCube ι 2 → δ (insert x (T.image c)) = δ (T.image c) + k)
    {J : Type*} {l : Filter J} [l.NeBot] (h : J → ℝ) (hh : Tendsto h l (𝓝[>] 0))
    (htangent : ∀ y ∈ interior (coordinateCube ι 2), 1 < y i → 0 < dist (c y) x →
      DifferentiableAt ℝ (fun w => dist (c w) x) y → ∀ M > 0,
      let e := EuclideanSpace.single i (1 : ℝ)
      let P := oldConfiguration c x (coordinateCubeCorners ι 1) y
      let Xy := liftedDirection (gradient (fun w => dist (c w) x) y) (dist (c y) x)
      let S := insert Xy (centeredCorners (coordinateCubeCorners ι 1) y)
      Tendsto (fun j =>
        let A := contractedSites γ (c y) P (h j * M)
        (δ (insert (c (y + h j • e)) A) - δ A) / h j) l
        (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M))) :
    FacetOutwardComparison (widthSphereMeasure b) i (fun w => dist (c w) x) := by
  intro y hy hyi hpos hdiff
  let C := coordinateCubeCorners ι 1
  let e := EuclideanSpace.single i (1 : ℝ)
  let P := oldConfiguration c x C y
  let Xy := liftedDirection (gradient (fun w => dist (c w) x) y) (dist (c y) x)
  have hC : (C : Set E) ⊆ coordinateCube ι 2 := by
    refine Subset.trans ?_ (coordinateCube_one_subset_interior_two.trans interior_subset)
    rw [← convexHull_coordinateCubeCorners (ι := ι) (show 0 ≤ (1 : ℝ) by norm_num)]
    exact subset_convexHull _ _
  have hh0 : Tendsto h l (𝓝 0) := (tendsto_nhdsWithin_iff.mp hh).1
  have hfn : Tendsto (fun j => y + h j • e) l (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (hh0.smul (tendsto_const_nhds (x := e)))
  have hlimit := sphereMarginal_le_with_tangent b δ hsub hmono h hh P
    (fun j => c (y + h j • e)) (fun M j => contractedSites γ (c y) P (h j * M))
    (S := centeredCorners C y) (zero_mem_centeredCorners C y) (horizontal e) Xy
    (by
      filter_upwards [hfn (mem_interior_iff_mem_nhds.mp hy)] with j hz
      refine (price_increment_on_old_page δ c x C k hC hflat hind y e (h j)
        (interior_subset hy) hz).trans ?_
      apply congrArg (· - meanWidth (centeredCorners C y) ⟨0, zero_mem_centeredCorners C y⟩)
      exact evaluate_insert_congr (fun T hT => meanWidth T hT))
    (by
      intro M hM
      have hprod : Tendsto (fun j => h j * M) l (𝓝 0) := by
        simpa using hh0.mul_const M
      filter_upwards [hprod (Iio_mem_nhds (zero_lt_one' ℝ)), hh.eventually self_mem_nhdsWithin]
        with j hj hp
      refine ⟨Finset.insert_nonempty _ _, price_union_contractedSites δ γ hseg _ ?_
        ⟨mul_nonneg (le_of_lt (show 0 < h j from hp)) hM.le, le_of_lt hj⟩⟩
      simp [P, oldConfiguration])
    (by
      intro M hM
      have hl := htangent y hy hyi hpos hdiff M hM
      convert hl using 2
      exact evaluate_insert_congr (fun T hT => widthIncrement T hT (horizontal e) M))
  rw [sphereMarginal_insert] at hlimit
  simpa only [sphereMarginal, centeredCorners_normalCone, C,
    convexHull_coordinateCubeCorners (zero_le_one' ℝ), outwardWeight, Xy, e] using hlimit

end Chart
end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacedDiagonal
section
/-! # From normalized finite relocation to synchronized diagonal convexity

All three placements of a binary diagonal and all wires measuring the
individual motions are evaluated by one common normalized spectral point.
The finite alphabet may list the same metric site more than once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction Set
open scoped Classical

section

/-- The synchronized diagonal case of finite many-index relocation. -/
def SiteTensor.RawDiagonalJointConvexity (K : Type*) [Field K] : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} J K → _ → Prop))
    (c : ℝ), 0 < c → ∀ (r : ℕ) [NeZero r] (a z b : Fin r → J) (t : ℝ),
    t ∈ Icc (0 : ℝ) 1 →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (a i) = t * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (b i) = (1-t) * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group z) ≤
      (1-t) * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group a) +
      t * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group b)

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

/-- A common fraction of the endpoint distance at every mark gives the
synchronized bound. No ambient geodesic selection is needed. -/
theorem price_binaryDiagonal_le_of_fraction (P : SpectralPlacementPrices K X)
    (hraw : RawDiagonalJointConvexity K) {I : Type} [Fintype I] [Nonempty I] (p m q : I → X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, dist (m i) (p i) = t * dist (p i) (q i))
    (hq : ∀ i, dist (m i) (q i) = (1-t) * dist (p i) (q i)) :
    P.price (Raw.diagonal I K (Fin 2)) m ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q := by
  let r := Fintype.card I
  let : NeZero r := ⟨Fintype.card_ne_zero⟩
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  let points (v : Fin r × Fin 3) := ![p (e v.1), m (e v.1), q (e v.1)] v.2
  let atLabel (k : Fin 3) (j : Fin r) : Fin r × Fin 3 := (j, k)
  let T := Raw.diagonal (Fin r) K (Fin 2)
  have hrelabel (v : I → X) : P.price T (v ∘ e) = P.price (Raw.diagonal I K (Fin 2)) v := by
    rw [P.price_binaryDiagonal_eq, P.price_binaryDiagonal_eq,
      ← Finset.image_image, Finset.image_univ_equiv]
  rw [← hrelabel m, ← hrelabel p, ← hrelabel q]
  change P.price T (points ∘ atLabel 1) ≤
    (1-t) * P.price T (points ∘ atLabel 0) + t * P.price T (points ∘ atLabel 2)
  rcases P.zero_or_common_group_price points with hzero | ⟨φ, c, hc, hprice⟩
  · simp only [hzero, mul_zero, add_zero, le_refl]
  · have hd (x y : Fin r × Fin 3) : rawWireDistance φ c x y = dist (points x) (points y) :=
      (hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]).symm.trans (P.wire _)
    simp only [hprice]
    apply hraw φ c hc r (atLabel 0) (atLabel 1) (atLabel 2) t ht
    · intro i
      rw [hd, hd]
      change dist (m (e i)) (p (e i)) = t * dist (p (e i)) (q (e i))
      exact hp (e i)
    · intro i
      rw [hd, hd]
      exact hq (e i)

/-- Normalized finite-site relocation gives synchronized geodesic convexity
for a placed binary diagonal with any nonempty finite index set. -/
theorem jointlyConvexDiagonal_of_raw (P : SpectralPlacementPrices K X) (hX : CATZero X)
    (hraw : RawDiagonalJointConvexity K) : P.JointlyConvexDiagonal hX := by
  intro I _ _ p q t ht
  apply P.price_binaryDiagonal_le_of_fraction hraw p _ q t ht
  · intro i
    rw [dist_comm]
    exact CATZero.segment_left hX _ _ ht
  · exact fun i ↦ CATZero.segment_right hX _ _ ht

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookOutward
section
/-! # The outward sphere comparison from the doubled cubes

The equalities on the corner diagonals give independence. The tangent
construction and the flat law on its Euclidean hull compute the contracted
price limits required for the opposite-page distance function.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology Classical

/-- The flat diagonal law for finite placements on the Euclidean hull of the
tangent flat and the opposite-page apex. -/
def TangentHullWidth (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace (Lift V)] [MetricSpace X]
    (δ : Finset X → ℝ) (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (p : X) : Prop :=
  ∀ (a : V) (H : ℝ) (F : flatApexHull a H → Blowup ω hs p), Isometry F →
    ∀ (T : Finset (flatApexHull a H)) (hT : T.Nonempty),
      blowupDiagonal ω hs p δ (T.image F) = meanWidth (T.image Subtype.val) (hT.image _)

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 600000 in
/-- The outward comparison for an opposite point of a doubled chart.
The flat diagonal law is used on the two original cubes and on the isometric
Euclidean apex hulls at points of the second cube. -/
theorem facetOutwardComparison_of_doubled_cube_prices
    (δ : Finset X → ℝ) (hX : CATZero X) (b c : E → X) (i : ι) (v₀ : LiftSphere E)
    (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hpair : ∀ u v : X, δ {u, v} = dist u v) (hmove : DiagonalTransport δ)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hflatb : ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image b) = meanWidth T hT)
    (hflatc : ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image c) = meanWidth T hT)
    (hboth : δ ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    (hflatTangent : ∀ y ∈ interior (coordinateCube ι 2), 1 < y i →
      TangentHullWidth E X δ ω hs (c y))
    {z : E} (hz : z ∈ coordinateCube ι 2) :
    FacetOutwardComparison (widthSphereMeasure v₀) i (fun w => dist (c w) (b z)) := by
  have hs' : Tendsto s (ω : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀.mono_left hω, Eventually.of_forall hs⟩
  have hcorn : (coordinateCubeCorners ι 1 : Set E) ⊆ coordinateCube ι 2 := by
    refine Subset.trans ?_ (coordinateCube_one_subset_interior_two.trans interior_subset)
    rw [← convexHull_coordinateCubeCorners (ι := ι) (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  apply facetOutwardComparison_of_contracted_prices δ (CATZero.segment hX) c (b z) i v₀ hsub
    hmono (price_insert_catZero_segment hX hsub hmono hpair) hflatc
    (δ (insert (b z) ((coordinateCubeCorners ι 1).image b)) - δ ((coordinateCubeCorners ι 1).image b))
    (fun _ hCT hT => opposite_tip_price_of_corner_prices hsub hmono b c hbc hflatb hflatc hboth hz hCT hT)
    s hs'
  intro y hy hyi _ hdiff M hM
  have hl := tendsto_contractedSites_widthIncrement hX ω hω hs h₀ hc
    (mem_interior_iff_mem_nhds.mp hy) (b z) hdiff.hasGradientAt
    (coordinateCubeCorners ι 1) hcorn (EuclideanSpace.single i (1 : ℝ)) hM.le δ
    (fun p => by simpa using hpair p p) hmove (hflatTangent y hy hyi)
  dsimp only at hl ⊢
  convert hl using 2
  congr!

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralBookOutward
section
/-!
# Outward comparison for spectral placement prices

We specialize the two-cube calculation to actual prices in a field. The
geometric price input of Proposition `prop:plane` is joint convexity.
The flat law for the charts and the tangent hulls follows from it.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open HyperbolicObstruction Filter Set Book
open scoped Topology Classical

variable {K X ι : Type} [Field K] [MetricSpace X] [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 500000 in
/-- The outward comparison in the proof of the book theorem, for a spectral
space over any field. The outer corners have the price supplied by doubling. -/
theorem spectral_facetOutwardComparison
    (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (b c : E → X) (i : ι) (v₀ : LiftSphere E)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hboth : P.diagonal ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {z : E} (hz : z ∈ coordinateCube ι 2) :
    FacetOutwardComparison (widthSphereMeasure v₀) i (fun w => dist (c w) (b z)) := by
  let C := coordinateCube ι 2
  have hC : Convex ℝ C := convex_coordinateCube (by norm_num)
  have flat (e : E → X) (he : ∀ u ∈ C, ∀ v ∈ C, dist (e u) (e v) = dist u v) :
      ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ C →
        P.diagonal (T.image e) = meanWidth T hT := by
    exact P.flatDiagonalLaw_chart hX hjoint hC he
  apply facetOutwardComparison_of_doubled_cube_prices P.diagonal hX b c i v₀ P.intersectingSubmodular
    (fun _ _ _ h => P.diagonal_mono h) P.diagonal_pair (fun _ => P.diagonal_transport)
    hc hbc (flat b hb) (flat c hc) hboth ω hω s hs h₀ _ hz
  intro y _ _ a H F hF T hT
  exact blowupDiagonal_flatApexHull P hX hjoint ω hs (c y) a H F hF T hT

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralBookConstruction
section
/-!
# Opening the third page from doubled spectral cubes

The corner price supplied by doubling gives the outward comparison at every
exterior differentiability point. The distance formula identifies the bounded
slabs, and integer magnifications give spectral prices on the entire book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open Filter Set MeasureTheory HyperbolicObstruction Book
open scoped Topology Classical

variable {K X ι : Type} [Field K] [MetricSpace X] [Fintype ι] [DecidableEq ι]

variable (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (b c : (EuclideanSpace ℝ (Option ι)) → X)
    (hb : ∀ u ∈ coordinateCube (Option ι) 2, ∀ v ∈ coordinateCube (Option ι) 2,
      dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube (Option ι) 2, ∀ v ∈ coordinateCube (Option ι) 2,
      dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube (Option ι) 1).EqOn b c)
    (hboth : P.diagonal ((coordinateCubeCorners (Option ι) 2).image b ∪
      (coordinateCubeCorners (Option ι) 2).image c) = 3 * innerCubeWidth (Option ι))

include P hX hjoint b c hb hc hbc hboth

/-- From the two doubled charts with their combined corner price, obtain
spectral prices over the same field on the full three-page book. -/
theorem exists_book_prices_of_doubled_cubes :
    Nonempty (SpectralPlacementPrices K (Book (EuclideanSpace ℝ ι))) := by
  let e : (EuclideanSpace ℝ (Option ι)) := EuclideanSpace.single none 1
  let v₀ : LiftSphere (EuclideanSpace ℝ (Option ι)) := ⟨horizontal e, mem_sphere_zero_iff_norm.mpr (by simp [e, horizontal])⟩
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hcmp (p : (EuclideanSpace ℝ (Option ι))) (hp : p ∈ upperUnitCubeFacet none)
      (_ : ∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      FacetOutwardComparison (widthSphereMeasure v₀) none (fun w => dist (c w) (b (p + r • e))) := by
    exact spectral_facetOutwardComparison (ι := Option ι) (z := p + r • e)
      P hX hjoint b c none v₀ hb hc hbc hboth ω
      (Ultrafilter.of_le atTop) s hs tendsto_one_div_add_atTop_nhds_zero_nat
      (outward_tip_mem_coordinateCube_two hp ⟨hr.1.le, hr.2⟩)
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison (widthSphereMeasure v₀)
    (isCAT0_of_catZero hX) hb hc hbc hcmp
  exact ⟨P.bookOfIsometry f hf⟩

/-- The two-dimensional case supplies actual spectral prices on the scalar-spine
book used in the rectangular matrix multiplication argument. -/
theorem exists_planarBook_prices_of_doubled_squares [Unique ι] :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨Q⟩ := exists_book_prices_of_doubled_cubes P hX hjoint b c hb hc hbc hboth
  exact ⟨Q.pullback (planarBookEquiv ι) (planarBookEquiv ι).isometry⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridSpectralLimit
section
/-! # The two doubled cubes with their spectral prices

The placements selected on the finite grids induce two isometric cube charts
in the pointed ultralimit, with mean-width prices on each chart and price
three times the inner cube width on their combined outer corners.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter Set HyperbolicObstruction
open scoped Topology Classical

section

variable {F ι Y : Type} [Field F] [Fintype ι] [MetricSpace Y]

/-- The two cube charts used in the slab comparison, with the canonical
binary diagonal of the ambient spectral space. -/
structure SpectralCubeCharts (ι : Type) [Fintype ι] (P : SpectralPlacementPrices F Y) where
  chart : Bool → EuclideanSpace ℝ ι → Y
  dist_eq : ∀ k, ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2,
    dist (chart k x) (chart k y) = dist x y
  agree : (coordinateCube ι 1).EqOn (chart false) (chart true)
  width : ∀ k (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
    (S : Set _) ⊆ coordinateCube ι 2 → P.diagonal (S.image (chart k)) = meanWidth S hS
  corner_union : P.diagonal ((coordinateCubeCorners ι 2).image (chart false) ∪
    (coordinateCubeCorners ι 2).image (chart true)) = 3 * innerCubeWidth ι

namespace SpectralCubeCharts

variable {P : SpectralPlacementPrices F Y} (C : SpectralCubeCharts ι P)

/-- The diagonal independence equation in the actual ambient spectral space. -/
theorem independence (L N : Finset (EuclideanSpace ℝ ι))
    (hL : (L : Set _) ⊆ coordinateCube ι 2) (hN : (N : Set _) ⊆ coordinateCube ι 2) :
    let K := (coordinateCubeCorners ι 1).image (C.chart false)
    P.diagonal (K ∪ L.image (C.chart false) ∪ N.image (C.chart true)) =
      P.diagonal (K ∪ L.image (C.chart false)) + P.diagonal (K ∪ N.image (C.chart true)) -
      P.diagonal K :=
  doubled_cube_diagonal_independence P.intersectingSubmodular (fun _ _ _ h ↦ P.diagonal_mono h)
    _ _ C.agree (C.width false) (C.width true) C.corner_union L N hL hN

end SpectralCubeCharts

variable {X : ℕ → Type} [∀ n, MetricSpace (X n)]

/-- Joint convexity of the binary-diagonal tensor passes to the full spectral
structure of the pointed metric ultralimit. -/
theorem SpectralPlacementPrices.metricLimit_jointlyConvexDiagonal
    (U : Ultrafilter ℕ) (Q : ∀ n, SpectralPlacementPrices F (X n)) {o : ∀ n, X n}
    (hX : ∀ n, CATZero (X n)) (hQ : ∀ n, (Q n).JointlyConvexDiagonal (hX n)) :
    (metricLimit (o := o) U Q).JointlyConvexDiagonal (MetricLimit.catZero hX) := by
  intro I _ _ p q t ht
  let D := SiteTensor.Raw.diagonal I F (Fin 2)
  have eq (v : I → MetricLimit.Space (U := U) (o := o)) :
      (metricLimit U Q).price D v = metricLimitPrice (fun n ↦ (Q n).price D) v := by
    choose r hr using fun i ↦ SeparationQuotient.surjective_mk (v i)
    have he : MetricLimit.point ∘ r = v := funext hr
    rw [← he]
    exact tendsto_nhds_unique (metricLimit_price_tendsto U Q D r)
      (tendsto_metricLimitPrice _ _ (fun n ↦ (Q n).collapsed D) (fun n ↦ (Q n).transport D) r)
  change (metricLimit U Q).price D _ ≤ (1 - t) * (metricLimit U Q).price D p +
    t * (metricLimit U Q).price D q
  simpa only [eq] using! (metricLimitPrice_jointConvex hX _ (fun n ↦ (Q n).price D)
    (fun n ↦ (Q n).collapsed D) (fun n ↦ (Q n).transport D) (fun n ↦ hQ n) p q ht)

namespace RealizedGridDoubling

variable {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} {Q : ∀ n, SpectralPlacementPrices F (X n)}

/-- The realized finite doubling yields the two cube charts inside the
spectral ultralimit of the very same finite configurations. -/
def spectralCubeCharts (G : RealizedGridDoubling H Q)
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n)) :
    SpectralCubeCharts ι (SpectralPlacementPrices.metricLimit (o := fun n ↦ G.place n gridCenter) U Q) := by
  let P := G.gridPrices hflat (fun n _ _ _ h ↦ (Q n).diagonal_mono h) (fun n ↦ (Q n).intersectingSubmodular)
  exact {
    chart := P.family.chart U
    dist_eq := fun k _ hx _ hy ↦ P.family.chart_dist U hU k hx hy
    agree := P.family.charts_agree U hU hX
    width := fun k S hS hc ↦ (SpectralPlacementPrices.metricLimit_diagonal U Q _).trans
      (P.chart_width hU k S hS hc)
    corner_union := (SpectralPlacementPrices.metricLimit_diagonal U Q _).trans
      (P.chart_corner_union_price U) }

end RealizedGridDoubling
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridCubeConstruction
section
/-! # Construction of the two doubled spectral cubes

Starting from Euclidean flat prices, extend each finite configuration selected
by doubling to a CAT(0) spectral space. Their pointed ultralimit contains both
charts and retains joint diagonal convexity and all marked corner prices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter HyperbolicObstruction

section

variable {F ι : Type} [Field F] [Fintype ι] [Nonempty ι]

/-- The doubled cube charts with their common inner cube and mixed outer
corner price, in a CAT(0) spectral space over the original field. -/
theorem exists_spectralCubeCharts_of_flat (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (extendPrice : ∀ (A : FinitePriceSpace F), Nonempty A.carrier →
      ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y),
        CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q))
    (hjoint : ∀ {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY) :
    ∃ (Y : Type) (_ : MetricSpace Y) (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι P) := by
  obtain ⟨X, m, Q, hX, ⟨G⟩⟩ := exists_catZero_realizedGridDoubling H hflat extendPrice
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let o n := G.place n gridCenter
  let P := SpectralPlacementPrices.metricLimit (o := o) U Q
  refine ⟨MetricLimit.Space (U := U) (o := o), inferInstance, P, MetricLimit.catZero hX, ?_, ?_⟩
  · exact SpectralPlacementPrices.metricLimit_jointlyConvexDiagonal U Q hX (fun n ↦ hjoint (Q n) (hX n))
  · exact ⟨G.spectralCubeCharts hflat U (Ultrafilter.of_le _) hX⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridCubeExtension
section
/-! # The geometric hypotheses for opening two cubes

A finite midpoint extension suffices for the complete geodesic enlargement.
When all complete geodesic spectral spaces are CAT(0), this gives the two
charts, and joint convexity gives the flat-law hypothesis of the construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction
section

/-- Real inner product spaces satisfy the squared-distance CAT(0) comparison with equality. -/
theorem innerProductSpace_catZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : CATZero E := by
  intro a b
  refine ⟨AffineMap.lineMap a b, ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩, fun z t ht ↦ ?_⟩
  · rw [dist_lineMap_lineMap, Real.dist_eq]
  · rw [dist_comm z, euclidean_dist_lineMap_sq a b z ht, dist_comm a z, dist_comm b z]

/-- The CAT(0) enlargement required for the finite grids follows from exact finite
midpoint insertion and the CAT(0) property for complete geodesic spectral spaces. -/
theorem HasFiniteMidpointExtensions.exists_catZero_extension {F : Type*} [Field F]
    (h : HasFiniteMidpointExtensions F)
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], SpectralPlacementPrices F Y → IsGeodesic Y → CATZero Y)
    (A : FinitePriceSpace F) (hne : Nonempty A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y), CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q) := by
  obtain ⟨Y, m, Q, e, complete, geo⟩ := h.complete_geodesic_extension A hne.some
  exact ⟨Y, m, Q, hCN Y Q geo, e⟩

/-- The complete doubled-cube and mixed-price conclusions follow from the three general
spectral geometry inputs. Joint convexity supplies the Euclidean flat law at the start.
The finite grids, selected spectral prices, and chart comparisons are constructed internally. -/
theorem exists_spectralCubeCharts_of_midpointExtensions {F ι : Type} [Field F] [Fintype ι] [Nonempty ι]
    (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)) (hmid : HasFiniteMidpointExtensions F)
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], SpectralPlacementPrices F Y → IsGeodesic Y → CATZero Y)
    (hjoint : ∀ {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y) (hY : CATZero Y),
      Q.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι Q) := by
  apply exists_spectralCubeCharts_of_flat H _ (hmid.exists_catZero_extension hCN) hjoint
  intro S hS
  have hE := innerProductSpace_catZero (EuclideanSpace ℝ ι)
  simpa using H.flatDiagonalLaw_isometry hE (hjoint H hE) isometry_id S hS

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity
section
/-! # Joint convexity of placed binary diagonals

The coupled relocation bound for general tensors specializes to the common
binary label. Its synchronized coupling gives the geodesic price inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor
open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

/-- Binary diagonal placement prices are bounded by every coupling of the
prescribed interval parameters. -/
theorem binaryDiagonal_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 < c)
    (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group z) ≤ CubeTable.cost π
      (fun e ↦ rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group (cornerAt a b e))) :=
  rawLogPrice_coupled_relocation φ c hc.le _ a z b t ht hza hzb π hπ

/-- Synchronized placement convexity of the binary diagonal, over every field. -/
theorem rawDiagonalJointConvexity (K : Type*) [Field K] : RawDiagonalJointConvexity K := by
  intro J _ _ φ c hc r _ a z b t ht hza hzb
  let T := Raw.diagonal (Fin r) K (Fin 2)
  let M : CubeTable r := fun e ↦ rawLogPrice φ c (T.group (cornerAt a b e))
  have h := CubeTable.synchronized_of_forall_couplings (M := M) ht
    (binaryDiagonal_coupled_relocation φ c hc a z b (fun _ ↦ t) (fun _ ↦ ht) hza hzb)
  have h0 : cornerAt a b (fun _ ↦ false) = a := rfl
  have h1 : cornerAt a b (fun _ ↦ true) = b := rfl
  simpa only [M, h0, h1, T] using h


end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentTestFromBook
section
/-! # The finite Student test from a spectral book -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open HyperbolicObstruction
open scoped Classical NNReal

/-- The three-page book over `ℝ^q` gives the Student test in dimension
`q + 1`. Pulling prices back to each isometric Euclidean chart allows the
flat diagonal law to be applied inside that chart. -/
theorem studentMatrixTest_of_spectral_book (K : Type) [Field K] {q : ℕ} (hq : 0 < q)
    (P : SpectralPlacementPrices K (Book (EuclideanSpace ℝ (Fin q)))) : StudentMatrixTest K (q+1) := by
  let E := EuclideanSpace ℝ (Fin q)
  have hflat (e : Book.Lift E → Book E) (he : Isometry e) (S : Finset (Book.Lift E))
      (hS : S.Nonempty) : P.diagonal (S.image e) = meanWidth S hS := by
    let Q := P.pullback e he
    let hY := innerProductSpace_catZero (Book.Lift E)
    rw [← P.diagonal_pullback e he]
    have hjoint : Q.JointlyConvexDiagonal hY := Q.jointlyConvexDiagonal_of_raw hY (SiteTensor.rawDiagonalJointConvexity K)
    simpa using Q.flatDiagonalLaw_isometry hY hjoint isometry_id S hS
  have hwires (a : Fin 3 → ℝ≥0) (ha : ∀ i, 0 < a i) :
      let p := fun i => bookPoint i (a i) (0 : E)
      PlacedWires K p (P.diagonal (Finset.univ.image p)) := by
    let e : Fin 3 ↪ Book E := ⟨fun i => bookPoint i (a i) 0, by
      intro i j h
      by_contra hij
      have hd := book_dist_distinct_tips hij (a i) (a j) (0 : E)
      change bookPoint i (a i) (0 : E) = bookPoint j (a j) 0 at h
      rw [h, dist_self] at hd
      have hi : 0 < (a i : ℝ) := ha i
      have hj : 0 < (a j : ℝ) := ha j
      linarith⟩
    exact P.placedWires e
  intro x y z hx hy hz
  refine (matrix_student_bound_of_book K (E := E) (by simp [E]) hq P.diagonal P.diagonal_mono
    ?_ ?_ ?_ hx hy hz).2
  · convert P.intersectingSubmodular using 1
  · intro e he S hS
    convert hflat e he S hS using 2
    congr!
  · intro a ha
    convert hwires a ha using 1
    dsimp only
    congr!

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
