-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.TriangleDensity
import OAI.Fused.B0044
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import OAI.Fused.B0039
import OAI.Fused.B0041
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic
import OAI.Fused.B0040

-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleMeasure
section
/-! # Hemisphere projections determined by triangle supports -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere {ρ : Measure Sph} [IsFiniteMeasure ρ]
    {f : Sph → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem abs_projection_hemisphere_eq {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : Sph) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]

/-- Finite triangle integrals determine every even moment of the projections of
each closed hemisphere restriction. -/
theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : Sph) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : Sph → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : Sph => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)

theorem eq_of_triangle_integrals (μ ν : Measure Sph)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Facet
section
/-! # The limiting gradient on the common facet

At a point in the relative interior of the common facet, the distance function
restricts to the Euclidean distance from a point at positive normal height.
This identifies each unit outward-facing limiting subgradient with the normal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {f : E → ℝ} {p e g : E} {r : ℝ}

/-- A subgradient of the distance function at a relative interior point of the
facet annihilates each tangent direction. The neighborhood hypothesis says that
the two charts agree on the facet and that the indicated line stays in it locally. -/
theorem facet_tangential_inner_eq_zero (hr : 0 < r) (he : ‖e‖ = 1)
    (hsupp : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z)
    {v : E} (hv : ⟪v, e⟫_ℝ = 0)
    (hfacet : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    ⟪g, v⟫_ℝ = 0 := by
  let c := ⟪g, v⟫_ℝ
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * c :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
      (by simpa using hr)
  let Q := fun t : ℝ ↦ t ^ 2 * (‖v‖ ^ 2 - c ^ 2) - t * (2 * r * c)
  have hmin : IsLocalMin Q 0 := by
    filter_upwards [hfacet, hpos] with t ht hrt
    have h := hsupp _ ht.1
    rw [ht.2, add_sub_cancel_left, add_sub_add_left_eq_sub, real_inner_smul_right] at h
    have hsq := pow_le_pow_left₀ hrt.le h 2
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hv,
      norm_smul, norm_smul, he] at hsq
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sub_zero, mul_pow, sq_abs] at hsq
    change Q 0 ≤ Q t
    dsimp [Q]
    dsimp [c] at *
    nlinarith
  have hQ : HasDerivAt Q (-(2 * r * c)) 0 := by
    dsimp [Q]
    convert! ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2 - c ^ 2)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (2 * r * c))) using 1
    simp
  have h := hmin.hasDerivAt_eq_zero hQ
  change c = 0
  rcases mul_eq_zero.mp (by linarith : 2 * r * c = 0) with hzero | hzero
  · nlinarith
  · exact hzero

/-- A unit vector orthogonal to all tangent directions and pointing outwards
is the outward unit normal. -/
theorem eq_normal_of_unit_tangential_zero (hg : ‖g‖ = 1) (he : ‖e‖ = 1)
    (hge : 0 ≤ ⟪g, e⟫_ℝ) (htan : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ⟪g, v⟫_ℝ = 0) :
    g = e := by
  have hproj : ⟪g - ⟪g, e⟫_ℝ • e, e⟫_ℝ = 0 := by
    simp [inner_sub_left, real_inner_smul_left, he]
  have ht := htan _ hproj
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg] at ht
  have hone : ⟪g, e⟫_ℝ = 1 := by nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real g e
  rw [hg, he, hone] at h
  nlinarith [norm_nonneg (g - e)]

/-- If all gradients along a sequence approaching the relative interior of
the facet are unit and have nonnegative normal component, they converge to the
outward unit normal. -/
theorem facet_gradient_tendsto_normal [FiniteDimensional ℝ E] {y G : ℕ → E}
    (hr : 0 < r) (he : ‖e‖ = 1)
    (hy : Tendsto y atTop (𝓝 p)) (hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r))
    (hunit : ∀ j, ‖G j‖ = 1) (hout : ∀ j, 0 ≤ ⟪G j, e⟫_ℝ)
    (hsupp : ∀ j z, z ∈ C → f (y j) + ⟪G j, z - y j⟫_ℝ ≤ f z)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    Tendsto G atTop (𝓝 e) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨g, hg, ms, hms, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun k ↦ G (ns k)) (fun k ↦ by simpa [Metric.mem_sphere] using hunit (ns k))
  have hge : 0 ≤ ⟪g, e⟫_ℝ := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (hlim.inner tendsto_const_nhds) (fun k ↦ hout (ns (ms k)))
  have hs : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z := by
    intro z hz
    have hsub := hns.comp hms.tendsto_atTop
    exact le_of_tendsto_of_tendsto' ((hf.comp hsub).add
      (hlim.inner (tendsto_const_nhds.sub (hy.comp hsub)))) tendsto_const_nhds
      (fun k ↦ hsupp (ns (ms k)) z hz)
  have heq := eq_normal_of_unit_tangential_zero (by simpa [Metric.mem_sphere] using hg)
    he hge (fun v hv ↦ facet_tangential_inner_eq_zero hr he hs hv (hfacet v hv))
  exact ⟨ms, heq ▸ hlim⟩

/-- Equation (book-cross-distance), using the gradient information at the
outward differentiability points. Rademacher's theorem supplies the sequence,
and the strong convexity inequality is the CAT(0) squared-distance bound in
the Euclidean chart. -/
theorem facet_sq_distance_lower_bound [FiniteDimensional ℝ E]
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hout : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y →
      DifferentiableAt ℝ f y → ‖gradient f y‖ = 1 ∧ 0 ≤ ⟪e, gradient f y⟫_ℝ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  obtain ⟨y, hy, hyj⟩ := exists_differentiable_seq_above_facet hlip hp (hfp ▸ hr) he
  have hym j := interior_subset (hyj j).1
  have hd j := (hyj j).2.2.2.hasGradientAt
  have hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r) := by
    rw [← hfp]
    exact (hlip.continuousOn _ (interior_subset hp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy, Eventually.of_forall hym⟩)
  have hgrad j := hout _ (hyj j).1 (hyj j).2.1 (hyj j).2.2.1 (hyj j).2.2.2
  apply sq_distance_support_of_tendsto_gradient hcat hym hd hy hf _ hz
  exact facet_gradient_tendsto_normal hr he hy hf (fun j ↦ (hgrad j).1)
    (fun j ↦ by simpa only [real_inner_comm (gradient f (y j)) e] using (hgrad j).2)
    (fun j _ h ↦ convex_support_of_hasGradientAt hc (hym j) (hd j) h) hfacet

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetIntegral
section
/-! # The cross-distance lower bound from the outward width increment

The limiting-gradient argument uses the normal-cone integral comparison
in the tangent model at the exterior differentiability points of the page.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

/-- The normal-cone comparison in the book theorem implies the squared lower
bound on the distance to a point of normal height `r` on the other page. -/
theorem facet_sq_distance_of_outward_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {C K : Set E} {f : E → ℝ} {p e : E} {r : ℝ}
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hK : IsCompact K) (hbelow : ∀ z ∈ K, ⟪e, z - p⟫_ℝ ≤ 0)
    (hcmp : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y → DifferentiableAt ℝ f y →
      ∫ n in normalCone K y, outwardWeight e n ∂σ ≤
      ∫ n in normalCone K y ∩ {n | ⟪(n : Lift E), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
        outwardWeight e n ∂σ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  apply facet_sq_distance_lower_bound hlip hc hcat hp hr hfp he _ hfacet hz
  intro y hy hout hpos hd
  have hg : ‖gradient f y‖ ≤ 1 := by
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hlip
  refine unit_gradient_of_outward_integral σ hK he hpos hg (fun w hw ↦ ?_)
    (hcmp y hy hout hpos hd)
  rw [real_inner_comm e (y - p), inner_sub_right] at hout
  have h := hbelow w hw
  rw [inner_sub_right] at h ⊢
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end
