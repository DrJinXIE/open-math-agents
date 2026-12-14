-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0004
import OAI.Fused.B0040
import Mathlib.Analysis.Calculus.Gradient.Basic
import OAI.Geometry.IntegralFillings.Geometry.Comparison
import OAI.Fused.B0039
import Mathlib.Analysis.Convex.Strong
import OAI.Fused.B0041
import OAI.Fused.B0058x0
import OAI.Fused.B0043x0

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookTangent
section
/-!
# Tangent distances from an isometric patch to an ambient geodesic

At a point where the distance to a fixed ambient point is differentiable in
flat coordinates, its gradient determines the distances between the rescaled
flat and the rescaled geodesic toward that point. This proves the limit in
`eq:book-tangent` using squared-distance comparison at the two opposite
directions of the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open Filter Set HyperbolicObstruction
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the squared distance along a line, in difference quotient form. -/
private theorem sq_slope {f : E → ℝ} {y g : E} (hg : HasGradientAt f g y) (w : E) :
    Tendsto (fun h : ℝ ↦ (f (y + h • w) ^ 2 - f y ^ 2) / h)
      (𝓝[>] 0) (𝓝 (2 * f y * ⟪g, w⟫)) := by
  have hline : HasDerivAt (fun h : ℝ ↦ y + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hf := hg.hasFDerivAt
  have hcomp : HasDerivAt (fun h : ℝ ↦ f (y + h • w)) ⟪g,w⟫ 0 := by
    exact (show HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (y + (0 : ℝ) • w) by
      simpa using hf).comp_hasDerivAt 0 hline
  simpa [div_eq_inv_mul, mul_assoc] using (hcomp.pow 2).tendsto_slope_zero_right

/-- For `h ↓ 0`, the square of the rescaled distance from the point at
fraction `hM` on the geodesic to the point with flat coordinates `y + hv`
converges to the polarized Euclidean expression in `eq:book-tangent`. -/
theorem tendsto_tangent_dist_sq (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ (dist (CATZero.segment hX (φ y) x (h * M))
      (φ (y + h • v)) / h) ^ 2) (𝓝[>] 0)
      (𝓝 (M ^ 2 * dist (φ y) x ^ 2 + ‖v‖ ^ 2 + 2 * M * dist (φ y) x * ⟪g, v⟫)) := by
  let f (z : E) := dist (φ z) x
  let P (h : ℝ) := CATZero.segment hX (φ y) x (h * M)
  let Z (w : E) (h : ℝ) := φ (y + h • w)
  let A (w : E) (h : ℝ) := (dist (P h) (Z w h) / h) ^ 2
  let B (w : E) (h : ℝ) := M ^ 2 * f y ^ 2 + (1 - h * M) * ‖w‖ ^ 2 +
    M * ((f (y + h • w) ^ 2 - f y ^ 2) / h)
  let L (w : E) := M ^ 2 * f y ^ 2 + ‖w‖ ^ 2 + 2 * M * f y * ⟪g,w⟫
  change Tendsto (A v) _ (𝓝 (L v))
  have hzero : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hscale : Tendsto (fun h : ℝ ↦ h * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using hzero.mul_const M
  have hpar : ∀ᶠ h : ℝ in 𝓝[>] 0, h * M ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, hscale.eventually_lt_const zero_lt_one]
      with h hh h₁
    exact ⟨mul_nonneg (le_of_lt hh) hM, h₁.le⟩
  have hin (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, y + h • w ∈ U := by
    have hlim : Tendsto (fun h : ℝ ↦ y + h • w) (𝓝[>] 0) (𝓝 y) := by
      simpa using (hzero.smul_const w).const_add y
    exact hlim hy
  have hdist (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, dist (Z w h) (φ y) = h * ‖w‖ := by
    filter_upwards [hin w, self_mem_nhdsWithin] with h hin' hh
    dsimp only [Z]
    rw [hφ _ hin' y (mem_of_mem_nhds hy), dist_eq_norm]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < h from hh)]
  have hupper (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, A w h ≤ B w h := by
    filter_upwards [hpar, hdist w, self_mem_nhdsWithin] with h hp hd hh
    have hc := CATZero.segment_cn hX (φ y) x (Z w h) hp
    rw [hd, dist_comm (Z w h)] at hc
    change dist (P h) (Z w h) ^ 2 ≤ _ at hc
    change (dist (P h) (Z w h) / h) ^ 2 ≤ _
    dsimp only [B, f]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (show 0 < h from hh))]
    calc
      _ ≤ _ := hc
      _ = _ := by dsimp only [Z]; field_simp [(show 0 < h from hh).ne']; ring
  have hB (w : E) : Tendsto (B w) (𝓝[>] 0) (𝓝 (L w)) := by
    have hs := (sq_slope hg w).const_mul M
    have hl := (tendsto_const_nhds (x := M ^ 2 * f y ^ 2)).add
      (((tendsto_const_nhds (x := 1)).sub hscale).mul_const (‖w‖ ^ 2))
    convert! hl.add hs using 2
    dsimp [L, f]
    ring
  let D := M ^ 2 * f y ^ 2 + ‖v‖ ^ 2
  have hpair : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D ≤ A v h + A (-v) h := by
    filter_upwards [hin v, hin (-v), hdist v, hdist (-v), hpar, self_mem_nhdsWithin]
      with h hv hn hd hd' hp hh
    have hh' : 0 < h := hh
    have hdiff : y + h • v - (y + h • -v) = (2 * h) • v := by
      rw [smul_neg, two_mul, add_smul]; abel
    have hspan : dist (Z v h) (Z (-v) h) = 2 * h * ‖v‖ := by
      dsimp only [Z]
      rw [hφ _ hv _ hn, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [norm_neg] at hd'
    have hc := CATZero.cn_of_dist hX (x := Z v h) (y := Z (-v) h)
      (p := φ y) (P h) (t := 1 / 2) (by norm_num)
      (by rw [hd, hspan]; ring) (by rw [dist_comm, hd', hspan]; ring)
    rw [dist_comm (P h) (φ y), CATZero.segment_left hX (φ y) x hp, hspan] at hc
    dsimp only [D, A, f]
    rw [div_pow, div_pow, ← add_div, le_div_iff₀ (sq_pos_of_pos hh')]
    linarith only [hc]
  have hlower : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D - B (-v) h ≤ A v h := by
    filter_upwards [hpair, hupper (-v)] with h hp hu
    linarith
  have hlowlim : Tendsto (fun h ↦ 2 * D - B (-v) h) (𝓝[>] 0) (𝓝 (L v)) := by
    have heq : 2 * D - L (-v) = L v := by
      dsimp [D, L]
      rw [norm_neg, inner_neg_right]
      ring
    rw [← heq]
    exact tendsto_const_nhds.sub (hB (-v))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim (hB v) hlower (hupper v)

/-- Rescaled distances converge to the actual Euclidean distance between the
lifted direction and the horizontal test point. -/
theorem tendsto_tangent_dist (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ dist (CATZero.segment hX (φ y) x (h * M)) (φ (y + h • v)) / h)
      (𝓝[>] 0) (𝓝 (dist (M • liftedDirection g (dist (φ y) x)) (horizontal v))) := by
  have hlip : LipschitzOnWith 1 (fun u ↦ dist (φ u) x) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu z hz
    simpa [hφ u hu z hz] using dist_dist_dist_le_left (φ u) (φ z) x
  have hgnorm : ‖g‖ ≤ 1 := by simpa using hg.hasFDerivAt.le_of_lipschitzOn hy hlip
  have hs := tendsto_tangent_dist_sq hX hφ hy x hg v hM
  rw [← liftedDirection_dist_sq _ _ _ _ hgnorm] at hs
  have hr := hs.sqrt
  rw [Real.sqrt_sq dist_nonneg] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Real.sqrt_sq (div_nonneg dist_nonneg (le_of_lt hh))

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookComparison
section
/-! # Equivalent CAT(0) comparisons for the metric ultralimits and the Euclidean pages -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- Squared-distance convexity along geodesics implies the full comparison
between points on two sides of a triangle. -/
theorem isCAT0_of_catZero (h : CATZero X) : IsCAT0 X := by
  refine ⟨CATZero.segment h, fun x y ↦ ⟨(CATZero.segment_spec h x y).1,
    (CATZero.segment_spec h x y).2.1⟩, fun x y s t hs ht ↦
      (CATZero.segment_spec h x y).2.2 s hs t ht, ?_⟩
  intro o x y s t hs ht
  have h₁ := CATZero.segment_cn h o x (CATZero.segment h o y t) hs
  have h₂ := CATZero.segment_cn h o y x ht
  rw [dist_comm (CATZero.segment h o y t) (CATZero.segment h o x s),
    dist_comm (CATZero.segment h o y t) o, CATZero.segment_left h o y ht,
    dist_comm (CATZero.segment h o y t) x] at h₁
  rw [dist_comm x o] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hs.1]

/-- The triangle comparison implies the selected geodesic's squared-distance
inequality, by using the endpoint of the second side. -/
theorem catZero_of_isCAT0 (h : IsCAT0 X) : CATZero X := by
  obtain ⟨γ, hend, hdist, hcmp⟩ := h
  intro o x
  refine ⟨γ o x, ⟨(hend o x).1, (hend o x).2, fun s hs t ht ↦ hdist o x s t hs ht⟩, ?_⟩
  intro z t ht
  have h := hcmp o x z t 1 ht (by norm_num)
  rw [(hend o z).2, dist_comm (γ o x t) z, dist_comm o z, dist_comm x z] at h
  linarith only [h]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCAT0
section
/-!
# Geodesic uniqueness and squared-distance convexity on the doubled cubes

We use the repository's metric triangle-comparison formulation of CAT(0).
Its squared-distance inequality yields the midpoint identification and the
agreement on the inner cube used in the proof of the book theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- A point at prescribed complementary fractions of the endpoint distance
coincides with the comparison geodesic at the same parameter. -/
theorem cat0_eq_fraction_point
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    {a b q : X} {t : ℝ} (ht : t ∈ Icc 0 1)
    (ha : dist a q = t * dist a b) (hb : dist b q = (1 - t) * dist a b) :
    γ a b t = q := by
  have h := hγ a b q t ht
  rw [ha, hb] at h
  ring_nf at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := γ a b t) (y := q)])

/-- The auxiliary site between the center and an outer corner is their unique
midpoint as soon as both wire distances are bounded by half the total. -/
theorem cat0_auxiliary_midpoint (hX : IsCAT0 X) {a b q : X} {r : ℝ}
    (hab : dist a b = 2 * r) (ha : dist a q ≤ r) (hb : dist b q ≤ r) :
    dist a q = r ∧ dist b q = r ∧
      ∀ p, dist a p ≤ r → dist b p ≤ r → p = q := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have mid {p : X} (h₁ : dist a p ≤ r) (h₂ : dist b p ≤ r) :
      dist a p = r ∧ dist b p = r := by
    have h := dist_triangle a p b
    rw [dist_comm p b, hab] at h
    constructor <;> linarith
  obtain ⟨ha', hb'⟩ := mid ha hb
  refine ⟨ha', hb', fun p hp₁ hp₂ ↦ ?_⟩
  obtain ⟨hp₁', hp₂'⟩ := mid hp₁ hp₂
  have hq := cat0_eq_fraction_point hγ (a := a) (b := b) (q := q) (t := 1 / 2) (by norm_num)
    (by rw [ha', hab]; ring) (by rw [hb', hab]; ring)
  have hp := cat0_eq_fraction_point hγ (a := a) (b := b) (q := p) (t := 1 / 2) (by norm_num)
    (by rw [hp₁', hab]; ring) (by rw [hp₂', hab]; ring)
  exact hp.symm.trans hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f g : E → X}

/-- The image of a Euclidean line segment in a convex isometric patch follows
the comparison geodesic in the ambient CAT(0) space. -/
private theorem map_lineMap_eq_fraction
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    (hc : Convex ℝ C) (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ (f x) (f y) t = f (AffineMap.lineMap x y t) := by
  have hz := hc.lineMap_mem hx hy ht
  apply cat0_eq_fraction_point hγ ht
  · rw [hf x hx _ hz, hf x hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
  · rw [hf y hy _ hz, hf x hx _ hy, dist_right_lineMap, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]

/-- Isometric embeddings of a convex Euclidean patch into the same CAT(0)
space agree on the convex hull of any sites at which they agree. -/
theorem cat0_patch_eqOn_convexHull (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) = dist x y)
    {V : Set E} (hVC : V ⊆ C) (hfg : V.EqOn f g) : (convexHull ℝ V).EqOn f g := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hconv : Convex ℝ {x : E | x ∈ C ∧ f x = g x} := by
    intro x hx y hy a b ha hb hab
    have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have heq := map_lineMap_eq_fraction hγ hc hf hx.1 hy.1 ht
    rw [hx.2, hy.2, map_lineMap_eq_fraction hγ hc hg hx.1 hy.1 ht] at heq
    refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
    simpa only [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using heq.symm
  have hV : V ⊆ {x : E | x ∈ C ∧ f x = g x} := fun v hv ↦ ⟨hVC hv, hfg hv⟩
  exact fun _ hx ↦ (convexHull_min hV hconv hx).2

/-- On a convex isometric patch, the squared distance to any ambient point
is strongly convex with parameter two. -/
theorem cat0_patch_strongConvexOn_dist_sq (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    StrongConvexOn C 2 (fun x ↦ dist (f x) q ^ 2) := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h := hγ (f x) (f y) q b ht
  rw [map_lineMap_eq_fraction hγ hc hf hx hy ht, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith, hf x hx y hy, dist_eq_norm] at h
  simpa [mul_comm b a] using h

omit [NormedSpace ℝ E] in
/-- Distance to a fixed point is 1-Lipschitz on an isometric patch. -/
theorem patch_lipschitzOn_dist
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    LipschitzOnWith 1 (fun x ↦ dist (f x) q) C := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simpa [hf _ hx _ hy] using dist_dist_dist_le_left (f x) (f y) q

/-- Distance to a fixed point is convex on a Euclidean patch in a CAT(0) space. -/
theorem cat0_patch_convexOn_dist (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    ConvexOn ℝ C (fun x ↦ dist (f x) q) := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hstrong := (cat0_patch_strongConvexOn_dist_sq hX hc hf q).2 hx hy ha hb hab
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, one_mul,
    smul_eq_mul] at hstrong
  have hd := abs_dist_sub_le (f x) (f y) q
  rw [hf _ hx _ hy, dist_eq_norm] at hd
  have hsquare := (sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2)
  have hprod := mul_le_mul_of_nonneg_left hsquare (mul_nonneg ha hb)
  simp only [smul_eq_mul]
  refine (sq_le_sq₀ dist_nonneg
    (add_nonneg (mul_nonneg ha dist_nonneg) (mul_nonneg hb dist_nonneg))).mp ?_
  apply hstrong.trans
  calc
    _ ≤ a * dist (f x) q ^ 2 + b * dist (f y) q ^ 2 -
        a * b * (dist (f x) q - dist (f y) q) ^ 2 := by linarith
    _ = _ := by rw [show a = 1 - b by linarith]; ring

section Cubes

variable {ι : Type*} [Fintype ι]

/-- The finite family of corners of the cube of half-side length `a`. -/
noncomputable def coordinateCubeCorners (ι : Type*) [Fintype ι] (a : ℝ) :
    Finset (EuclideanSpace ℝ ι) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ ({-a, a} : Finset ℝ)).map
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toEmbedding

/-- Each coordinate interval is the segment between its endpoints, so the
coordinate cube is the convex hull of the finite family of sign choices. -/
theorem convexHull_coordinateCubeCorners {a : ℝ} (ha : 0 ≤ a) :
    convexHull ℝ (coordinateCubeCorners ι a : Set (EuclideanSpace ℝ ι)) =
      coordinateCube ι a := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  rw [coordinateCubeCorners, Finset.coe_map, Fintype.coe_piFinset]
  change convexHull ℝ (e.toLinearMap '' _) = _
  rw [← e.toLinearMap.image_convexHull, convexHull_pi]
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by linarith : -a ≤ a)]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact hy j (mem_univ j)
  · intro hx
    exact ⟨WithLp.ofLp x, fun j _ ↦ hx j, rfl⟩

theorem convex_coordinateCube {a : ℝ} (ha : 0 ≤ a) : Convex ℝ (coordinateCube ι a) := by
  rw [← convexHull_coordinateCubeCorners ha]
  exact convex_convexHull _ _

/-- Agreement at the inner corners forces agreement at every point of the
inner cube for two isometries on the doubled cube in the same CAT(0) space. -/
theorem cat0_doubled_charts_agree (hX : IsCAT0 X) {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hfg : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)).EqOn f g) :
    (coordinateCube ι 1).EqOn f g := by
  have hcorners : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
    exact subset_convexHull _ _
  have hinner : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
  exact cat0_patch_eqOn_convexHull hX (convex_coordinateCube (by norm_num)) hf hg
    (hcorners.trans hinner) hfg

/-- In the doubled-grid construction each auxiliary corner has wire distances
at most `‖z‖` to the center and to both outer copies of `2z`. These wire bounds
alone identify the two embeddings on the entire inner cube. -/
theorem cat0_doubled_charts_agree_of_auxiliaries (hX : IsCAT0 X)
    {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hc : f 0 = g 0)
    (ho : ∀ z ∈ coordinateCubeCorners ι 1, ∃ o : X, dist (f 0) o ≤ ‖z‖ ∧
      dist (f ((2 : ℝ) • z)) o ≤ ‖z‖ ∧ dist (g ((2 : ℝ) • z)) o ≤ ‖z‖) :
    (coordinateCube ι 1).EqOn f g := by
  apply cat0_doubled_charts_agree hX hf hg
  intro z hz
  have hz₁ : z ∈ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _ hz
  have hz₂ := interior_subset (coordinateCube_one_subset_interior_two hz₁)
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ coordinateCube ι 2 := fun _ ↦ by constructor <;> norm_num
  have h2z : (2 : ℝ) • z ∈ coordinateCube ι 2 := by
    intro j
    change -2 ≤ 2 * z j ∧ 2 * z j ≤ 2
    exact ⟨by linarith [(hz₁ j).1], by linarith [(hz₁ j).2]⟩
  obtain ⟨o, hcenter, hfo, hgo⟩ := ho z hz
  have identify {k : EuclideanSpace ℝ ι → X}
      (hk : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (k x) (k y) = dist x y)
      (hko : dist (k 0) o ≤ ‖z‖) (hzo : dist (k ((2 : ℝ) • z)) o ≤ ‖z‖) : k z = o := by
    apply (cat0_auxiliary_midpoint hX (a := k 0) (b := k ((2 : ℝ) • z))
      (by rw [hk _ h0 _ h2z, dist_zero_left, norm_smul]; norm_num) hko hzo).2.2
    · rw [hk _ h0 _ hz₂, dist_zero_left]
    · rw [hk _ h2z _ hz₂, dist_eq_norm, two_smul, add_sub_cancel_right]
  exact (identify hf hcenter hfo).trans (identify hg (hc ▸ hcenter) hgo).symm

end Cubes

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookFlat
section
/-!
# Distances to the base of the Euclidean tangent hull

If an apex has the distances of a Euclidean model point to an entire flat in
a CAT(0) space, the same is true along every ruling from the apex to the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The squared distance to a point along an affine segment in a real inner product space. -/
theorem euclidean_dist_lineMap_sq (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

/-- For an isometrically embedded entire flat and an apex with the Euclidean
squared distances to that flat, every point on an apex-to-base segment has the
Euclidean squared distances to the flat. The model apex has foot `a` and altitude `H`. -/
theorem cat0_segment_dist_flat_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P : X} {a v : E} {H t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = t * dist b (g v)) (hPv : dist (g v) P = (1 - t) * dist b (g v))
    (w : E) : dist P (g w) ^ 2 = dist (AffineMap.lineMap a v t) w ^ 2 + ((1 - t) * H) ^ 2 := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hP := cat0_eq_fraction_point hγ ht hPb hPv
  let c := AffineMap.lineMap a v t
  let F := fun z ↦ dist (g z) P ^ 2 - ‖z - c‖ ^ 2
  have major (z : E) : F z ≤ ((1 - t) * H) ^ 2 := by
    have h := hγ b (g v) (g z) t ht
    rw [hP, hb z, hb v, hg.dist_eq] at h
    dsimp only [F, c]
    rw [← dist_eq_norm, dist_comm z, euclidean_dist_lineMap_sq _ _ _ ht, dist_comm (g z) P]
    linarith
  have touch : F v = ((1 - t) * H) ^ 2 := by
    dsimp only [F, c]
    rw [hPv, mul_pow, hb v, ← dist_eq_norm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  have hc : ConvexOn ℝ univ F := convexOn_sq_distance_sub_norm_sq
    (cat0_patch_strongConvexOn_dist_sq hX (convex_univ) (fun x _ y _ ↦ hg.dist_eq x y) P) c
  have lower : ((1 - t) * H) ^ 2 ≤ F w := by
    let z := v + (v - w)
    have hm := hc.2 (mem_univ w) (mem_univ z) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    have hv : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z = v := by dsimp only [z]; module
    rw [hv, touch] at hm
    simp only [smul_eq_mul] at hm
    linarith [major z]
  have heq := le_antisymm (major w) lower
  dsimp only [F, c] at heq
  rw [← dist_eq_norm, dist_comm w, dist_comm (g w) P] at heq
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CubeGrid
section
/-! # Finite approximations to the doubled coordinate cube

At every mesh size one can retain the center and all the doubled corners.
Chosen grid approximations of cube points converge as the mesh goes to zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Metric
open scoped Topology

section

variable {ι : Type*} [Fintype ι]

private theorem exists_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    ∃ s : Finset (EuclideanSpace ℝ ι),
      (s : Set _) ⊆ coordinateCube ι 2 ∧ 0 ∈ s ∧
      (∀ z ∈ coordinateCubeCorners ι 1, (2 : ℝ) • z ∈ s) ∧
      ∀ x ∈ coordinateCube ι 2, ∃ y ∈ s, dist x y < 1 / ((n : ℝ) + 1) := by
  classical
  obtain ⟨t, hsub, hfin, hcov⟩ :=
    (isCompact_coordinateCube (ι := ι) 2).finite_cover_balls
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  let corners := (coordinateCubeCorners ι 1).image (fun z ↦ (2 : ℝ) • z)
  have hcsub : (coordinateCubeCorners ι 1 : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    exact subset_convexHull _ _
  refine ⟨insert 0 (corners ∪ hfin.toFinset), ?_, Finset.mem_insert_self .., ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · intro i
      norm_num
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩
      intro i
      have hi := hcsub hz i
      change -2 ≤ 2 * z i ∧ 2 * z i ≤ 2
      constructor <;> linarith [hi.1, hi.2]
    · exact hsub (hfin.mem_toFinset.mp h)
  · intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  · intro x hx
    obtain ⟨y, hy, he⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hy)), he⟩

/-- A finite mesh of the doubled coordinate cube, including its center and doubled corners. -/
noncomputable def cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) : Finset (EuclideanSpace ℝ ι) :=
  (exists_cubeGrid ι n).choose

theorem cubeGrid_subset (ι : Type*) [Fintype ι] (n : ℕ) :
    (cubeGrid ι n : Set _) ⊆ coordinateCube ι 2 :=
  (exists_cubeGrid ι n).choose_spec.1

theorem zero_mem_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    0 ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.1

theorem double_corner_mem_cubeGrid (n : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 1) : (2 : ℝ) • z ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.2.1 z hz

private theorem exists_gridPoint (n : ℕ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordinateCube ι 2) :
    ∃ y ∈ cubeGrid ι n, dist x y < 1 / ((n : ℝ) + 1) :=
  (exists_cubeGrid ι n).choose_spec.2.2.2 x hx

/-- Choose a nearby grid point for each point of the cube, fixing all grid points. -/
noncomputable def gridPoint (n : ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact if x ∈ cubeGrid ι n then x else
    if hx : x ∈ coordinateCube ι 2 then (exists_gridPoint n hx).choose else 0

theorem gridPoint_eq_of_mem {n : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : gridPoint n x = x := by
  classical
  simp [gridPoint, hx]

theorem gridPoint_mem (n : ℕ) (x : EuclideanSpace ℝ ι) :
    gridPoint n x ∈ cubeGrid ι n := by
  classical
  by_cases hx : x ∈ cubeGrid ι n
  · rwa [gridPoint_eq_of_mem hx]
  by_cases hc : x ∈ coordinateCube ι 2
  · simpa [gridPoint, hx, hc] using (exists_gridPoint n hc).choose_spec.1
  · simpa [gridPoint, hx, hc] using zero_mem_cubeGrid ι n

theorem dist_gridPoint_lt (n : ℕ) {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    dist (gridPoint n x) x < 1 / ((n : ℝ) + 1) := by
  classical
  by_cases h : x ∈ cubeGrid ι n
  · rw [gridPoint_eq_of_mem h, dist_self]
    positivity
  · simpa [dist_comm x, gridPoint, h, hx] using (exists_gridPoint n hx).choose_spec.2

theorem tendsto_gridPoint {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    Tendsto (fun n ↦ gridPoint n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  exact h.mono fun n hn ↦ (dist_gridPoint_lt n hx).trans hn

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetChart
section
/-! # Cross distances in the doubled Euclidean cubes

The normal-cone comparison is needed only at interior differentiability
points above the facet, for feet in the relative interior and positive
heights. The lower bound then extends to the entire closed slab.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SharpIntegralFillings Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]

/-- The sphere integral comparison of the outward-increment argument, stated
in the coordinates of the doubled cube. Here `f` measures the distance to a
fixed point on the other page. -/
def FacetOutwardComparison (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) (i : ι) (f : (EuclideanSpace ℝ ι) → ℝ) : Prop :=
  ∀ y ∈ interior (coordinateCube ι 2), 1 < y i → 0 < f y → DifferentiableAt ℝ f y →
    ∫ n in normalCone (coordinateCube ι 1) y, outwardWeight (EuclideanSpace.single i 1) n ∂σ ≤
    ∫ n in normalCone (coordinateCube ι 1) y ∩
      {n | ⟪(n : Lift (EuclideanSpace ℝ ι)), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
      outwardWeight (EuclideanSpace.single i 1) n ∂σ

variable (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {b c : (EuclideanSpace ℝ ι) → X} {i : ι}

private theorem chart_lower_at_interior_foot (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c) {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i)
    (hint : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hcmp : FacetOutwardComparison σ i (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let x := b (p + r • e)
  have hip : p ∈ interior (coordinateCube ι 2) := coordinateCube_one_subset_interior_two hp.1
  have hsub : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  have ht := outward_tip_mem_coordinateCube_two hp (r := r) ⟨hr.le, hr₁⟩
  have he : ‖e‖ = 1 := by simp [e]
  have hface (w : (EuclideanSpace ℝ ι)) (hw : w ∈ upperUnitCubeFacet i) :
      dist (c w) x = ‖w - (p + r • e)‖ := by
    rw [← hbc hw.1, show x = b (p + r • e) from rfl, hb _ (hsub hw.1) _ ht, dist_eq_norm]
  have hfp : dist (c p) x = r := by
    rw [hface p hp, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul, he,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hcv := convex_coordinateCube (ι := ι) (by norm_num : 0 ≤ (2 : ℝ))
  apply facet_sq_distance_of_outward_integral σ (patch_lipschitzOn_dist hc x)
    (cat0_patch_convexOn_dist hX hcv hc x) (cat0_patch_strongConvexOn_dist_sq hX hcv hc x)
    hip hr hfp he (isCompact_coordinateCube 1) _ _ (eventually_tangent_line_facet_distance
      hsub hp.2 hint hface) hz
  · intro w hw
    simpa [e, EuclideanSpace.inner_single_left, PiLp.sub_apply, hp.2] using
      sub_nonpos.mpr (hw i).2
  · intro y hy hout hpos hd
    apply hcmp y hy _ hpos hd
    simpa [e, EuclideanSpace.inner_single_right, PiLp.sub_apply, hp.2] using hout

/-- Equation (book-cross-distance) for two doubled charts in a CAT(0) space
agreeing on the inner cube. The comparison of normal-cone integrals is required
only for positive heights and relative interior feet. -/
theorem chart_sq_cross_distance_lower_bound (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1)
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  rcases hr.1.eq_or_lt with hzero | hpos
  · subst r
    simp [hbc hp.1, hc _ hz _ (interior_subset (coordinateCube_one_subset_interior_two hp.1)),
      dist_eq_norm]
  let e := EuclideanSpace.single i (1 : ℝ)
  obtain ⟨u, hu, hui⟩ := exists_seq_in_facet_relative_interior hp
  have hbLip : LipschitzOnWith 1 b (coordinateCube ι 2) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun _ hx _ hy ↦ by simp [hb _ hx _ hy])
  have htip : Tendsto (fun n ↦ b (u n + r • e)) atTop (𝓝 (b (p + r • e))) := by
    apply (hbLip.continuousOn _ (outward_tip_mem_coordinateCube_two hp hr)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hu.add tendsto_const_nhds, Eventually.of_forall
      (fun n ↦ outward_tip_mem_coordinateCube_two (hui n).1 hr)⟩
  have hzsub : Tendsto (fun n ↦ z - u n) atTop (𝓝 (z - p)) := tendsto_const_nhds.sub hu
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_const_nhds.inner hzsub))).add (hzsub.norm.pow 2))
    ((tendsto_const_nhds.dist htip).pow 2)
    (fun n ↦ chart_lower_at_interior_foot σ hX hb hc hbc (hui n).1 (hui n).2 hpos hr.2
      (hcmp _ (hui n).1 (hui n).2 _ ⟨hpos, hr.2⟩) hz)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookFlatHull
section
/-!
# The Euclidean hull of a flat and a tangent point

CAT(0) comparison gives the upper estimate between any two points on the
segments from the apex to the flat. The already determined distances to
the whole flat give the matching lower estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The distances between arbitrary points on two rulings of the tangent hull
agree with the Euclidean model. -/
theorem cat0_segment_pair_dist_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P Q : X} {a u v : E} {H s t : ℝ} (hH : 0 ≤ H)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = s * dist b (g u)) (hPu : dist (g u) P = (1 - s) * dist b (g u))
    (hQb : dist b Q = t * dist b (g v)) (hQv : dist (g v) Q = (1 - t) * dist b (g v)) :
    dist P Q ^ 2 = dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
      ((1 - s) * H - (1 - t) * H) ^ 2 := by
  have dP := cat0_segment_dist_flat_sq hX hg hs hb hPb hPu
  have dQ := cat0_segment_dist_flat_sq hX hg ht hb hQb hQv
  apply le_antisymm _ (euclidean_halfSpace_dist_sq_le g
    (mul_nonneg (sub_nonneg.mpr hs.2) hH) (mul_nonneg (sub_nonneg.mpr ht.2) hH) dP dQ)
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hc := hγ b (g v) P t ht
  rw [cat0_eq_fraction_point hγ ht hQb hQv, dist_comm Q P, hPb, mul_pow, hb u,
    dist_comm (g v) P, dP v, hb v] at hc
  rw [dist_comm (AffineMap.lineMap a u s), euclidean_dist_lineMap_sq _ _ _ ht,
    dist_left_lineMap, Real.norm_of_nonneg hs.1, dist_comm v]
  linarith

/-- A point whose squared distances to an isometrically embedded flat have
the Euclidean formula spans an isometric copy of its entire Euclidean convex
hull with the flat. The embedding extends the given flat and sends the
Euclidean apex to the prescribed point. -/
theorem cat0_flatApexHull_isometry (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    (b : X) (a : E) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2) :
    ∃ f : flatApexHull a H → X, Isometry f ∧
      (∀ v, f ⟨WithLp.toLp 2 (v, 0), flatApexHull_base_mem a H v⟩ = g v) ∧
      f ⟨WithLp.toLp 2 (a, H), flatApexHull_apex_mem a H⟩ = b := by
  obtain ⟨γ, hends, hd, _⟩ := id hX
  have start (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist b (γ b (g v) t) = t * dist b (g v) := by
    have h := hd b (g v) 0 t (by simp) ht
    simpa [(hends b (g v)).1, abs_of_nonneg ht.1] using h
  have finish (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (g v) (γ b (g v) t) = (1 - t) * dist b (g v) := by
    have h := hd b (g v) 1 t (by simp) ht
    simpa [(hends b (g v)).2, abs_of_nonneg (sub_nonneg.mpr ht.2)] using h
  exact flatApexHull_isometry_of_segments g b a H (fun v t ↦ γ b (g v) t)
    (fun v ↦ (hends b (g v)).1) (fun v ↦ (hends b (g v)).2)
    (fun u v _ _ hs ht ↦ cat0_segment_pair_dist_sq hX hg hH hs ht hb
      (start u hs) (finish u hs) (start v ht) (finish v ht))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossDistance
section
/-! # Distances across the two outward slabs

The reflected path gives an upper bound from the two page metrics. The
squared-distance support inequality on the other page makes it an equality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace X]

private theorem dist_normal_translate {p q e : E} {r : ℝ} (he : ‖e‖ = 1)
    (hperp : ⟪p, e⟫ = ⟪q, e⟫) :
    dist (p + r • e) q ^ 2 = dist p q ^ 2 + r ^ 2 := by
  simp only [dist_eq_norm, show p + r • e - q = (p - q) + r • e by abel,
    norm_add_sq_real, real_inner_smul_right, inner_sub_left, hperp, sub_self, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]

/-- If the two charts are isometric over the facet and the squared-distance
support inequality holds at the foot of the first tip, then the cross distance
is exactly the reflected Euclidean distance. -/
theorem chart_sq_cross_distance {F C : Set E} {p q e : E} {r s : ℝ} (he : ‖e‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hF : Convex ℝ F) (hp : p ∈ F) (hq : q ∈ F)
    (hplane : ∀ z ∈ F, ⟪z, e⟫ = ⟪p, e⟫)
    (hFC : F ⊆ C) (hx : p + r • e ∈ C) (hy : q + s • e ∈ C)
    {b c : E → X} (hb : ∀ x ∈ C, ∀ y ∈ C, dist (b x) (b y) = dist x y)
    (hc : ∀ x ∈ C, ∀ y ∈ C, dist (c x) (c y) = dist x y)
    (hbc : F.EqOn b c)
    (hlower : r ^ 2 + 2 * r * ⟪e, (q + s • e) - p⟫ + ‖(q + s • e) - p‖ ^ 2 ≤
      dist (c (q + s • e)) (b (p + r • e)) ^ 2) :
    dist (b (p + r • e)) (c (q + s • e)) ^ 2 = dist p q ^ 2 + (r + s) ^ 2 := by
  have hseg := hF.segment_subset hp hq
  have hbz (z) (hz : z ∈ segment ℝ p q) :
      dist (b (p + r • e)) (c z) = Real.sqrt (dist p z ^ 2 + r ^ 2) := by
    rw [← hbc (hseg hz), hb _ hx _ (hFC (hseg hz)), ← dist_normal_translate he (hplane z (hseg hz)).symm,
      Real.sqrt_sq dist_nonneg]
  have hcz (z) (hz : z ∈ segment ℝ p q) :
      dist (c z) (c (q + s • e)) = Real.sqrt (dist z q ^ 2 + s ^ 2) := by
    rw [dist_comm (c z), hc _ hy _ (hFC (hseg hz)), dist_comm z q,
      ← dist_normal_translate he ((hplane q hq).trans (hplane z (hseg hz)).symm),
      Real.sqrt_sq dist_nonneg]
  have hu := dist_le_reflected_path hr hs c hbz hcz
  have hU := (Real.le_sqrt dist_nonneg (by positivity)).mp hu
  have hi : ⟪e, (q + s • e) - p⟫ = s := by
    rw [real_inner_comm, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hplane q hq]
    ring
  have hd : ‖(q + s • e) - p‖ ^ 2 = dist p q ^ 2 + s ^ 2 := by
    rw [← dist_eq_norm, dist_comm p q]
    exact dist_normal_translate he (hplane q hq)
  rw [hi, hd, dist_comm (c _)] at hlower
  linarith only [hU, hlower, show (r + s) ^ 2 = r ^ 2 + 2 * r * s + s ^ 2 by ring]

open Book MeasureTheory

/-- Exact cross distances of the outward slabs in the doubled coordinate cubes,
from the outward-increment integral at the relative interior feet. -/
theorem doubled_cube_cross_distance {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ ι → X} {i : ι}
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p q : EuclideanSpace ℝ ι} (hp : p ∈ upperUnitCubeFacet i) (hq : q ∈ upperUnitCubeFacet i)
    {r s : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    dist (b (p + r • EuclideanSpace.single i 1)) (c (q + s • EuclideanSpace.single i 1)) ^ 2 =
      dist p q ^ 2 + (r + s) ^ 2 := by
  have hF : Convex ℝ (upperUnitCubeFacet i) := by
    intro u hu v hv a a₁ ha ha₁ hsum
    refine ⟨(convex_coordinateCube (ι := ι) (zero_le_one : (0 : ℝ) ≤ 1)) hu.1 hv.1 ha ha₁ hsum,
      ?_⟩
    simpa [PiLp.add_apply, PiLp.smul_apply, hu.2, hv.2] using hsum
  have hsub : upperUnitCubeFacet i ⊆ coordinateCube ι 2 := fun _ hz ↦
    interior_subset (coordinateCube_one_subset_interior_two hz.1)
  apply chart_sq_cross_distance (by simp) hr.1 hs.1 hF hp hq _ hsub
    (outward_tip_mem_coordinateCube_two hp hr) (outward_tip_mem_coordinateCube_two hq hs) hb hc
    (fun _ hz ↦ hbc hz.1)
  · exact chart_sq_cross_distance_lower_bound σ hX hb hc hbc hcmp hp hr
      (outward_tip_mem_coordinateCube_two hq hs)
  · intro z hz
    simp [EuclideanSpace.inner_single_right, hz.2, hp.2]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AxisRigidity
section
/-!
# Rigidity of the marked axes

In the normalized configuration of Lemma `axis-rigidity`, contraction of the
marked radii and equality in the sum of diameters force equality on every
radius. CAT(0) comparison then recovers the Euclidean metric between all the
points on different marked axes, including the interiors of the segments.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

variable {X : Type*} [MetricSpace X] {D : ℕ}

/-- Saturation of the total diameter forces every diameter and radius to
attain its Euclidean length. The two Boolean values index opposite signs. -/
theorem axis_diameters_and_radii_of_sum (o : X) (x : Fin D → Bool → X)
    {r : ℝ} (hr : ∀ i b, dist o (x i b) ≤ r)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * r * D) :
    (∀ i, dist (x i false) (x i true) = 2 * r) ∧
      (∀ i b, dist o (x i b) = r) := by
  have htri (i : Fin D) :
      dist (x i false) (x i true) ≤ dist o (x i false) + dist o (x i true) := by
    simpa only [dist_comm (x i false) o] using dist_triangle (x i false) o (x i true)
  have hdiam (i : Fin D) : dist (x i false) (x i true) ≤ 2 * r := by
    linarith [htri i, hr i false, hr i true]
  have hsum' : ∑ i, dist (x i false) (x i true) = ∑ _ : Fin D, (2 * r : ℝ) := by
    simpa [mul_comm] using hsum
  have heq (i : Fin D) : dist (x i false) (x i true) = 2 * r :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hdiam k)).mp hsum' i (Finset.mem_univ i)
  refine ⟨heq, ?_⟩
  intro i b
  cases b <;> linarith [heq i, htri i, hr i false, hr i true]

/-- The unit-normalized form of diameter saturation. -/
theorem axis_diameters_and_radii (o : X) (x : Fin D → Bool → X)
    (hr : ∀ i b, dist o (x i b) ≤ 1)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * D) :
    (∀ i, dist (x i false) (x i true) = 2) ∧ (∀ i b, dist o (x i b) = 1) := by
  simpa using axis_diameters_and_radii_of_sum o x hr (by simpa using hsum)

/-- Arclength parametrization of a marked unit diameter on `[-1,1]`, from
the negative endpoint to the positive endpoint. -/
noncomputable def axisSegment (h : CATZero X) (a b : X) (s : ℝ) : X :=
  CATZero.segment h a b ((s + 1) / 2)

private theorem axis_parameter {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (s + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem dist_axisSegment (h : CATZero X) {a b : X} (hab : dist a b = 2)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    dist (axisSegment h a b s) (axisSegment h a b t) = |s - t| := by
  rw [axisSegment, axisSegment, (CATZero.segment_spec h a b).2.2 _ (axis_parameter hs) _
    (axis_parameter ht), hab, ← sub_div, add_sub_add_right_eq_sub, abs_div]
  norm_num

theorem axis_origin_eq_mid (h : CATZero X) {o a b : X} (hab : dist a b = 2)
    (ha : dist o a = 1) (hb : dist o b = 1) : o = CATZero.mid h a b := by
  apply CATZero.eq_segment_of_dist h (t := 1/2) (by norm_num)
  · rw [dist_comm, ha, hab]
    norm_num
  · rw [hb, hab]
    norm_num

theorem axisSegment_zero (h : CATZero X) {o a b : X} (hab : dist a b = 2)
    (ha : dist o a = 1) (hb : dist o b = 1) : axisSegment h a b 0 = o := by
  simpa only [axisSegment, zero_add, CATZero.mid] using (axis_origin_eq_mid h hab ha hb).symm

/-- CAT(0) comparison on both halves of a marked diameter. If the squared
distances to its endpoints are bounded by the Euclidean perpendicular
values, every point on the diameter has that perpendicular distance. -/
theorem axis_perpendicular_distance (h : CATZero X) {o a b : X} (z : X)
    (hab : dist a b = 2) (ha : dist o a = 1) (hb : dist o b = 1)
    (hza : dist z a ^ 2 ≤ dist z o ^ 2 + 1)
    (hzb : dist z b ^ 2 ≤ dist z o ^ 2 + 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    dist z (axisSegment h a b s) ^ 2 = dist z o ^ 2 + s ^ 2 := by
  have upper (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      dist z (axisSegment h a b t) ^ 2 ≤ dist z o ^ 2 + t ^ 2 := by
    let u := (t + 1) / 2
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := axis_parameter ht
    have hc := CATZero.segment_cn h a b z hu
    change dist z (axisSegment h a b t) ^ 2 ≤ _ at hc
    rw [hab] at hc
    have hl := mul_le_mul_of_nonneg_left hza (sub_nonneg.mpr hu.2)
    have hr := mul_le_mul_of_nonneg_left hzb hu.1
    dsimp only [u] at *
    linarith
  have hneg : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hsep : dist (axisSegment h a b s) (axisSegment h a b (-s)) = 2 * |s| := by
    rw [dist_axisSegment h hab hs hneg, show s - -s = 2 * s by ring, abs_mul]
    norm_num
  have hmid : o = CATZero.mid h (axisSegment h a b s) (axisSegment h a b (-s)) := by
    apply CATZero.eq_segment_of_dist h (t := 1/2) (by norm_num)
    · rw [← axisSegment_zero h hab ha hb, dist_axisSegment h hab hs hzero, hsep, sub_zero]
      ring
    · rw [← axisSegment_zero h hab ha hb, dist_axisSegment h hab hzero hneg, hsep, zero_sub,
        neg_neg]
      ring
  have hc := CATZero.mid_cn h (axisSegment h a b s) (axisSegment h a b (-s)) z
  rw [← hmid, hsep, mul_pow, sq_abs] at hc
  exact le_antisymm (upper s hs) (by linarith [upper (-s) hneg])

/-- The Euclidean cross-distance formula for all pairs of points on
distinct marked diameters, up to and including the endpoints. -/
theorem axis_cross_distance (h : CATZero X) (o : X) (x : Fin D → Bool → X)
    (hr : ∀ i b, dist o (x i b) ≤ 1)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * D)
    (hcross : ∀ i j, i ≠ j → ∀ a b, dist (x i a) (x j b) ≤ Real.sqrt 2)
    {i j : Fin D} (hij : i ≠ j) {s t : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    dist (axisSegment h (x i false) (x i true) s) (axisSegment h (x j false) (x j true) t) ^ 2 =
      s ^ 2 + t ^ 2 := by
  obtain ⟨hd, hu⟩ := axis_diameters_and_radii o x hr hsum
  let p := axisSegment h (x i false) (x i true) s
  have hpo : dist p o = |s| := by
    rw [← axisSegment_zero h (hd i) (hu i false) (hu i true)]
    exact (dist_axisSegment h (hd i) hs (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)).trans
      (by rw [sub_zero])
  have hendpoint (b : Bool) : dist p (x j b) ^ 2 = 1 + s ^ 2 := by
    have hup (a : Bool) : dist (x j b) (x i a) ^ 2 ≤ dist (x j b) o ^ 2 + 1 := by
      have hsqrt := sq_le_sq₀ (dist_nonneg (x := x j b) (y := x i a)) (Real.sqrt_nonneg 2)
      have hsquare := hsqrt.mpr (hcross j i hij.symm b a)
      rw [Real.sq_sqrt (by norm_num)] at hsquare
      rw [dist_comm (x j b) o, hu]
      linarith
    rw [dist_comm]
    have he := axis_perpendicular_distance h (x j b) (hd i) (hu i false) (hu i true)
      (hup false) (hup true) hs
    simpa [p, dist_comm (x j b) o, hu] using he
  have hup (b : Bool) : dist p (x j b) ^ 2 ≤ dist p o ^ 2 + 1 := by
    rw [hendpoint, hpo, sq_abs]
    linarith
  have he := axis_perpendicular_distance h p (hd j) (hu j false) (hu j true)
    (hup false) (hup true) ht
  rwa [hpo, sq_abs] at he

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConeTranslate
section
/-! Signed translations along an axis in a CAT(0) cone. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

variable {X : Type*} [MetricSpace X] (T : ConeData X) (h : CATZero X)

/-- Translate by a signed amount along the axis whose ends are `c` and `d`. -/
noncomputable def signedTranslate (c d : X) (t : ℝ) (x : X) : X :=
  if 0 ≤ t then T.translate h c t x else T.translate h d (-t) x

/-- On the parallel set, the pairing is affine in the signed displacement. -/
theorem pairing_signedTranslate {c d x y : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) (hy : T.Parallel c d y) (t : ℝ) :
    T.pairing x (signedTranslate T h c d t y) = T.pairing x y + t * T.pairing c x := by
  by_cases ht : 0 ≤ t
  · simp only [signedTranslate, ht, ↓reduceIte]
    exact T.pairing_translate h hop hx hy ht
  · simp only [signedTranslate, ht, ↓reduceIte]
    rw [T.pairing_translate h (hop.symm T)
      (hx.symm T) (hy.symm T) (neg_nonneg.mpr (le_of_not_ge ht))]
    have he : T.pairing d x = -T.pairing c x := by
      unfold ConeData.Parallel at hx
      linarith
    rw [he, neg_mul_neg]

/-- The pairings of signed translates split off a Euclidean coordinate when
both base points are orthogonal to the axis. -/
theorem pairing_signedTranslates_of_orthogonal {c d x y : X} (hop : T.Opposite c d)
    (hc : T.normSq c = 1) (hcx : T.pairing c x = 0) (hdx : T.pairing d x = 0)
    (hcy : T.pairing c y = 0) (hdy : T.pairing d y = 0) (s t : ℝ) :
    T.pairing (signedTranslate T h c d s x) (signedTranslate T h c d t y) =
      T.pairing x y + s * t := by
  have hx : T.Parallel c d x := by simp [ConeData.Parallel, hcx, hdx]
  have hy : T.Parallel c d y := by simp [ConeData.Parallel, hcy, hdy]
  have hd : T.normSq d = 1 := hop.1.symm.trans hc
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · simp [signedTranslate, hs, ht, T.pairing_translates_same h hop hx hy hs ht, hcy, hcx, hc]
  · have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    simp [signedTranslate, hs, ht, T.pairing_translates_opposite h hop hx hy hs ht', hcy, hcx, hc]
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    simp [signedTranslate, hs, ht, T.pairing_translates_opposite h (hop.symm T) (hx.symm T)
      (hy.symm T) hs' ht, hdy, hdx, hd]
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    simp [signedTranslate, hs, ht, T.pairing_translates_same h (hop.symm T) (hx.symm T)
      (hy.symm T) hs' ht', hdy, hdx, hd]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConeFlat
section
/-!
# Euclidean flats spanned by orthogonal axes

In a CAT(0) cone, suppose the two unit endpoints of each marked axis are
opposite and every pairing between different axes vanishes. Successive
translations along the axes realize the Euclidean inner product on their
span. This proves the flat construction in Lemma `axis-rigidity`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction
open scoped BigOperators

section

variable {X : Type*} [MetricSpace X] {D : ℕ}

/-- Translate the cone vertex in the coordinate directions from a finite
set. The resulting map has the prescribed scalar products, and the unused
axes remain orthogonal to every point in its image. -/
private theorem exists_partial_flat (T : ConeData X) (h : CATZero X)
    (x : Fin D → Bool → X) (hunit : ∀ i a, T.normSq (x i a) = 1)
    (hopp : ∀ i, T.Opposite (x i false) (x i true))
    (hcross : ∀ i j, i ≠ j → ∀ a b, T.pairing (x i a) (x j b) = 0)
    (s : Finset (Fin D)) :
    ∃ f : EuclideanSpace ℝ (Fin D) → X,
      (∀ u v, T.pairing (f u) (f v) = ∑ i ∈ s, u i * v i) ∧
      ∀ j ∉ s, ∀ b u, T.pairing (x j b) (f u) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ T.vertex, by simp, ?_⟩
    intro j _ b u
    exact (T.pairing_comm _ _).trans (T.pairing_vertex _)
  | @insert i s hi ih =>
    obtain ⟨f, hdot, horth⟩ := ih
    refine ⟨fun u ↦ signedTranslate T h (x i false) (x i true) (u i) (f u), ?_, ?_⟩
    · intro u v
      rw [pairing_signedTranslates_of_orthogonal T h (hopp i) (hunit i false)
        (horth i hi false u) (horth i hi true u) (horth i hi false v) (horth i hi true v),
        hdot, Finset.sum_insert hi, add_comm]
    · intro j hj b u
      have hji : j ≠ i := fun he ↦ hj (Finset.mem_insert.mpr (Or.inl he))
      have hjs : j ∉ s := fun hs ↦ hj (Finset.mem_insert_of_mem hs)
      have hp : T.Parallel (x i false) (x i true) (x j b) := by
        simp [ConeData.Parallel, hcross i j hji.symm]
      have hfu : T.Parallel (x i false) (x i true) (f u) := by
        simp [ConeData.Parallel, horth i hi]
      rw [pairing_signedTranslate T h (hopp i) hp hfu,
        horth j hjs, hcross i j hji.symm, mul_zero, add_zero]

/-- A finite collection of opposite unit pairs which are orthogonal across
different axes spans an isometrically embedded Euclidean space. -/
theorem exists_isometry_of_orthogonal_axes (T : ConeData X) (h : CATZero X)
    (x : Fin D → Bool → X) (hunit : ∀ i a, T.normSq (x i a) = 1)
    (hopp : ∀ i, T.Opposite (x i false) (x i true))
    (hcross : ∀ i j, i ≠ j → ∀ a b, T.pairing (x i a) (x j b) = 0) :
    ∃ f : EuclideanSpace ℝ (Fin D) → X, Isometry f := by
  obtain ⟨f, hdot, _⟩ := exists_partial_flat T h x hunit hopp hcross Finset.univ
  refine ⟨f, Isometry.of_dist_eq fun u v ↦ ?_⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [T.dist_sq, ← T.pairing_self, ← T.pairing_self, hdot, hdot, hdot,
    EuclideanSpace.dist_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]; ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end
