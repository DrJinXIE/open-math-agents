-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0164
import OAI.Fused.B0078x0
import OAI.Fused.B0053
import OAI.Fused.B0058x1
import OAI.Fused.B0039

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookBlowup
section
/-!
# Pointed blow-ups with placement prices

A transport-controlled price on a finite list of sites descends to the pointed
metric ultralimit. Its value is the limit for every bounded representative
of a placement, so one can use the explicit page and geodesic representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter
open scoped Topology Classical

variable {X : Type*} [MetricSpace X]

/-- Blow-up at `o` along positive scales `s n`, with distances divided by `s n`. -/
abbrev Blowup (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Space (U := ω) (X := fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X)
    (o := fun _ ↦ ⟨o⟩)

/-- CAT(0) comparison holds in the pointed blow-up. -/
theorem blowup_catZero (hX : CATZero X) (ω : Ultrafilter ℕ) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (o : X) : CATZero (Blowup ω hs o) :=
  MetricLimit.catZero (fun _ ↦ MetricScale.catZero hX)

/-- Bounded representatives in the rescaled spaces. -/
abbrev BlowupSection (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Bounded ω (fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X) (fun _ ↦ ⟨o⟩)

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)

private noncomputable def representative (b : Blowup ω hs o) : BlowupSection ω hs o :=
  (SeparationQuotient.surjective_mk b).choose

private theorem representative_point (b : Blowup ω hs o) :
    MetricLimit.point (representative ω hs o b) = b :=
  (SeparationQuotient.surjective_mk b).choose_spec

private theorem section_dist_tendsto (p q : BlowupSection ω hs o) :
    Tendsto (fun n ↦ dist (p.val n).val (q.val n).val / s n) (ω : Filter ℕ)
      (𝓝 (dist (MetricLimit.point p) (MetricLimit.point q))) := by
  simpa only [div_eq_inv_mul, ← MetricScale.dist_eq] using MetricLimit.tendsto_point_dist p q

private abbrev Stage (n : ℕ) (X : Type*) := MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X

private noncomputable def stagePrice {I : Type*} (price : (I → X) → ℝ) (n : ℕ) (u : I → Stage hs n X) : ℝ :=
  price (fun i ↦ (u i).val) / s n

private theorem stagePrice_transport {I : Type*} [Fintype I] (price : (I → X) → ℝ) (w : I → ℝ)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i)
    (n : ℕ) (u v : I → Stage hs n X) :
    dist (stagePrice hs price n u) (stagePrice hs price n v) ≤ ∑ i, dist (u i) (v i) * w i := by
  simp only [stagePrice, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs n)]
  rw [div_eq_inv_mul]
  simpa only [Real.dist_eq, MetricScale.dist_eq, mul_assoc, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (ht (fun i ↦ (u i).val) (fun i ↦ (v i).val)) (inv_nonneg.mpr (hs n).le)

/-- A finite placement price has a common value on the ultralimit for all
representatives of each site. The collapsed price and weighted transport
inequality are inherited from the original space. -/
theorem exists_blowup_placement_price {I : Type*} [Fintype I]
    (w : I → ℝ) (price : (I → X) → ℝ)
    (hz : ∀ p : X, price (fun _ ↦ p) = 0)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i) :
    ∃ D : (I → Blowup ω hs o) → ℝ,
      (∀ z : I → BlowupSection ω hs o,
        Tendsto (fun n ↦ price (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
          (𝓝 (D (fun i ↦ MetricLimit.point (z i))))) ∧
      (∀ b, D (fun _ ↦ b) = 0) ∧
      ∀ u v, dist (D u) (D v) ≤ ∑ i, dist (u i) (v i) * w i := by
  let H := stagePrice hs price
  have hzero (n : ℕ) (p : Stage hs n X) : H n (fun _ ↦ p) = 0 := by
    simp [H, stagePrice, hz]
  have hmove := stagePrice_transport hs price w ht
  exact ⟨_, tendsto_metricLimitPrice w H hzero hmove,
    metricLimitPrice_spec w H hzero hmove⟩

/-- A single diagonal price on all finite subsets of the blow-up. -/
noncomputable def blowupDiagonal (δ : Finset X → ℝ) (S : Finset (Blowup ω hs o)) : ℝ :=
  limUnder (ω : Filter ℕ) (fun n ↦ δ (S.image fun b ↦ ((representative ω hs o b).val n).val) / s n)

/-- Repeated limiting sites and different representatives give the same
diagonal price. Only the transport inequality at the given arity is needed. -/
theorem tendsto_blowupDiagonal {I : Type*} [Fintype I] [Nonempty I]
    (δ : Finset X → ℝ) (hz : ∀ x, δ {x} = 0)
    (ht : ∀ u v : I → X, dist (δ (Finset.univ.image u)) (δ (Finset.univ.image v))
      ≤ ∑ i, dist (u i) (v i)) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ δ (Finset.univ.image fun i ↦ ((z i).val n).val) / s n)
      (ω : Filter ℕ)
      (𝓝 (blowupDiagonal ω hs o δ (Finset.univ.image fun i ↦ MetricLimit.point (z i)))) := by
  let b (i : I) := MetricLimit.point (z i)
  let r (i : I) := representative ω hs o (b i)
  obtain ⟨D, hD, _, _⟩ := exists_blowup_placement_price ω hs o (fun _ : I ↦ 1)
    (fun u ↦ δ (Finset.univ.image u))
    (by simpa only [Finset.image_const Finset.univ_nonempty] using hz) (by simpa using ht)
  have hc := hD r
  have he : (fun i ↦ MetricLimit.point (r i)) = b := funext (fun i ↦ representative_point _ _ _ _)
  rw [he] at hc
  have hval : blowupDiagonal ω hs o δ (Finset.univ.image b) = D b := by
    simpa only [blowupDiagonal, Finset.image_image, Function.comp_def, r] using hc.limUnder_eq
  rw [show (fun i ↦ MetricLimit.point (z i)) = b from rfl, hval]
  exact hD z

/-- The spectral prices on the complete list of sites of the pointed blow-up,
obtained from the field's original spectral prices at each rescaling. -/
noncomputable def blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (Blowup ω hs o) :=
  H.blowup ω s hs (fun n b ↦ ((representative ω hs o b).val n).val)
    (MetricLimit.point (⟨fun _ ↦ ⟨o⟩, 0, fun _ ↦ by simp⟩ : BlowupSection ω hs o))
    (fun p q ↦ by simpa only [representative_point] using
      section_dist_tendsto ω hs o (representative ω hs o p) (representative ω hs o q))

/-- Every choice of bounded representatives computes the constructed spectral
price of every placed tensor in the pointed blow-up. -/
theorem tendsto_blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ H.price T (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
      (𝓝 ((blowupSpectralPrices ω hs o H).price T (MetricLimit.point ∘ z))) := by
  refine tendsto_metricLimitPrice (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i)))
    (stagePrice hs (H.price T)) ?_ ?_ z
  · intro n p
    simp [stagePrice, H.collapsed]
  · exact stagePrice_transport hs (H.price T) _ (H.transport T)

/-- Synchronized geodesic convexity of a tensor price persists for that
tensor in the pointed blow-up. -/
theorem blowupSpectralPrices_jointConvex {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (hX : CATZero X) {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K)
    (hc : ∀ u v : I → X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      P.price T (fun i ↦ CATZero.segment hX (u i) (v i) t) ≤
        (1 - t) * P.price T u + t * P.price T v)
    (u v : I → Blowup ω hs o) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (blowupSpectralPrices ω hs o P).price T
        (fun i ↦ CATZero.segment (blowup_catZero hX ω hs o) (u i) (v i) t) ≤
      (1 - t) * (blowupSpectralPrices ω hs o P).price T u +
        t * (blowupSpectralPrices ω hs o P).price T v := by
  refine metricLimitPrice_jointConvex (fun _ ↦ MetricScale.catZero hX)
    (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i))) (stagePrice hs (P.price T))
    (fun _ _ ↦ by simp [stagePrice, P.collapsed])
    (stagePrice_transport hs _ _ (P.transport T)) ?_ u v ht
  intro n x y r hr
  dsimp only [stagePrice]
  simp only [MetricScale.val_segment hX _ _ hr]
  simpa only [add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (hc (fun i ↦ (x i).val) (fun i ↦ (y i).val) r hr) (hs n).le

/-- Taking the price of the occupied diagonal commutes with the pointed blow-up.
The equality holds for every finite set of limit sites, regardless of its
ambient universe. -/
theorem blowupDiagonal_spectralPrices {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (S : Finset (Blowup ω hs o)) (hS : S.Nonempty) :
    blowupDiagonal ω hs o P.diagonal S = (blowupSpectralPrices ω hs o P).diagonal S := by
  let b (i : Fin S.card) := (S.equivFin.symm i).val
  let z (i : Fin S.card) := representative ω hs o (b i)
  let _ : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp hS.card_pos
  have hb : Finset.univ.image b = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).prop
    · intro hy
      exact ⟨S.equivFin ⟨y, hy⟩, by simp [b]⟩
  have hr : MetricLimit.point ∘ z = b := funext (fun i ↦ representative_point _ _ _ _)
  have h₁ := tendsto_blowupDiagonal ω hs o P.diagonal P.diagonal_singleton P.diagonal_transport z
  have hzset : (Finset.univ.image fun i ↦ MetricLimit.point (z i)) = S := by
    change Finset.univ.image (MetricLimit.point ∘ z) = S
    rw [hr, hb]
  rw [hzset] at h₁
  have h₂ := tendsto_blowupSpectralPrices ω hs o P (SiteTensor.Raw.diagonal (Fin S.card) K (Fin 2)) z
  rw [hr, SpectralPlacementPrices.price_binaryDiagonal_eq, hb] at h₂
  exact tendsto_nhds_unique h₁ (by simpa only [P.price_binaryDiagonal_eq] using h₂)

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookTangentLimit
section
/-!
# The tangent flat and the point on the other page in the metric ultralimit

In the pointed ultralimit with distances divided by `hₙ`, the points with
coordinates `y + hₙ v` realize a whole Euclidean flat. The points at fraction
`hₙ M` on the geodesic toward `x` realize the point `b_M` in `eq:book-tangent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
  {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
  {y : E} (hy : U ∈ 𝓝 y)

/-- The bounded representative of a page direction, using the center until
the coordinates are inside the patch. -/
noncomputable def pageSection (v : E) : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if y + s n • v ∈ U then φ (y + s n • v) else φ y⟩, ‖v‖, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [hφ y (mem_of_mem_nhds hy) _ hn, dist_comm, dist_eq_norm]
    simp [norm_smul, Real.norm_of_nonneg (hs n).le, (hs n).ne']
  · simp

/-- The page coordinates in the pointed ultralimit. -/
noncomputable def tangentFlat (v : E) : Blowup ω hs (φ y) :=
  MetricLimit.point (pageSection ω hs hφ hy v)

variable (hX : CATZero X) (x : X) {M : ℝ} (hM : 0 ≤ M)

/-- The bounded representative on the segment to the fixed ambient point. -/
noncomputable def raySection : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if s n * M ≤ 1 then CATZero.segment hX (φ y) x (s n * M) else φ y⟩,
    M * dist (φ y) x, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [CATZero.segment_left hX (φ y) x ⟨mul_nonneg (hs n).le hM, hn⟩]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hs n).ne', one_mul]
  · simpa using mul_nonneg hM (dist_nonneg (x := φ y) (y := x))

/-- The manuscript's `b_M` in the metric ultralimit. -/
noncomputable def tangentRayPoint : Blowup ω hs (φ y) :=
  MetricLimit.point (raySection ω hs hX x hM)

variable (hω : (ω : Filter ℕ) ≤ atTop) (h₀ : Tendsto s atTop (𝓝 0))

include hy h₀ in
private theorem eventually_in_patch (v : E) : ∀ᶠ n in atTop, y + s n • v ∈ U := by
  have hlim : Tendsto (fun n ↦ y + s n • v) atTop (𝓝 y) := by
    simpa using (h₀.smul_const v).const_add y
  exact hlim hy

include h₀ in
/-- The representative of a fixed flat direction eventually has the manuscript's
unclamped coordinates. -/
theorem eventually_pageSection (v : E) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy v).val n).val = φ (y + s n • v) := by
  classical
  filter_upwards [eventually_in_patch hy h₀ v] with n hn
  simp [pageSection, hn]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
include h₀ in
/-- The apex representative eventually equals the point at fraction `s n * M`
on the original geodesic. -/
theorem eventually_raySection :
    ∀ᶠ n in atTop, ((raySection (φ := φ) (y := y) ω hs hX x hM).val n).val =
      CATZero.segment hX (φ y) x (s n * M) := by
  classical
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hscale.eventually_lt_const zero_lt_one] with n hn
  simp [raySection, hn.le]

include h₀ hM in
/-- For a corner of the original patch, its contracted displacement in the
blow-up is represented by the same fractional geodesic construction used for
the apex. This identifies the two descriptions of the sites `A_{h,M}`. -/
theorem eventually_pageSection_segment {z : E} (hz : z ∈ U) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy (M • (z - y))).val n).val =
      CATZero.segment hX (φ y) (φ z) (s n * M) := by
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [eventually_pageSection ω hs hφ hy h₀ (M • (z - y)),
    eventually_in_patch hy h₀ (M • (z - y)), hscale.eventually_lt_const zero_lt_one]
    with n he hin hn
  rw [he]
  let t := s n * M
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hs n).le hM, hn.le⟩
  have hcoord : y + s n • M • (z - y) = AffineMap.lineMap y z t := by
    rw [smul_smul, AffineMap.lineMap_apply_module', add_comm]
  apply CATZero.eq_segment_of_dist hX ht
  · rw [hφ y (mem_of_mem_nhds hy) _ hin, hφ y (mem_of_mem_nhds hy) z hz, hcoord,
      dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [hφ _ hin z hz, hφ y (mem_of_mem_nhds hy) z hz, hcoord, dist_comm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

include hω h₀ in
/-- The rescaled page gives an isometric copy of the entire Euclidean space. -/
theorem isometry_tangentFlat : Isometry (tangentFlat ω hs hφ hy) := by
  classical
  apply Isometry.of_dist_eq
  intro v w
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  apply (tendsto_const_nhds (x := dist v w)).congr'
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (eventually_in_patch hy h₀ w)]
    with n hv hw
  rw [MetricScale.dist_eq]
  dsimp only [pageSection]
  rw [ite_eq_left hv, ite_eq_left hw, hφ _ hv _ hw, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (hs n).le, ← mul_assoc,
    inv_mul_cancel₀ (hs n).ne', one_mul]

include hω h₀ in
/-- Equation `eq:book-tangent` in the actual pointed metric ultralimit. -/
theorem tangentRayPoint_dist_tangentFlat [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) :
    dist (tangentRayPoint (φ := φ) (y := y) ω hs hX x hM) (tangentFlat ω hs hφ hy v) =
      dist (M • liftedDirection g (dist (φ y) x)) (horizontal v) := by
  classical
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  have hpos : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀, Eventually.of_forall hs⟩
  have ht := (tendsto_tangent_dist hX hφ hy x hg v hM).comp (hpos.mono_left hω)
  apply ht.congr'
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (hscale.eventually_lt_const zero_lt_one)]
    with n hv hn
  rw [MetricScale.dist_eq]
  dsimp only [pageSection, raySection, Function.comp_apply]
  rw [ite_eq_left hv, ite_eq_left hn.le, div_eq_inv_mul]

include hω h₀ in
/-- The convex hull of the full flat and the Euclidean point `MX` embeds
isometrically in the rescaled ultralimit, taking the marked sites to their
actual bounded representatives. -/
theorem exists_tangentHull_isometry [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) :
    let A := M • liftedDirection g (dist (φ y) x)
    ∃ F : flatApexHull A.fst A.snd → Blowup ω hs (φ y), Isometry F ∧
      (∀ v, F ⟨horizontal v, flatApexHull_base_mem _ _ v⟩ = tangentFlat ω hs hφ hy v) ∧
      F ⟨A, flatApexHull_apex_mem _ _⟩ = tangentRayPoint (φ := φ) (y := y) ω hs hX x hM := by
  let A := M • liftedDirection g (dist (φ y) x)
  refine cat0_flatApexHull_isometry (isCAT0_of_catZero (blowup_catZero hX ω hs (φ y)))
    (isometry_tangentFlat ω hs hφ hy hω h₀) _ A.fst A.snd ?_ ?_
  · change 0 ≤ M * (dist (φ y) x * Real.sqrt (1 - ‖g‖ ^ 2))
    positivity
  · intro v
    rw [tangentRayPoint_dist_tangentFlat ω hs hφ hy hX x hM hω h₀ hg v]
    change dist A (horizontal v) ^ 2 = _
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp [horizontal]

include hω h₀ in
/-- Spectral prices on the Euclidean convex hull of the tangent flat and `MX`.
They compute the limits of the original placed tensor prices for any bounded
representatives of the marked sites. -/
theorem exists_tangentHull_spectralPrices [CompleteSpace E] {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) :
    let A := M • liftedDirection g (dist (φ y) x)
    ∃ (F : flatApexHull A.fst A.snd → Blowup ω hs (φ y))
      (Q : SpectralPlacementPrices K (flatApexHull A.fst A.snd)), Isometry F ∧
      (∀ v, F ⟨horizontal v, flatApexHull_base_mem _ _ v⟩ = tangentFlat ω hs hφ hy v) ∧
      F ⟨A, flatApexHull_apex_mem _ _⟩ = tangentRayPoint (φ := φ) (y := y) ω hs hX x hM ∧
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K) (p : I → flatApexHull A.fst A.snd)
        (z : I → BlowupSection ω hs (φ y)), (∀ i, MetricLimit.point (z i) = F (p i)) →
        Tendsto (fun n ↦ P.price T (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
          (𝓝 (Q.price T p)) := by
  obtain ⟨F, hF, hb, ha⟩ := exists_tangentHull_isometry ω hs hφ hy hX x hM hω h₀ hg
  refine ⟨F, (blowupSpectralPrices ω hs (φ y) P).pullback F hF, hF, hb, ha, ?_⟩
  intro I _ T p z hz
  have h := tendsto_blowupSpectralPrices ω hs (φ y) P T z
  rwa [show MetricLimit.point ∘ z = F ∘ p from funext hz] at h

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PricePlanePatch
section
/-! # A spectral plane from a nonhorizontal tangent direction

The convex hull of a line and a positive-height apex contains the entire
open strip strictly between them. Blowing up at half the height gives
spectral prices on the whole Euclidean plane over the same field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology Set WithLp

/-- The hull of a horizontal flat and a positive-height apex contains
the entire strip of intermediate heights. -/
theorem mem_flatApexHull_of_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {H : ℝ} (hH : 0 < H) (z : Book.Lift E) (hz : z.snd ∈ Ioo 0 H) :
    z ∈ flatApexHull a H := by
  let t := z.snd / H
  have ht₀ : 0 ≤ t := div_nonneg hz.1.le hH.le
  have ht₁ : t < 1 := (div_lt_one hH).2 hz.2
  let v := (1-t)⁻¹ • (z.fst - t • a)
  have hm := (convex_convexHull ℝ _)
    (flatApexHull_base_mem a H v) (flatApexHull_apex_mem a H)
    (sub_nonneg.mpr ht₁.le) ht₀ (sub_add_cancel 1 t)
  have he : (1-t) • toLp 2 (v, (0 : ℝ)) + t • toLp 2 (a, H) = z := by
    apply ofLp_injective
    apply Prod.ext
    · change (1-t) • ((1-t)⁻¹ • (z.fst - t • a)) + t • a = z.fst
      rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr ht₁).ne', one_smul, sub_add_cancel]
    · change (1-t) * 0 + (z.snd / H) * H = z.snd
      simp [hH.ne']
  rwa [he] at hm

/-- Prices on a neighborhood of a point of a Euclidean space induce prices
on the entire space by integer magnification about that point. -/
def SpectralPlacementPrices.ofNeighborhood {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] {U : Set E} {o : E} (hU : U ∈ 𝓝 o) (P : SpectralPlacementPrices K U) :
    SpectralPlacementPrices K E := by
  classical
  let φ (x : E) : U := if h : x ∈ U then ⟨x,h⟩ else ⟨o, mem_of_mem_nhds hU⟩
  have hφ : ∀ x ∈ U, ∀ y ∈ U, dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    simp only [φ, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq]
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) : ℝ := 1 / (n+1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  exact (Book.blowupSpectralPrices ω hs (φ o) P).pullback (Book.tangentFlat ω hs hφ hU)
    (Book.isometry_tangentFlat ω hs hφ hU (Ultrafilter.of_le _)
      tendsto_one_div_add_atTop_nhds_zero_nat)

/-- A nonhorizontal apex over a spectral line yields the same field's
spectral prices on the full two-dimensional Euclidean space. -/
def SpectralPlacementPrices.planeOfFlatApexHull {K : Type*} [Field K] {a H : ℝ} (hH : 0 < H)
    (P : SpectralPlacementPrices K (flatApexHull a H)) :
    SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)) := by
  let c : Book.Lift ℝ := toLp 2 (a, H/2)
  have hc : c.snd ∈ Ioo (0 : ℝ) H := ⟨by change 0 < H/2; linarith, by change H/2 < H; linarith⟩
  have hn : flatApexHull a H ∈ 𝓝 c :=
    mem_of_superset ((show Continuous (fun x : Book.Lift ℝ ↦ x.snd) from WithLp.continuous_snd ..).continuousAt (Ioo_mem_nhds hc.1 hc.2))
      (fun z hz ↦ mem_flatApexHull_of_height a hH z hz)
  let f (x : EuclideanSpace ℝ (Fin 2)) : Book.Lift ℝ := toLp 2 (x 0, x 1)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [WithLp.prod_dist_eq_of_L2, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    rfl
  exact (P.ofNeighborhood hn).pullback f hf

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.NonTreePlane
section
/-! # A four-point violation yields a spectral Euclidean plane

This is the non-tree implication of the spectral geometry theorem used in both
manuscripts. The ambient space carries the tensor prices and satisfies the
CAT(0) comparison condition. A four-point violation gives an interval on
which distance to an off-segment point has an interior derivative of norm
strictly below one. Its tangent hull contains an open Euclidean disk.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set HyperbolicObstruction
open scoped Topology

variable {F X : Type*} [Field F] [MetricSpace X] (P : SpectralPlacementPrices F X) (hX : CATZero X)

include P hX

private theorem plane_of_side_defect {L t : ℝ} {c : ℝ → X} {z : X}
    (hc : ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L, dist (c s) (c u) = dist s u)
    (ht : t ∈ Ioo 0 L) (hpos : 0 < dist (c t) z)
    (hl : dist (c 0) z - t < dist (c t) z)
    (hr : dist (c L) z - (L-t) < dist (c t) z) :
    Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
  let f (s : ℝ) := dist (c s) z
  have hLip : LipschitzOnWith 1 f (Icc 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← hc x hx y hy] using
      abs_dist_sub_le (c x) (c y) z
  have hcv := cat0_patch_convexOn_dist (isCAT0_of_catZero hX) (convex_Icc 0 L) hc z
  obtain ⟨y, hy, hfy, hdiff, hsmall⟩ := exists_nonunit_slope hLip hcv ht hpos hl hr
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) : ℝ := 1 / (n+1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hU : Icc 0 L ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  obtain ⟨_, Q, _⟩ := Book.exists_tangentHull_spectralPrices ω hs hc hU hX z
    (M := 1) zero_le_one (Ultrafilter.of_le _)
    tendsto_one_div_add_atTop_nhds_zero_nat P hdiff.hasDerivAt.hasGradientAt'
  apply Nonempty.intro (Q.planeOfFlatApexHull ?_)
  change 0 < (1 : ℝ) * (f y * Real.sqrt (1 - ‖deriv f y‖ ^ 2))
  rw [one_mul]
  apply mul_pos hfy (Real.sqrt_pos.mpr ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (deriv f y), abs_nonneg (deriv f y),
    mul_pos (sub_pos.mpr hsmall) (show 0 < 1 + |deriv f y| by positivity)]

/-- Price-preserving CAT(0) realization of a strict four-point violation
suffices to produce a spectral plane over the same field. -/
theorem spectralPlane_of_fourPointDefect (a b z w : X)
    (hbad : max (dist a z + dist b w) (dist a w + dist b z) < dist a b + dist z w) :
    Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
  let L := dist a b
  have hL : 0 < L := by
    apply dist_pos.mpr
    rintro rfl
    rw [dist_self, zero_add, max_lt_iff] at hbad
    linarith [dist_triangle_left z w a]
  let c (t : ℝ) := CATZero.segment hX a b (t/L)
  have hfrac {t : ℝ} (ht : t ∈ Icc 0 L) : t/L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  have hc (s : ℝ) (hs : s ∈ Icc 0 L) (u : ℝ) (hu : u ∈ Icc 0 L) :
      dist (c s) (c u) = dist s u := by
    dsimp only [c]
    rw [CATZero.segment_dist hX a b (hfrac hs) (hfrac hu)]
    change |s/L - u/L| * L = _
    rw [← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne', Real.dist_eq]
  have hc0 : c 0 = a := by simp [c, (CATZero.segment_spec hX a b).1]
  have hcL : c L = b := by simp [c, hL.ne', (CATZero.segment_spec hX a b).2.1]
  let t (x : X) := (dist a x - dist b x + L)/2
  let h (x : X) := (dist a x + dist b x - L)/2
  have ht (x : X) : t x ∈ Icc 0 L := by
    dsimp [t,L]
    constructor <;> linarith [dist_triangle_left b x a, dist_triangle a b x, dist_comm b a]
  have hh (x : X) : 0 ≤ h x := by
    dsimp [h,L]
    linarith [dist_triangle_right a b x]
  have deficient : h z < dist (c (t z)) z ∨ h w < dist (c (t w)) w := by
    by_contra! hneg
    have tri := dist_triangle z (c (t z)) w
    have tri' := dist_triangle (c (t z)) (c (t w)) w
    rw [dist_comm z (c (t z))] at tri
    rw [hc _ (ht z) _ (ht w), Real.dist_eq] at tri'
    rw [max_lt_iff] at hbad
    cases le_total (t z) (t w) with
    | inl hz =>
      rw [abs_of_nonpos (sub_nonpos.mpr hz)] at tri'
      dsimp [h,t,L] at hneg tri'
      linarith [hneg.1,hneg.2,hbad.1,hbad.2]
    | inr hw =>
      rw [abs_of_nonneg (sub_nonneg.mpr hw)] at tri'
      dsimp [h,t,L] at hneg tri'
      linarith [hneg.1,hneg.2,hbad.1,hbad.2]
  have directly (x : X) (hd : h x < dist (c (t x)) x) :
      Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
    have hl : dist a x - t x = h x := by dsimp [t,h]; ring
    have hr : dist b x - (L - t x) = h x := by dsimp [t,h]; ring
    have hit : t x ∈ Ioo 0 L := by
      constructor
      · apply lt_of_le_of_ne (ht x).1
        intro eq
        rw [← eq, hc0] at hd
        linarith [hl]
      · apply lt_of_le_of_ne (ht x).2
        intro eq
        rw [eq, hcL] at hd
        linarith [hr]
    exact plane_of_side_defect P hX hc hit ((hh x).trans_lt hd)
      (by rwa [hc0,hl]) (by rwa [hcL,hr])
  exact deficient.elim (directly z) (directly w)

end SpectralBooks
end LinearAlgebra
end OAI
end
