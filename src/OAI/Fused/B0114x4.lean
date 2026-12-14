-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0078x0
import OAI.Fused.B0114x3
import OAI.Fused.B0042x3
import OAI.Fused.B0079x0

-- SOURCE OAI.LinearAlgebra.SpectralBooks.NormPatch
section
/-! # Finite spectral realizations on an open patch of a normed space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

universe w
variable {K V : Type*} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each nonempty finite subset of a patch has the distances, up to positive scale,
of a configuration in a spectral space over the fixed field. Values of the placement
away from the finite subset are unrestricted. -/
def HasFiniteSpectralRealizationsOn (K : Type*) [Field K] {Y : Type*} [MetricSpace Y]
    (U : Set Y) : Prop :=
  ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
    ∃ (X : Type w) (_ : MetricSpace X) (_ : SpectralPlacementPrices K X) (c : ℝ),
      0 < c ∧ ∃ f : Y → X, ∀ p ∈ S, ∀ q ∈ S, dist (f p) (f q) = c * dist p q

/-- A translation followed by uniform shrinking puts any finite configuration in the patch. -/
theorem exists_scaled_configuration_in_open {U : Set V} (hU : U.Nonempty) (ho : IsOpen U)
    (S : Finset V) : ∃ a : V, ∃ s : ℝ, 0 < s ∧ ∀ p ∈ S, a + s • p ∈ U := by
  obtain ⟨a, ha⟩ := hU
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p ∈ S, a + s • p ∈ U := by
    apply (Filter.eventually_all_finset S).mpr
    intro p _
    have ht : Tendsto (fun s : ℝ ↦ a + s • p) (𝓝[>] 0) (𝓝 a) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const p).const_add a
    exact ht (ho.mem_nhds ha)
  obtain ⟨s, hs, hpos⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨a, s, hpos, hs⟩

/-- To realize an arbitrary finite configuration, first move it into the open patch
and multiply the two positive scales. -/
theorem HasFiniteSpectralRealizationsOn.univ_of_open {U : Set V}
    (h : HasFiniteSpectralRealizationsOn.{w} K U) (hne : U.Nonempty) (ho : IsOpen U) :
    HasFiniteSpectralRealizationsOn.{w} K (Set.univ : Set V) := by
  classical
  intro S hS _
  obtain ⟨a, s, hs, hpatch⟩ := exists_scaled_configuration_in_open hne ho S
  let j (p : V) := a + s • p
  have hsub : (↑(S.image j) : Set V) ⊆ U := by
    rintro _ hp
    obtain ⟨p, hmem, rfl⟩ := Finset.mem_image.mp hp
    exact hpatch p hmem
  obtain ⟨X, m, P, c, hc, f, hf⟩ := h (S.image j) (hS.image j) hsub
  refine ⟨X, m, P, c * s, mul_pos hc hs, f ∘ j, ?_⟩
  intro p hp q hq
  rw [Function.comp_apply, Function.comp_apply,
    hf _ (Finset.mem_image_of_mem j hp) _ (Finset.mem_image_of_mem j hq)]
  simp [j, dist_smul₀, Real.norm_of_nonneg hs.le, mul_assoc]

/-- An isometric embedding of the patch into one spectral space realizes every finite
configuration in the patch. -/
theorem HasFiniteSpectralRealizationsOn.of_isometry {X : Type w} [MetricSpace X]
    {Y : Type*} [MetricSpace Y]
    (P : SpectralPlacementPrices K X) {U : Set Y} (f : U → X) (hf : Isometry f) :
    HasFiniteSpectralRealizationsOn.{w} K U := by
  classical
  intro S hS hSU
  obtain ⟨p, hp⟩ := hS
  let j (v : Y) : U := if hv : v ∈ U then ⟨v, hv⟩ else ⟨p, hSU hp⟩
  refine ⟨X, inferInstance, P, 1, zero_lt_one, f ∘ j, ?_⟩
  intro x hx y hy
  simp [hf.dist_eq, j, hSU hx, hSU hy, Subtype.dist_eq]

/-- An ultrafilter on finite subsets makes all the finite realizations compatible.
Each fixed pair of distances agrees exactly after rescaling on a tail. -/
theorem HasFiniteSpectralRealizationsOn.prices {Y : Type*} [MetricSpace Y] [Nonempty Y]
    (h : HasFiniteSpectralRealizationsOn.{w} K (Set.univ : Set Y)) :
    Nonempty (SpectralPlacementPrices K Y) := by
  classical
  let o : Y := Classical.arbitrary Y
  choose X m P c hc f hf using fun S : Finset Y ↦
    h (insert o S) (Finset.insert_nonempty _ _) (Set.subset_univ _)
  let ω := Ultrafilter.of (atTop : Filter (Finset Y))
  refine ⟨SpectralPlacementPrices.blowupFamily P ω c hc f o fun x y ↦ ?_⟩
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x,y} : Finset Y)] with S hS
  rw [hf _ _ (Finset.mem_insert_of_mem (hS (by simp))) _
    (Finset.mem_insert_of_mem (hS (by simp))), mul_div_cancel_left₀ _ (hc S).ne']

/-- The distances of a finite normalized spectral wire metric give a spectral-space
realization on taking the metric quotient of its sites. -/
theorem hasFiniteSpectralRealizationsOn_of_wireMetrics {Y : Type*} [MetricSpace Y] {U : Set Y}
    (h : ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
        (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} J K → _ → Prop))
        (c : ℝ), 0 < c ∧ ∃ f : Y → J, ∀ p ∈ S, ∀ q ∈ S,
          SiteTensor.rawWireDistance φ 1 (f p) (f q) = c * dist p q) :
    HasFiniteSpectralRealizationsOn.{0} K U := by
  intro S hs hsub
  obtain ⟨J, _, _, φ, c, hc, f, hf⟩ := h S hs hsub
  obtain ⟨X, m, P, ι, _, hdist, _⟩ :=
    SiteTensor.exists_metric_price_realization φ 1 zero_le_one
  exact ⟨X, m, P, c, hc, ι ∘ f, fun p hp q hq ↦ (hdist _ _).trans (hf p hp q hq)⟩

/-- A finite metric model in a spectral space inherits global spectral prices over the
same field. The individual placements in the model may be unrelated. -/
theorem spectralPrices_of_finite_scaled_models {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : ScaledFiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  classical
  apply HasFiniteSpectralRealizationsOn.prices.{w}
  intro S hS _
  obtain ⟨o, ho⟩ := hS
  let e : (↑S : Set Y) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨c, hc, q, hq⟩ := h (fun i ↦ (e.symm i).val)
  let j (x : Y) : (↑S : Set Y) := if hx : x ∈ S then ⟨x, hx⟩ else ⟨o, ho⟩
  refine ⟨SeparationQuotient X, inferInstance, P.separationQuotient, c, hc,
    fun x ↦ SeparationQuotient.mk (q (e (j x))), ?_⟩
  intro x hx y hy
  simp [SeparationQuotient.dist_mk, hq, j, hx, hy]

/-- Isometric finite metric models give the scale-one case. -/
theorem FiniteMetricModel.spectralPrices {X : Type w} [PseudoMetricSpace X]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] (h : FiniteMetricModel X Y)
    (P : SpectralPlacementPrices K X) : Nonempty (SpectralPlacementPrices K Y) := by
  apply spectralPrices_of_finite_scaled_models _ P
  intro I _ p
  obtain ⟨q, hq⟩ := h p
  exact ⟨1, zero_lt_one, q, by simpa using hq⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorTriangleMetric
section
/-! # The metric of a bounded Euclidean sector, including degenerate sectors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

/-- All squared distances on the closed parameter triangle agree with the Euclidean
quadratic form determined by the two radial speeds and the equal-radius separation.
This includes the semidefinite case in which some parameter points coincide. -/
theorem sectorMap_triangle_dist_sq {X : Type*} [MetricSpace X]
    (g : IsGeodesic X) (hB : SectorBusemann X) (hX : ScaledSectorNormRigidity X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R)) (hq : q ∈ sectorDomain (Icc 0 R)) :
    dist (sectorMap g a b p) (sectorMap g a b q) ^ 2 =
      (p.1-q.1)^2*A^2 + (p.2-q.2)^2*B^2 + (p.1-q.1)*(p.2-q.2)*(A^2+B^2-c^2) := by
  classical
  let H := sectorMap g a b
  let C := sectorDomain (Icc 0 R)
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g hB hR ha hb hsep
  change ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) at hN
  have hfit {I : Type} [Fintype I] (u : I → ℝ × ℝ) :
      ∃ k : ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ ∀ i, k+s • u i ∈ C := by
    obtain ⟨k,s,hs,hk⟩ := exists_scaled_configuration_in_open
      (sectorDomain_Icc_interior_nonempty hR) isOpen_interior (Finset.univ.image u)
    exact ⟨k,s,hs,fun i ↦ interior_subset (hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  let e : ℝ × ℝ := (1,0)
  let f : ℝ × ℝ := (0,1)
  have he : R • e = (R,0) := by simp [e]
  have hf : R • f = (0,R) := by simp [f]
  have hRe : R • e ∈ C := by
    rw [he]
    exact ⟨hR.le, le_rfl, by simpa using hR.le, by simp⟩
  have hRf : R • f ∈ C := by
    rw [hf]
    exact ⟨le_rfl, hR.le, by simpa using hR.le, by simp⟩
  have h0 : (0 : ℝ × ℝ) ∈ C := ⟨le_rfl, le_rfl, by norm_num, by simpa using hR.le⟩
  have hR' : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  have haxes (r : ℝ) (hr : r ∈ Icc 0 R) : H (r,0) = a r ∧ H (0,r) = b r :=
    sectorMap_axes g hsep hr.1 hr
  have ha0 : H 0 = a 0 := (haxes 0 h0').1
  have hb0 : H 0 = b 0 := (haxes 0 h0').2
  have hA := hN _ hRe _ h0
  rw [sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hR.le, he, (haxes R hR').1,
    ha0, ha R hR' 0 h0', sub_zero, abs_of_pos hR] at hA
  have hB' := hN _ hRf _ h0
  rw [sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hR.le, hf, (haxes R hR').2,
    hb0, hb R hR' 0 h0', sub_zero, abs_of_pos hR] at hB'
  have hc := hN _ hRe _ hRf
  rw [←smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hR.le, he, hf, (haxes R hR').1,
    (haxes R hR').2, hsep R hR', mul_comm c R] at hc
  have heN := (mul_left_cancel₀ hR.ne' hA).symm
  have hfN := (mul_left_cancel₀ hR.ne' hB').symm
  have hdN := (mul_left_cancel₀ hR.ne' hc).symm
  have hid : (p.1-q.1) • e - (q.2-p.2) • f = p-q := by ext <;> simp [e, f]
  have hpoly := patch_seminorm_sq_of_rigidity hX hfit H N hN e f (p.1-q.1) (q.2-p.2)
  rw [hid, heN, hfN, hdN, ←hN _ hp _ hq] at hpoly
  change dist (H p) (H q) ^ 2 = _
  rw [hpoly]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end
