-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

-- SOURCE OAI.Computability.VPVNP.Barycenter
section
/-!
# Barycenters in the spectral wire geometry

Section 5.3 of *VP and VNP differ over every field* smooths a configuration by
taking barycenters along the rows of a stochastic matrix. In a complete space
satisfying the CAT(0) inequality (4.2), every finite probability distribution
admits a barycenter with the squared-distance variance bound used in that step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter Topology

/-- The squared-distance form (4.2) of the CAT(0) geodesic inequality. The
point at fraction `t` along `xy` satisfies the bound for every test point. -/
def HasCATZeroSegments (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w : X, ∀ z : X,
    dist z w ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- The mean squared distance to a finite distribution of points. -/
noncomputable def weightedSquaredDistance (mass : ι → ℝ) (points : ι → X) (z : X) : ℝ :=
  ∑ i, mass i * dist (points i) z ^ 2

private theorem energy_segment (h : HasCATZeroSegments X) (mass : ι → ℝ)
    (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1)
    (x y : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ w : X, weightedSquaredDistance mass points w ≤
      (1 - t) * weightedSquaredDistance mass points x +
        t * weightedSquaredDistance mass points y - t * (1 - t) * dist x y ^ 2 := by
  obtain ⟨w, hw⟩ := h x y t ht ht'
  refine ⟨w, ?_⟩
  calc
    _ ≤ ∑ i, ((1 - t) * (mass i * dist (points i) x ^ 2) +
        t * (mass i * dist (points i) y ^ 2) - mass i * (t * (1 - t) * dist x y ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      convert mul_le_mul_of_nonneg_left (hw (points i)) (hpos i) using 1
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
      rfl

/-- Existence and the variance inequality from Section 5.3. At every test
point the energy exceeds its minimum by at least the squared displacement. -/
theorem exists_barycenter_variance [CompleteSpace X] [Nonempty X] (h : HasCATZeroSegments X)
    (mass : ι → ℝ) (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1) :
    ∃ b : X, ∀ z : X, weightedSquaredDistance mass points b + dist b z ^ 2 ≤
      weightedSquaredDistance mass points z := by
  let E := weightedSquaredDistance mass points
  have hE : Continuous E := by unfold E weightedSquaredDistance; fun_prop
  let m := sInf (Set.range E)
  have hbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hpos i) (sq_nonneg _))
  have hlow (z : X) : m ≤ E z := csInf_le hbdd ⟨z, rfl⟩
  obtain ⟨a, _, ha, ha'⟩ := exists_seq_tendsto_sInf (Set.range_nonempty E) hbdd
  choose u hu using ha'
  have hcauchy : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hnear : ∀ᶠ n in atTop, a n < m + ε ^ 2 / 4 :=
      ha.eventually_lt_const (by change m < m + ε ^ 2 / 4; linarith [sq_pos_of_pos hε])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum (u i) (u j) (1 / 2)
      (by norm_num) (by norm_num)
    change E w ≤ _ * E (u i) + _ * E (u j) - _ at hw
    rw [hu i, hu j] at hw
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    linarith only [hw, hlow w, hN i hi, hN j hj]
  obtain ⟨b, hub⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huE : E ∘ u = a := funext hu
  have hb : E b = m := tendsto_nhds_unique (hE.continuousAt.tendsto.comp hub)
    (show Tendsto (E ∘ u) atTop (𝓝 m) by rw [huE]; exact ha)
  refine ⟨b, fun z => ?_⟩
  change E b + dist b z ^ 2 ≤ E z
  by_contra! hgap
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (sub_pos.mpr hgap) (dist b z ^ 2)
  let t := min δ 1
  have ht : 0 < t := lt_min hδ zero_lt_one
  have hsmall : dist b z ^ 2 * t < E b + dist b z ^ 2 - E z :=
    (mul_le_mul_of_nonneg_left (min_le_left δ 1) (sq_nonneg _)).trans_lt hδ'
  obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum b z t ht.le (min_le_right _ _)
  change E w ≤ _ * E b + _ * E z - _ at hw
  have hneg : E z - E b - (1 - t) * dist b z ^ 2 < 0 := by linarith only [hsmall]
  have hbw : E b ≤ E w := hb.trans_le (hlow w)
  nlinarith only [mul_neg_of_pos_of_neg ht hneg, hw, hbw]

/-- In a metric space the barycenter satisfying the variance bound is unique. -/
theorem existsUnique_barycenter_variance {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] (h : HasCATZeroSegments Y) (mass : ι → ℝ) (points : ι → Y)
    (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1) :
    ∃! b : Y, ∀ z : Y, weightedSquaredDistance mass points b + dist b z ^ 2 ≤
      weightedSquaredDistance mass points z := by
  obtain ⟨b, hb⟩ := exists_barycenter_variance h mass points hpos hsum
  refine ⟨b, hb, fun c hc => ?_⟩
  have hcb := hc b
  rw [dist_comm c b] at hcb
  apply dist_eq_zero.mp
  rw [dist_comm c b]
  nlinarith only [hcb, hb c, dist_nonneg (x := b) (y := c)]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralGeometry
section
/-!
# Spectral wire geometry and compression estimates

In Theorem 4.2 of *VP and VNP differ over every field*, the unit cube's basis
vertices have total distance `√(j * (j - 1))` to their centroid, for a group
of size `j`. Equation (4.5) uses two such groups and charges the wire between
their centroids in proportion to its length `√(1/s + 1/t)`. Lemma 6.2 uses
the squared-distance CAT(0) inequality to reduce the weighted energy of the
six-party wire motif. Appendix A.3 obtains its endpoint-coupling bound by
splitting a two-row cost table and shrinking the range of its column gaps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

/-- Total length of the star from the centroid to a group of basis vertices. -/
noncomputable def starLength (j : ℝ) : ℝ := Real.sqrt (j * (j - 1))

private theorem starLength_sq {j : ℝ} (hj : 1 ≤ j) :
    starLength j ^ 2 = j * (j - 1) :=
  Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))

private theorem starLength_lt {j : ℝ} (hj : 1 ≤ j) :
    starLength j < j - 1 / 2 := by
  by_contra! h
  have hs := starLength_sq hj
  have := mul_self_le_mul_self (by linarith : 0 ≤ j - 1 / 2) h
  nlinarith

/-- Splitting the star at two centroids saves strictly more than half a unit
on the terminal wires, before paying for the wire between the centroids. -/
theorem starLength_split {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    starLength s + starLength t + 1 / 2 < starLength (s + t) := by
  have h : starLength s + t < starLength (s + t) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith only [starLength_sq hs,
      mul_pos (by linarith : 0 < t) (sub_pos.mpr (starLength_lt hs))]
  linarith [starLength_lt ht]

/-- The strict gap between the star bound (4.4) and the leading term of (4.5).
The balance conditions say that each side contains at least one third of the
terminals. The inequality remains strict at the threshold `s + t = 18 * C²`. -/
theorem balancedCut_strictGap {s t C : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hbal₁ : s ≤ 2 * t) (hbal₂ : t ≤ 2 * s) (hdim : 18 * C ^ 2 ≤ s + t) :
    starLength s + starLength t + C * Real.sqrt (1 / s + 1 / t) < starLength (s + t) := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hbudget : 4 * (C ^ 2 * (s + t)) ≤ s * t := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbal₁) (sub_nonneg.mpr hbal₂),
      mul_nonneg (sub_nonneg.mpr hdim) (add_pos hs' ht').le]
  have hsqrt : (C * Real.sqrt (1 / s + 1 / t)) ^ 2 * (s * t) = C ^ 2 * (s + t) := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg (by positivity) (by positivity))]
    field_simp
    ring
  have hsq : (C * Real.sqrt (1 / s + 1 / t)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hs' ht')).mp
    rw [hsqrt]
    linarith
  have hlen : C * Real.sqrt (1 / s + 1 / t) ≤ 1 / 2 := by
    by_contra! h
    have := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h
    nlinarith
  linarith [starLength_split hs ht]

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centroid of the standard basis vertices indexed by a subset. -/
def subsetCentroid (S : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then (S.card : ℝ)⁻¹ else 0)

private lemma subsetCentroid_inner_self (S : Finset ι) :
    inner ℝ (subsetCentroid S) (subsetCentroid S) = (S.card : ℝ)⁻¹ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, subsetCentroid]
  change (∑ i, (if i ∈ S then (S.card : ℝ)⁻¹ else 0) *
    star (if i ∈ S then (S.card : ℝ)⁻¹ else 0)) = (S.card : ℝ)⁻¹
  simp only [star_trivial, apply_ite₂ (· * ·), zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  by_cases hs : S.card = 0
  · simp [hs]
  · have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs
    field_simp

/-- Distance from a standard basis vertex in a subset to that subset's centroid. -/
theorem basis_dist_subsetCentroid_sq {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S)) ^ 2 =
      1 - (S.card : ℝ)⁻¹ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, subsetCentroid_inner_self, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp [subsetCentroid, hi]

/-- Total terminal-to-centroid length of one side of the balanced layout. -/
theorem subsetCentroid_star_length (S : Finset ι) :
    ∑ i ∈ S, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S) =
      √((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨j, hj⟩ := hS
  let r := dist (EuclideanSpace.single j (1 : ℝ)) (subsetCentroid S)
  have hr : 0 ≤ r := dist_nonneg
  have hsq : r ^ 2 = 1 - (S.card : ℝ)⁻¹ := basis_dist_subsetCentroid_sq hj
  have heq (i) (hi : i ∈ S) :
      dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S) = r := by
    apply (sq_eq_sq₀ dist_nonneg hr).mp
    rw [basis_dist_subsetCentroid_sq hi, hsq]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast S.card_pos.mpr ⟨j, hj⟩
  have hc' : (S.card : ℝ) ≠ 0 := by linarith
  symm
  rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (by positivity) (sub_nonneg.mpr hc))
    (mul_nonneg (by positivity) hr), mul_pow, hsq]
  field_simp

/-- Disjoint sides of a cut have orthogonal centroids. -/
theorem disjoint_subsetCentroids_inner {S T : Finset ι} (h : Disjoint S T) :
    inner ℝ (subsetCentroid S) (subsetCentroid T) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  have disj : i ∈ S → i ∉ T := fun hS hT ↦ Finset.disjoint_left.mp h hS hT
  by_cases hs : i ∈ S <;> simp [subsetCentroid, hs, disj, RCLike.inner_apply]

/-- The length of the wire joining the two side centroids in the balanced layout of (4.5). -/
theorem disjoint_subsetCentroids_dist {S T : Finset ι} (h : Disjoint S T) :
    dist (subsetCentroid S) (subsetCentroid T) =
      √((S.card : ℝ)⁻¹ + (T.card : ℝ)⁻¹) := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg).mpr
  rw [ dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, subsetCentroid_inner_self, subsetCentroid_inner_self,
    disjoint_subsetCentroids_inner h, disjoint_subsetCentroids_inner h.symm]
  ring


/-- Centroid of the standard basis vertices of the full cube. -/
def basisCentroid (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  subsetCentroid (Finset.univ : Finset (Fin n))

theorem basisCentroid_dist_sq {n : ℕ} (i : Fin n) :
    (dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n)) ^ 2 = 1 - (n : ℝ)⁻¹ := by
  simpa [basisCentroid] using basis_dist_subsetCentroid_sq (Finset.mem_univ i)

theorem basisCentroid_star_length (n : ℕ) :
    ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n) =
      √((n : ℝ) * ((n : ℝ) - 1)) := by
  simpa [basisCentroid] using subsetCentroid_star_length (Finset.univ : Finset (Fin n))

private theorem equidistant_centroid_minimizes {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {c : E} {r : ℝ}
    (hr : 0 ≤ r) (hzero : ∑ i, (x i - c) = 0)
    (hrad : ∀ i, ‖x i - c‖ = r) (q : E) :
    ∑ i, dist (x i) c ≤ ∑ i, dist (x i) q := by
  simp only [dist_eq_norm, hrad]
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i - q)
  apply le_of_mul_le_mul_left _ hr
  simp only [Finset.mul_sum]
  calc
    ∑ _ : ι, r * r = ∑ i, inner ℝ (x i - c) (x i - c) := by
      simp only [real_inner_self_eq_norm_sq, hrad, sq]
    _ = ∑ i, inner ℝ (x i - c) (x i - q) := by
      have h : ∀ i, x i - q = (x i - c) + (c - q) := fun i ↦ by abel
      simp_rw [h, inner_add_right]
      rw [Finset.sum_add_distrib, ← sum_inner, hzero, inner_zero_left, add_zero]
    _ ≤ ∑ i, r * ‖x i - q‖ := Finset.sum_le_sum fun i _ ↦ by
      simpa only [hrad] using real_inner_le_norm (x i - c) (x i - q)

private theorem basisCentroid_sum_sub (n : ℕ) :
    ∑ i : Fin n, (EuclideanSpace.single i (1 : ℝ) - basisCentroid n) = 0 := by
  ext j
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt j.pos)
  change (WithLp.ofLp (∑ i : Fin n, (EuclideanSpace.single i (1 : ℝ) - basisCentroid n))) j = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
    basisCentroid, subsetCentroid, Finset.sum_sub_distrib]
  simp [hn]

/-- Among all centers, the centroid minimizes the total distance to the basis vertices. -/
theorem basisCentroid_minimizes {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n) ≤
      ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) q := by
  refine equidistant_centroid_minimizes (r := √(1 - (n : ℝ)⁻¹))
    (Real.sqrt_nonneg _) (basisCentroid_sum_sub n) ?_ q
  intro i
  rw [← basisCentroid_dist_sq i, Real.sqrt_sq (dist_nonneg), dist_eq_norm]


/-- A balanced two-centroid layout has strictly less total weighted wire length
than the single-center layout, for every choice of the single center. The
terminal wires have unit cost and the wire between centroids has weight `C`. -/
theorem balancedLayout_strict {n : ℕ} {C : ℝ} (hC : 1 ≤ C) (hdim : 18 * C ^ 2 ≤ n)
    (S : Finset (Fin n)) (hlo : n ≤ 3 * S.card) (hhi : 3 * S.card ≤ 2 * n)
    (q : EuclideanSpace ℝ (Fin n)) :
    (∑ i ∈ S, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S)) +
      (∑ i ∈ Sᶜ, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid Sᶜ)) +
      C * dist (subsetCentroid S) (subsetCentroid Sᶜ) <
      ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) q := by
  have hnR : (1 : ℝ) ≤ n := by nlinarith only [sq_nonneg (C - 1), hC, hdim]
  have hn : 1 ≤ n := by exact_mod_cast hnR
  have hsum : S.card + Sᶜ.card = n := by simp
  have hs : 1 ≤ S.card := by omega
  have ht : 1 ≤ Sᶜ.card := by omega
  have hbal₁ : S.card ≤ 2 * Sᶜ.card := by omega
  have hbal₂ : Sᶜ.card ≤ 2 * S.card := by omega
  have hsumR : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by exact_mod_cast hsum
  have hgap := balancedCut_strictGap (C := C) (s := (S.card : ℝ)) (t := (Sᶜ.card : ℝ))
    (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hbal₁)
    (by exact_mod_cast hbal₂) (hsumR ▸ hdim)
  apply lt_of_lt_of_le _ (basisCentroid_minimizes q)
  rw [subsetCentroid_star_length, subsetCentroid_star_length,
    disjoint_subsetCentroids_dist disjoint_compl_right, basisCentroid_star_length]
  simpa only [hsumR, starLength, one_div] using hgap

end

/-- Lemma 6.2. The two demand edges are `ab` and `cd`. Each group of four
supply edges receives masses `8/31, 4/31, 40/93, 16/31`, totaling `4/3`. -/
theorem sixParty_energy {X : Type*} [PseudoMetricSpace X] (h : HasCATZeroSegments X)
    (a b c d m n : X) :
    (1 / 3 : ℝ) * dist a b ^ 2 + dist c d ^ 2 ≤
      (31 / 16 : ℝ) * ((8 / 31 : ℝ) * (dist a c ^ 2 + dist b c ^ 2) +
        (4 / 31 : ℝ) * (dist a m ^ 2 + dist b n ^ 2) +
        (40 / 93 : ℝ) * (dist c m ^ 2 + dist c n ^ 2) +
        (16 / 31 : ℝ) * (dist d m ^ 2 + dist d n ^ 2)) := by
  obtain ⟨u, hu⟩ := h c m (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := h c n (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨o, ho⟩ := h m n (1 / 2) (by norm_num) (by norm_num)
  -- The two one-third points satisfy the common-origin convexity estimate.
  have hcu := hu c
  rw [dist_self] at hcu
  have hnu := hu n
  rw [dist_comm n c, dist_comm n m, dist_comm n u] at hnu
  have huv := hv u
  rw [dist_comm u c] at huv
  have huv_le : dist u v ≤ (1 / 3 : ℝ) * dist m n := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).1
    linarith only [hcu, hnu, huv]
  have hab : dist a b ≤ dist a u + dist b v + dist m n / 3 := by
    have hpath := dist_triangle4 a u v b
    rw [dist_comm v b] at hpath
    linarith
  have hab_sq := (sq_le_sq₀ dist_nonneg (by positivity)).2 hab
  have hab_energy : (1 / 3 : ℝ) * dist a b ^ 2 ≤
      (3 / 4 : ℝ) * (dist a u ^ 2 + dist b v ^ 2) + dist m n ^ 2 := by
    nlinarith only [hab_sq, sq_nonneg (dist a u - dist b v),
      sq_nonneg (dist a u - 4 * dist m n), sq_nonneg (dist b v - 4 * dist m n),
      sq_nonneg (dist a u), sq_nonneg (dist b v), sq_nonneg (dist m n)]
  have hcd_sq := (sq_le_sq₀ dist_nonneg (by positivity)).2 (dist_triangle_right c d o)
  have hcd_energy : dist c d ^ 2 ≤ 2 * (dist c o ^ 2 + dist d o ^ 2) := by
    nlinarith only [hcd_sq, sq_nonneg (dist c o - dist d o)]
  linarith only [hab_energy, hcd_energy, hu a, hv b, ho c, ho d]

/-- A table on the endpoint choices of two intervals. `false` denotes the first endpoint. -/
abbrev EndpointTable := Bool → Bool → ℝ

/-- The difference between the two rows in column `j`. -/
def columnGap (M : EndpointTable) (j : Bool) : ℝ := M false j - M true j

/-- With two columns the midpoint between the maximum and minimum gap is their average. -/
noncomputable def gapMidpoint (M : EndpointTable) : ℝ := (columnGap M false + columnGap M true) / 2

/-- The `true` branch is the positive split and lowers entries of row zero. The negative
split lowers entries of row one. -/
noncomputable def splitTable (M : EndpointTable) : Bool → EndpointTable
  | true, false, j => min (M false j) (M true j + gapMidpoint M)
  | true, true, j => M true j
  | false, false, j => M false j
  | false, true, j => min (M true j) (M false j - gapMidpoint M)

theorem splitTable_le (M : EndpointTable) (branch i j : Bool) :
    splitTable M branch i j ≤ M i j := by
  cases branch <;> cases i <;> simp [splitTable]

theorem columnGap_split (M : EndpointTable) (branch j : Bool) :
    columnGap (splitTable M branch) j = if branch then min (columnGap M j) (gapMidpoint M)
      else max (columnGap M j) (gapMidpoint M) := by
  cases branch
  · simp only [columnGap, splitTable, Bool.false_eq_true, ↓reduceIte, ← max_sub_sub_left,
      sub_sub_cancel]
  · simp only [columnGap, splitTable, ↓reduceIte, ← min_sub_sub_right, add_sub_cancel_left]

theorem splitTable_gapDifference (M : EndpointTable) (branch : Bool) :
    columnGap (splitTable M branch) false - columnGap (splitTable M branch) true =
      (columnGap M false - columnGap M true) / 2 := by
  have hmid : ∀ a b : ℝ, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
    intro a b hab
    constructor <;> linarith
  rcases le_total (columnGap M false) (columnGap M true) with hab | hba
  · obtain ⟨ha, hb⟩ := hmid _ _ hab
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring
  · have ha : (columnGap M false + columnGap M true) / 2 ≤ columnGap M false := by linarith
    have hb : columnGap M true ≤ (columnGap M false + columnGap M true) / 2 := by linarith
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring

/-- Follow the specified sequence of positive and negative splits from the root table. -/
noncomputable def leafTable (M : EndpointTable) : List Bool → EndpointTable
  | [] => M
  | branch :: rest => leafTable (splitTable M branch) rest

theorem leafTable_le (M : EndpointTable) (path : List Bool) (i j : Bool) :
    leafTable M path i j ≤ M i j := by
  induction path generalizing M with
  | nil => rfl
  | cons branch rest ih => exact (ih (splitTable M branch)).trans (splitTable_le M branch i j)

/-- At a leaf the difference of the two column gaps is exactly the initial difference
multiplied by one half per split. -/
theorem leafTable_gapDifference (M : EndpointTable) (path : List Bool) :
    columnGap (leafTable M path) false - columnGap (leafTable M path) true =
      (columnGap M false - columnGap M true) * (1 / 2) ^ path.length := by
  induction path generalizing M with
  | nil => simp [leafTable]
  | cons branch rest ih =>
    rw [leafTable, ih, splitTable_gapDifference, List.length_cons, pow_succ]
    ring

/-- The gap in each column stays in the initial interval at every stage. -/
theorem leafTable_columnGap_mem (M : EndpointTable) (path : List Bool) {t : ℝ}
    (h : ∀ j, |columnGap M j| ≤ t) (j : Bool) : |columnGap (leafTable M path) j| ≤ t := by
  induction path generalizing M with
  | nil => exact h j
  | cons branch rest ih =>
    apply ih
    intro k
    have h₀ := abs_le.mp (h false)
    have h₁ := abs_le.mp (h true)
    have hmid : -t ≤ gapMidpoint M ∧ gapMidpoint M ≤ t := by
      unfold gapMidpoint
      constructor <;> linarith
    have hk := abs_le.mp (h k)
    rw [columnGap_split, abs_le]
    cases branch <;> simp [hk.1, hk.2, hmid.1, hmid.2]

/-- A joint distribution with endpoint marginals `(1-u,u)` and `(1-v,v)`. -/
structure EndpointCoupling (u v : ℝ) where
  /-- Joint mass at each pair of endpoints, with row and column sums prescribed by the two
  interpolation parameters. -/
  mass : EndpointTable
  nonneg : ∀ i j, 0 ≤ mass i j
  row₀ : mass false false + mass false true = 1 - u
  row₁ : mass true false + mass true true = u
  col₀ : mass false false + mass true false = 1 - v
  col₁ : mass false true + mass true true = v

/-- Independent choices of the two endpoints. -/
noncomputable def independentCoupling {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    EndpointCoupling u v where
  mass i j := (if i then u else 1 - u) * (if j then v else 1 - v)
  nonneg i j := by
    cases i <;> cases j <;> simp <;> exact mul_nonneg (by linarith) (by linarith)
  row₀ := by simp; ring
  row₁ := by simp; ring
  col₀ := by simp; ring
  col₁ := by simp; ring

/-- Expected value of the four entries under the coupling. -/
noncomputable def EndpointCoupling.cost {u v : ℝ} (π : EndpointCoupling u v) (M : EndpointTable) : ℝ :=
  π.mass false false * M false false + π.mass false true * M false true +
  π.mass true false * M true false + π.mass true true * M true true

private theorem coupling_mass₀_le_one {u v : ℝ} (π : EndpointCoupling u v) :
    π.mass false false ≤ 1 := by
  linarith only [π.row₀, π.row₁, π.nonneg false true, π.nonneg true false, π.nonneg true true]

/-- Equal marginals force the signed difference of joint masses to be a multiple of the
alternating table. Only the difference of the two column gaps contributes to its cost. -/
theorem coupling_cost_sub {u v : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable) :
    ρ.cost M - π.cost M = (ρ.mass false false - π.mass false false) *
      (columnGap M false - columnGap M true) := by
  let e := ρ.mass false false - π.mass false false
  have h₀₁ : ρ.mass false true = π.mass false true - e := by dsimp [e]; linarith only [ρ.row₀, π.row₀]
  have h₁₀ : ρ.mass true false = π.mass true false - e := by dsimp [e]; linarith only [ρ.col₀, π.col₀]
  have h₁₁ : ρ.mass true true = π.mass true true + e := by linarith only [ρ.row₁, π.row₁, h₁₀]
  simp only [EndpointCoupling.cost, columnGap, h₀₁, h₁₀, h₁₁, e]
  ring

/-- The scalar coupling estimate at depth `path.length` in Appendix A.3. In particular
`ρ` can be the independent coupling, while `π` may be any coupling of the endpoints. -/
theorem coupling_leaf_bound {u v t : ℝ} (ρ π : EndpointCoupling u v)
    (M : EndpointTable) (h : ∀ j, |columnGap M j| ≤ t) (path : List Bool) :
    ρ.cost (leafTable M path) ≤ π.cost M + 2 * t * (1 / 2) ^ path.length := by
  have hmass : |ρ.mass false false - π.mass false false| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [coupling_mass₀_le_one π, coupling_mass₀_le_one ρ,
      π.nonneg false false, ρ.nonneg false false]
  have hgap : |columnGap M false - columnGap M true| ≤ 2 * t := by
    exact (abs_sub _ _).trans (by linarith only [h false, h true])
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ path.length := by positivity
  have hleaf : π.cost (leafTable M path) ≤ π.cost M := by
    have hw (i j : Bool) := mul_le_mul_of_nonneg_left (leafTable_le M path i j) (π.nonneg i j)
    unfold EndpointCoupling.cost
    linarith only [hw false false, hw false true, hw true false, hw true true]
  have habs : |ρ.cost (leafTable M path) - π.cost (leafTable M path)| ≤
      2 * t * (1 / 2) ^ path.length := by
    rw [coupling_cost_sub, leafTable_gapDifference, abs_mul, abs_mul, abs_of_nonneg hpow]
    calc _ ≤ 1 * (2 * t * (1 / 2) ^ path.length) :=
            mul_le_mul hmass (mul_le_mul_of_nonneg_right hgap hpow) (by positivity) (by norm_num)
         _ = _ := one_mul _
  linarith only [hleaf, (le_abs_self _).trans habs]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrassmannFourPoint
section
/-!
# Four-point inequalities for Grassmannian distance arrays

The proof of Lemma 5.3 uses the squared quadrilateral inequality and its
equality case even for limits of scaled configurations in different CAT(0)
spaces. The midpoint comparison yields a closed system of inequalities on
the array alone. A nonnegative square in the quadrilateral deficit gives the
equality case directly for every array in this closed set.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open VPVNP.SpectralGeometry

variable {V : Type*}

/-- The squared-distance upper bound from the midpoint of `ac` to `b`. -/
noncomputable def midpointUpper (D : V → V → ℝ) (a b c : V) : ℝ :=
  (D a b + D b c) / 2 - D a c / 4

/-- Closed four-point conditions inherited from CAT(0) squared distances. -/
def catZeroArrays (V : Type*) : Set (V → V → ℝ) :=
  {D | (∀ a b, 0 ≤ D a b) ∧ (∀ a b, D a b = D b a) ∧ (∀ a, D a a = 0) ∧
    (∀ a b c, 0 ≤ midpointUpper D a b c) ∧
    (∀ a b c d, √(D b d) ≤ √(midpointUpper D a b c) + √(midpointUpper D a d c))}

theorem isClosed_catZeroArrays (V : Type*) : IsClosed (catZeroArrays V) := by
  simp only [catZeroArrays, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const
      ((continuous_apply b).comp (continuous_apply a))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((continuous_apply b).comp (continuous_apply a))
        ((continuous_apply a).comp (continuous_apply b))
  · exact isClosed_iInter fun a =>
      isClosed_eq ((continuous_apply a).comp (continuous_apply a)) continuous_const
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_le continuous_const ?_
    unfold midpointUpper
    fun_prop
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_iInter fun d => isClosed_le ?_ ?_
    · fun_prop
    · unfold midpointUpper
      fun_prop

/-- Scaling squared distances by any nonnegative factor preserves the closed
four-point conditions. Only the midpoint case of the segment inequality is needed. -/
theorem scaledDistSq_mem_catZeroArrays {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (x : V → X) {s : ℝ} (hs : 0 ≤ s) :
    (fun i j => s * dist (x i) (x j) ^ 2) ∈ catZeroArrays V := by
  let D (i j : V) := s * dist (x i) (x j) ^ 2
  have hmid (a c : V) : ∃ w : X, ∀ b : V,
      (√s * dist (x b) w) ^ 2 ≤ midpointUpper D a b c := by
    obtain ⟨w, hw⟩ := h (x a) (x c) (1 / 2) (by norm_num) (by norm_num)
    refine ⟨w, fun b => ?_⟩
    have hb := hw (x b)
    rw [dist_comm (x b) (x a)] at hb
    rw [mul_pow, Real.sq_sqrt hs]
    unfold midpointUpper D
    linarith only [mul_le_mul_of_nonneg_left hb hs]
  refine ⟨fun i j => mul_nonneg hs (sq_nonneg _), fun i j => ?_, fun i => by simp, ?_, ?_⟩
  · dsimp
    rw [dist_comm]
  · intro a b c
    obtain ⟨w, hw⟩ := hmid a c
    exact (sq_nonneg _).trans (hw b)
  · intro a b c d
    obtain ⟨w, hw⟩ := hmid a c
    rw [Real.sqrt_mul hs, Real.sqrt_sq dist_nonneg]
    calc
      √s * dist (x b) (x d) ≤ √s * (dist (x b) w + dist (x d) w) := by
        rw [dist_comm (x d) w]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (Real.sqrt_nonneg _)
      _ = √s * dist (x b) w + √s * dist (x d) w := mul_add _ _ _
      _ ≤ _ := add_le_add (Real.le_sqrt_of_sq_le (hw b)) (Real.le_sqrt_of_sq_le (hw d))

/-- The four-point properties used by the averaging and rigidity arguments
on the binary Grassmannian. At equality both pairs of opposite sides agree. -/
structure QuadBounds (D : V → V → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ D a b
  symm : ∀ a b, D a b = D b a
  diag : ∀ a, D a a = 0
  quad : ∀ a b c d, D a c + D b d ≤ D a b + D b c + D c d + D d a
  opposite : ∀ a b c d, D a c + D b d = D a b + D b c + D c d + D d a →
    D a b = D c d ∧ D b c = D d a

theorem quadBounds_of_mem_catZeroArrays {D : V → V → ℝ} (h : D ∈ catZeroArrays V) :
    QuadBounds D := by
  obtain ⟨hn, hs, hd, hm, ht⟩ := h
  have hdefect (a b c d : V) :
      D a c + D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        D a b + D b c + D c d + D d a := by
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr (ht a b c d)
    rw [Real.sq_sqrt (hn b d)] at hsq
    have hbound : D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        2 * midpointUpper D a b c + 2 * midpointUpper D a d c := by
      nlinarith only [hsq, Real.sq_sqrt (hm a b c), Real.sq_sqrt (hm a d c)]
    unfold midpointUpper at *
    linarith only [hbound, hs d c, hs a d]
  have hsum (a b c d : V)
      (he : D a c + D b d = D a b + D b c + D c d + D d a) :
      D a b + D b c = D c d + D d a := by
    have hz : (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 = 0 :=
      le_antisymm (by linarith only [he, hdefect a b c d]) (sq_nonneg _)
    have heq : √(midpointUpper D a b c) = √(midpointUpper D a d c) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have heq' := (Real.sqrt_inj (hm a b c) (hm a d c)).mp heq
    unfold midpointUpper at heq'
    linarith only [heq', hs d c, hs a d]
  refine ⟨hn, hs, hd, fun a b c d => ?_, fun a b c d he => ?_⟩
  · linarith only [hdefect a b c d, sq_nonneg (√(midpointUpper D a b c) -
      √(midpointUpper D a d c))]
  · have h₁ := hsum a b c d he
    have h₂ := hsum b c d a (by linarith only [he, hs c a])
    constructor <;> linarith only [h₁, h₂]

end Grassmann

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrassmannGeometry
section
/-!
# CAT(0) quadrilaterals

The proof of Lemma 5.3 of *VP and VNP differ over every field* averages
the squared quadrilateral inequality over subspace rectangles. At equality
both pairs of opposite sides have equal lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [PseudoMetricSpace X]

private theorem distance_quadBounds (h : HasCATZeroSegments X) :
    Grassmann.QuadBounds (fun a b : X => dist a b ^ 2) := by
  have hbound := Grassmann.quadBounds_of_mem_catZeroArrays
    (Grassmann.scaledDistSq_mem_catZeroArrays h (id : X → X) zero_le_one)
  simpa only [id_eq, one_mul] using hbound

/-- The squared quadrilateral inequality (4.3), with cyclic vertices `a,b,c,d`. -/
theorem quadrilateral_sq (h : HasCATZeroSegments X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  (distance_quadBounds h).quad a b c d

/-- Equality of the squared diagonals and sides forces equality of opposite
side lengths, as used in the Grassmannian rigidity argument. -/
theorem quadrilateral_eq_opposite (h : HasCATZeroSegments X) (a b c d : X)
    (heq : dist a c ^ 2 + dist b d ^ 2 =
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2) :
    dist a b = dist c d ∧ dist b c = dist d a := by
  obtain ⟨hab, hbc⟩ := (distance_quadBounds h).opposite a b c d heq
  exact ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp hab, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hbc⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI
end
