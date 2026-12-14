-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0004
import OAI.LinearAlgebra.SpectralBooks.Spectrum
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace
import OAI.Fused.B0051
import OAI.Fused.B0052

-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentApproximation
section
/-!
# Simultaneous realization of tangent-cone distances by rescaled configurations

Each finite configuration in the completed tangent cone can be approximated
at every sufficiently small scale from the sequence `1 / (n + 1)`. Directing
these configurations by finite sets of marked points and increasing precision
gives a single pointed blowup which realizes all the tangent distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology UniformSpace HyperbolicObstruction

variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- Every sufficiently fine rescaling approximately realizes the distances of a
given finite family in the completed tangent cone, and preserves its basepoint. -/
theorem tangentCone_finite_approx (s : Finset (TangentCone h o)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ f : TangentCone h o → X, f (TangentCone.vertex h o) = o ∧
      ∀ p ∈ s, ∀ q ∈ s,
        dist (dist (f p) (f q) / TangentCone.shrink n) (dist p q) < ε := by
  classical
  let v := TangentCone.vertex h o
  choose a ha using fun p : TangentCone h o =>
    Completion.denseRange_coe.exists_dist_lt p (show 0 < ε / 4 by positivity)
  let r (p : TangentCone h o) : TangentRay h o := if p = v then TangentRay.vertex h o else a p
  have hclose (p : TangentCone h o) : dist p (r p : TangentCone h o) < ε / 4 := by
    by_cases hp : p = v
    · subst p
      simpa [r, v, TangentCone.vertex] using (show (0 : ℝ) < ε / 4 by positivity)
    · simpa [r, hp] using ha p
  have hev (p q : TangentCone h o) : ∀ᶠ n : ℕ in atTop,
      dist (TangentCone.approxDist h o (r p) (r q) n) (dist (r p) (r q)) < ε / 2 :=
    (Metric.tendsto_nhds.mp (TangentCone.approxDist_tendsto h o (r p) (r q)))
      (ε / 2) (by positivity)
  filter_upwards [(s.eventually_all).2 (fun p _ => (s.eventually_all).2 (fun q _ => hev p q))]
    with n hn
  refine ⟨fun p => TangentCone.atScale h o (TangentCone.shrink n) (r p), ?_, ?_⟩
  · dsimp only [TangentCone.atScale, r, v]
    simp [TangentRay.vertex, (CATZero.segment_spec h o o).1]
  · intro p hp q hq
    have hnear := dist_dist_dist_le p q (r p : TangentCone h o) (r q : TangentCone h o)
    rw [Completion.dist_eq, dist_comm (dist p q)] at hnear
    change dist (TangentCone.approxDist h o (r p) (r q) n) (dist p q) < ε
    exact (dist_triangle _ (dist (r p) (r q)) _).trans_lt
      (by linarith [hn p hp q hq, hclose p, hclose q])

/-- A single net of positive rescalings realizes every tangent distance. The
maps fix the vertex, so taking one point there gives the corresponding
convergence of the rescaled distances to the basepoint. -/
theorem tangentCone_pointed_approx :
    ∃ (scale : Finset (TangentCone h o) × ℕ → ℝ)
      (point : Finset (TangentCone h o) × ℕ → TangentCone h o → X),
      (∀ i, 0 < scale i) ∧ Tendsto scale atTop (𝓝[>] 0) ∧
      (∀ i, point i (TangentCone.vertex h o) = o) ∧
      ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i) atTop
        (𝓝 (dist p q)) := by
  classical
  let I := Finset (TangentCone h o) × ℕ
  have hx (i : I) : ∃ k : ℕ, i.2 ≤ k ∧ ∃ f : TangentCone h o → X,
      f (TangentCone.vertex h o) = o ∧ ∀ p ∈ i.1, ∀ q ∈ i.1,
        dist (dist (f p) (f q) / TangentCone.shrink k) (dist p q) < TangentCone.shrink i.2 :=
    ((eventually_ge_atTop i.2).and
      (tangentCone_finite_approx h o i.1 (TangentCone.shrink_pos i.2))).exists
  choose k hk f hf hdist using hx
  have hsnd : Tendsto (fun i : I => i.2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop ((∅, n) : I)).mono fun _ hi => hi.2
  refine ⟨fun i => TangentCone.shrink (k i), f, fun i => TangentCone.shrink_pos _,
    TangentCone.shrink_tendsto.comp (tendsto_atTop_mono hk hsnd), hf, ?_⟩
  intro p q
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall := ((tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).comp
    hsnd).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (({p, q}, 0) : I), hsmall] with i hi he
  exact (hdist i p (hi.1 (by simp)) q (hi.1 (by simp))).trans he

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceLimit
section
/-!
# Joint limits of placement prices in a pointed rescaling

The transport bound for the price of a placed tensor controls its rescaled
value by the sum of the rescaled distances of the indices to a single site.
Thus one ultrafilter can be used for every placement and every tensor. The
transport bound and the zero price of a collapsed placement pass to the limit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction

/-- The limit along a common ultrafilter of the price of a placed tensor. -/
noncomputable def blowupPrice {I X Y A : Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : I → Y → X) (price : (A → X) → ℝ) (x : A → Y) : ℝ :=
  limUnder (u : Filter I) (fun i => price (point i ∘ x) / scale i)

/-- The limit along a common ultrafilter of the price of a placed tensor. -/
noncomputable def blowupPriceFamily {I Y A : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (price : ∀ i, (A → X i) → ℝ) (x : A → Y) : ℝ :=
  limUnder (u : Filter I) (fun i => price i (point i ∘ x) / scale i)

/-- A price obeying the finite weighted transport bound has a limit at every
placement in a pointed blowup. In the spectral-space application the weight of
an index is the base-two logarithm of its local dimension. -/
theorem blowupPriceFamily_spec {I Y A : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    [Fintype A] (u : Ultrafilter I) (scale : I → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → X i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (w : A → ℝ) (price : ∀ i, (A → X i) → ℝ)
    (hzero : ∀ i (p : X i), price i (fun _ => p) = 0)
    (htransport : ∀ i x y, dist (price i x) (price i y) ≤ ∑ a, dist (x a) (y a) * w a) :
    (∀ x : A → Y, Tendsto (fun i => price i (point i ∘ x) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x))) ∧
    (∀ y : Y, blowupPriceFamily u scale point price (fun _ => y) = 0) ∧
    ∀ x y : A → Y, dist (blowupPriceFamily u scale point price x) (blowupPriceFamily u scale point price y)
      ≤ ∑ a, dist (x a) (y a) * w a := by
  let v (x : A → Y) (i : I) := price i (point i ∘ x) / scale i
  let cost (x y : A → Y) (i : I) := ∑ a, (dist (point i (x a)) (point i (y a)) / scale i) * w a
  have hcost (x y : A → Y) : Tendsto (cost x y) (u : Filter I) (𝓝 (∑ a, dist (x a) (y a) * w a)) :=
    tendsto_finsetSum _ (fun a _ => (hdist (x a) (y a)).mul_const (w a))
  have hle (x y : A → Y) (i : I) : dist (v x i) (v y i) ≤ cost x y i := by
    have hh := div_le_div_of_nonneg_right (htransport i (point i ∘ x) (point i ∘ y)) (hs i).le
    simp only [v, cost, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs i)]
    simpa only [Real.dist_eq, Finset.sum_div, div_mul_eq_mul_div, Function.comp_apply] using hh
  have hconstant (y : Y) (i : I) : v (fun _ => y) i = 0 := by
    change price i (fun _ => point i y) / scale i = 0
    rw [hzero, zero_div]
  have hlim (x : A → Y) : Tendsto (v x) (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x)) := by
    let c : A → Y := fun _ => y₀
    let B := (∑ a, dist (x a) (c a) * w a) + 1
    have hB : ∀ᶠ i in (u : Filter I), cost x c i < B :=
      (hcost x c).eventually (gt_mem_nhds (lt_add_one _))
    have hmem : Metric.closedBall (0 : ℝ) B ∈ u.map (v x) := by
      apply hB.mono
      intro i hi
      have h := hle x c i
      rw [show v c i = 0 from hconstant y₀ i] at h
      exact h.trans hi.le
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hmem
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  refine ⟨hlim, fun y => tendsto_nhds_unique (hlim _)
    (tendsto_const_nhds.congr fun i => (hconstant y i).symm), ?_⟩
  exact fun x y => le_of_tendsto_of_tendsto ((hlim x).dist (hlim y)) (hcost x y)
    (Eventually.of_forall (hle x y))

/-- A price obeying the finite weighted transport bound has a limit at every
placement in a pointed blowup. In the spectral-space application the weight of
an index is the base-two logarithm of its local dimension. -/
theorem blowupPrice_spec {I X Y A : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype A] (u : Ultrafilter I) (scale : I → ℝ) (hs : ∀ i, 0 < scale i)
    (point : I → Y → X) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (w : A → ℝ) (price : (A → X) → ℝ)
    (hzero : ∀ p : X, price (fun _ => p) = 0)
    (htransport : ∀ x y, dist (price x) (price y) ≤ ∑ a, dist (x a) (y a) * w a) :
    (∀ x : A → Y, Tendsto (fun i => price (point i ∘ x) / scale i)
      (u : Filter I) (𝓝 (blowupPrice u scale point price x))) ∧
    (∀ y : Y, blowupPrice u scale point price (fun _ => y) = 0) ∧
    ∀ x y : A → Y, dist (blowupPrice u scale point price x) (blowupPrice u scale point price y)
      ≤ ∑ a, dist (x a) (y a) * w a :=
  blowupPriceFamily_spec u scale hs point y₀ hdist w (fun _ => price)
    (fun _ => hzero) (fun _ => htransport)

/-- Compatibility of prices with grouping sites or inserting trivial slots
passes through a blowup along the same map of site labels. -/
theorem blowupPriceFamily_reindex {I Y A B : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (e : A → B) (P : ∀ i, (A → X i) → ℝ) (Q : ∀ i, (B → X i) → ℝ)
    (he : ∀ i (x : B → X i), P i (x ∘ e) = Q i x) (y : B → Y) :
    blowupPriceFamily u scale point P (y ∘ e) = blowupPriceFamily u scale point Q y := by
  unfold blowupPriceFamily
  congr 1
  funext i
  rw [← he i (point i ∘ y)]
  rfl

/-- A wire, whose price is the distance of its two endpoints, retains exactly
the distance of the limiting placement. -/
theorem blowupPriceFamily_wire {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q))) (x : Fin 2 → Y) :
    blowupPriceFamily u scale point (fun i (z : Fin 2 → X i) => dist (z 0) (z 1)) x = dist (x 0) (x 1) :=
  (hdist (x 0) (x 1)).limUnder_eq

/-- On a fixed set of sites, joint convergence of tensor prices and their
common normalization gives a single spectral point for all the limiting
prices. Only tensors admitting a restriction to the unit need a log-price.
The limiting normalization may vanish. -/
theorem normalizedSpectralPrice_limit {I S R : Type*} [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (φ : I → normalizedSpectrum restricts) {c : I → ℝ} {d : ℝ}
    (hc : Tendsto c (u : Filter I) (𝓝 d)) (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (price : R → ℝ)
    (hprice : ∀ x, Tendsto (fun i => c i * Real.logb 2 ((φ i).val (tensor x) : ℝ))
      (u : Filter I) (𝓝 (price x))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ x, price x = d * Real.logb 2 (ψ.val (tensor x) : ℝ) := by
  let : CompactSpace (normalizedSpectrum restricts) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum restricts hrank)
  obtain ⟨ψ, _, hψ⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map φ) (show Set.univ ∈ u.map φ from Filter.univ_mem)
  have hφ : Tendsto φ (u : Filter I) (𝓝 ψ) := hψ
  exact ⟨ψ, fun x => tendsto_nhds_unique (hprice x)
    (hc.mul (((continuous_log_price (hunit x)).tendsto ψ).comp hφ))⟩

/-- Finite sets of distinct limiting sites have distinct representatives
eventually, even when the maps approximating the entire cone are not injective. -/
theorem eventually_injOn_of_rescaled_dist {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y]
    (l : Filter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      l (𝓝 (dist p q))) (s : Finset Y) :
    ∀ᶠ i in l, Set.InjOn (point i) s := by
  have hev (p q : Y) : ∀ᶠ i in l, point i p = point i q → p = q := by
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ _ => hpq
    · filter_upwards [(hdist p q).eventually (lt_mem_nhds (dist_pos.mpr hpq))] with i hi he
      simp [he] at hi
  filter_upwards [(s.eventually_all).2 fun p _ => (s.eventually_all).2 fun q _ => hev p q]
    with i hi
  exact fun p hp q hq => hi p hp q hq

/-- If the original prices on each placement of distinct sites admit a common
spectral point normalized by the binary full diagonal, the same is true after
rescaling and passing to the tangent limit. All tensors on the finite set of
sites use the same limiting spectral point. -/
theorem blowupPriceFamily_spectral {I Y A S R : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y] [Fintype A] [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (δ : ∀ i, (A → X i) → ℝ) (price : R → ∀ i, (A → X i) → ℝ)
    (hnormal : ∀ i (x : A → X i), Function.Injective x → ∃ φ : normalizedSpectrum restricts,
      ∀ t, price t i x = δ i x * Real.logb 2 (φ.val (tensor t) : ℝ))
    (p : A → Y) (hp : Function.Injective p)
    (hδ : Tendsto (fun i => δ i (point i ∘ p) / scale i) (u : Filter I)
      (𝓝 (blowupPriceFamily u scale point δ p)))
    (hprice : ∀ t, Tendsto (fun i => price t i (point i ∘ p) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point (price t) p))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ t,
      blowupPriceFamily u scale point (price t) p = blowupPriceFamily u scale point δ p * Real.logb 2 (ψ.val (tensor t) : ℝ) := by
  classical
  let valid (i : I) (φ : normalizedSpectrum restricts) :=
    ∀ t, price t i (point i ∘ p) = δ i (point i ∘ p) * Real.logb 2 (φ.val (tensor t) : ℝ)
  have hvalid : ∀ᶠ i in (u : Filter I), ∃ φ, valid i φ := by
    filter_upwards [eventually_injOn_of_rescaled_dist (u : Filter I) scale point hdist
      (Finset.univ.image p)] with i hi
    apply hnormal
    intro a b he
    exact hp (hi (Finset.mem_image_of_mem p (Finset.mem_univ a))
      (Finset.mem_image_of_mem p (Finset.mem_univ b)) he)
  obtain ⟨_, φ₀, _⟩ := hvalid.exists
  let φ (i : I) := if h : ∃ φ, valid i φ then h.choose else φ₀
  have he : ∀ᶠ i in (u : Filter I), valid i (φ i) := hvalid.mono fun i hi => by
    simpa only [φ, dite_eq_left hi] using hi.choose_spec
  apply normalizedSpectralPrice_limit restricts hrank u φ hδ tensor hunit
  intro t
  apply (hprice t).congr'
  filter_upwards [he] with i hi
  rw [hi t]
  ring

/-- The scales and maps can be chosen once for all tensor prices on all finite
placements. The ultrafilter may be any refinement of the directed filter of
finite sets and precision indices. -/
theorem tangentCone_joint_price_limits {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)
    (u : Ultrafilter (Finset (TangentCone h o) × ℕ)) (hu : (u : Filter (Finset (TangentCone h o) × ℕ)) ≤ atTop) :
    ∃ (scale : Finset (TangentCone h o) × ℕ → ℝ)
      (point : Finset (TangentCone h o) × ℕ → TangentCone h o → X),
      (∀ i, 0 < scale i) ∧ Tendsto scale (u : Filter (Finset (TangentCone h o) × ℕ)) (𝓝[>] 0) ∧
      (∀ i, point i (TangentCone.vertex h o) = o) ∧
      (∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
        (u : Filter (Finset (TangentCone h o) × ℕ)) (𝓝 (dist p q))) ∧
      ∀ (n : ℕ) (w : Fin n → ℝ) (price : (Fin n → X) → ℝ),
        (∀ p : X, price (fun _ => p) = 0) →
        (∀ x y, dist (price x) (price y) ≤ ∑ a, dist (x a) (y a) * w a) →
        ∀ x : Fin n → TangentCone h o, Tendsto (fun i => price (point i ∘ x) / scale i)
          (u : Filter (Finset (TangentCone h o) × ℕ)) (𝓝 (blowupPrice u scale point price x)) := by
  obtain ⟨scale, point, hs, hshrink, hv, hd⟩ := tangentCone_pointed_approx h o
  have hdist (p q) := (hd p q).mono_left hu
  refine ⟨scale, point, hs, hshrink.mono_left hu, hv, hdist, ?_⟩
  intro n w price hz ht
  exact (blowupPrice_spec u scale hs point (TangentCone.vertex h o) hdist w price hz ht).1

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceBlowup
section
/-!
# Spectral prices on metric blowups

All placed tensors on all finite site sets use one ultrafilter. A finite
placement of distinct sites stays injective eventually, so compactness of the
normalized spectrum in its original tensor semiring supplies its limiting
spectral point. The completed CAT(0) tangent cone is such a blowup.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction SiteTensor

variable {K X Y L : Type*} [Field K] [PseudoMetricSpace X] [MetricSpace Y]

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a family of spectral spaces. -/
def blowupFamily {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i))
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y := by
  have spec {I : Type} [Fintype I] (T : Raw.{0} I K) :=
    blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
      (fun i => (H i).collapsed T) (fun i => (H i).transport T)
  refine {
    price := fun T => blowupPriceFamily u scale point (fun i => (H i).price T)
    zero_tensor := ?_
    collapsed := fun T => (spec T).2.1
    group := fun T σ => blowupPriceFamily_reindex u scale point σ _ _ (fun i => (H i).group T σ)
    wire := ?_
    transport := fun T => (spec T).2.2
    dist_le_diagonal := ?_
    normalized := ?_ }
  · intro I _ T h x
    apply tendsto_nhds_unique ((spec T).1 x)
    simpa only [fun i => (H i).zero_tensor T h, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto _ (u : Filter L) _)
  · intro x
    rw [show (fun i => (H i).price (Raw.diagonal (Fin 2) K (Fin 2))) =
        (fun i (y : Fin 2 → Z i) => dist (y 0) (y 1)) from
      funext fun i => funext (H i).wire]
    exact blowupPriceFamily_wire u scale point hdist x
  · intro I _ x a b
    apply le_of_tendsto_of_tendsto (hdist (x a) (x b)) ((spec _).1 x)
    exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
      ((H i).dist_le_diagonal (point i ∘ x) a b) (hs i).le
  · intro I _ _ x
    let R := {T : Raw.{0} I K // T.coeff ≠ 0}
    obtain ⟨ψ, hψ⟩ := blowupPriceFamily_spectral (fun a b : TensorClass.{0} I K => a ≤ b) exists_le_natCast
      u scale point hdist (fun T : R => ofRaw T.val)
      (fun T => ofRaw_one_le_of_nonzero T.val T.prop)
      (fun i => (H i).price (Raw.diagonal I K (Fin 2))) (fun (T : R) i => (H i).price T.val)
      (fun i x hx => by
        obtain ⟨φ, hφ⟩ := (H i).normalized ⟨x, hx⟩
        exact ⟨φ, fun T => hφ T.val T.prop⟩)
      x x.injective ((spec _).1 x) (fun T => (spec T.val).1 x)
    exact ⟨ψ, fun T hT => hψ ⟨T, hT⟩⟩

/-- Representatives of a placement compute the price of its tensor in the
resulting spectral space, jointly along the given ultrafilter. -/
theorem tendsto_blowupFamily_price {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i)) (u : Ultrafilter L)
    (scale : L → ℝ) (hs : ∀ i, 0 < scale i) (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q)))
    {A : Type} [Fintype A] (T : Raw.{0} A K) (p : A → Y) :
    Tendsto (fun i => (H i).price T (point i ∘ p) / scale i) (u : Filter L)
      (𝓝 ((blowupFamily H u scale hs point y₀ hdist).price T p)) :=
  (blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
    (fun i => (H i).collapsed T) (fun i => (H i).transport T)).1 p

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a spectral space. -/
def blowup (H : SpectralPlacementPrices K X)
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : L → Y → X) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y :=
  blowupFamily (fun _ => H) u scale hs point y₀ hdist

/-- The completed metric tangent cone carries spectral prices over the original
field. Representatives are chosen jointly for all its points and independently
of the local tensor formats. -/
def tangentCone {Z : Type*} [MetricSpace Z] (H : SpectralPlacementPrices K Z)
    (h : CATZero Z) (o : Z) : SpectralPlacementPrices K (TangentCone h o) := by
  classical
  apply Classical.choice
  obtain ⟨s, f, hs, _, _, hd⟩ := tangentCone_pointed_approx h o
  let u := Ultrafilter.of (atTop : Filter (Finset (TangentCone h o) × ℕ))
  exact ⟨H.blowup u s hs f (TangentCone.vertex h o)
    (fun p q => (hd p q).mono_left (Ultrafilter.of_le _))⟩

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralUltralimit.GeodesicExtensionFilter
section
/-! # Spectral ultralimits over an arbitrary index set

To extend an infinite spectral space we index all finite sets of old sites,
so the index set of the pointed ultralimit need not be countable. A bounded
section represents a point; all distances and prices have the corresponding
ultrafilter limits. Exact midpoints pass to the limit coordinatewise.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralUltralimit

open Filter Topology SiteTensor

variable {L : Type*} {K : Type*} [Field K]

/-- Uniformly bounded choices of a point in each pointed factor space. -/
structure Section (Z : L → Type*) [∀ i, MetricSpace (Z i)] (o : ∀ i, Z i) where
  val : ∀ i, Z i
  bound : ∃ R : ℝ, ∀ i, dist (o i) (val i) ≤ R

variable {Z : L → Type*} [∀ i, MetricSpace (Z i)] {o : ∀ i, Z i}

private theorem bound_dist (s t : Section Z o) :
    ∃ R : ℝ, ∀ i, dist (s.val i) (t.val i) ∈ Set.Icc 0 R := by
  obtain ⟨a, ha⟩ := s.bound
  obtain ⟨b, hb⟩ := t.bound
  exact ⟨a+b, fun i ↦ ⟨dist_nonneg, (dist_triangle _ (o i) _).trans
    (by rw [dist_comm (s.val i)]; exact add_le_add (ha i) (hb i))⟩⟩

private theorem dist_limit (U : Ultrafilter L) (s t : Section Z o) :
    Tendsto (fun i ↦ dist (s.val i) (t.val i)) (U : Filter L)
      (𝓝 (limUnder (U : Filter L) (fun i ↦ dist (s.val i) (t.val i)))) := by
  obtain ⟨R,hR⟩ := bound_dist s t
  obtain ⟨_, _, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i ↦ dist (s.val i) (t.val i)))
    (show Set.Icc (0 : ℝ) R ∈ U.map (fun i ↦ dist (s.val i) (t.val i)) from by
      change ∀ᶠ i in (U : Filter L), dist (s.val i) (t.val i) ∈ Set.Icc 0 R
      exact Eventually.of_forall hR)
  exact tendsto_nhds_limUnder ⟨_, h⟩

private structure Germ (U : Ultrafilter L) (Z : L → Type*) [∀ i, MetricSpace (Z i)]
    (o : ∀ i, Z i) extends Section Z o

private instance (U : Ultrafilter L) : PseudoMetricSpace (Germ U Z o) where
  dist s t := limUnder (U : Filter L) (fun i ↦ dist (s.val i) (t.val i))
  dist_self s := tendsto_nhds_unique (dist_limit U s.toSection s.toSection) (by simp)
  dist_comm s t := by simp only [dist_comm]
  dist_triangle s t z := le_of_tendsto_of_tendsto' (dist_limit U s.toSection z.toSection)
    ((dist_limit U s.toSection t.toSection).add (dist_limit U t.toSection z.toSection))
    (fun i ↦ dist_triangle _ _ _)

/-- The pointed metric ultralimit identifies bounded sections at zero
ultralimit distance. -/
def Space (U : Ultrafilter L) (Z : L → Type*) [∀ i, MetricSpace (Z i)] (o : ∀ i, Z i) : Type _ :=
  SeparationQuotient (Germ U Z o)

instance (U : Ultrafilter L) : MetricSpace (Space U Z o) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (Germ U Z o)))

/-- Canonical map from a bounded section to its metric ultralimit point. -/
def point (U : Ultrafilter L) (s : Section Z o) : Space U Z o :=
  SeparationQuotient.mk (⟨s⟩ : Germ U Z o)

private theorem surj_point (U : Ultrafilter L) : Function.Surjective (point U (Z := Z) (o := o)) := by
  intro x
  obtain ⟨s, hs⟩ := SeparationQuotient.surjective_mk (X := Germ U Z o) x
  exact ⟨s.toSection, hs⟩

/-- Distances converge for every pair of representatives. -/
theorem tendsto_dist (U : Ultrafilter L) (s t : Section Z o) :
    Tendsto (fun i ↦ dist (s.val i) (t.val i)) (U : Filter L)
      (𝓝 (dist (point U s) (point U t))) :=
  dist_limit U s t

private def rep (U : Ultrafilter L) (x : Space U Z o) : Section Z o := (surj_point U x).choose

private theorem point_rep (U : Ultrafilter L) (x : Space U Z o) : point U (rep U x) = x :=
  (surj_point U x).choose_spec

private theorem rep_dist (U : Ultrafilter L) (x y : Space U Z o) :
    Tendsto (fun i ↦ dist ((rep U x).val i) ((rep U y).val i) / 1) (U : Filter L)
      (𝓝 (dist x y)) := by
  simpa only [div_one, point_rep] using tendsto_dist U (rep U x) (rep U y)

/-- The limiting spectral placement prices, over the original field. -/
def prices (U : Ultrafilter L) (H : ∀ i, SpectralPlacementPrices K (Z i)) (o : ∀ i, Z i) :
    SpectralPlacementPrices K (Space U Z o) :=
  SpectralPlacementPrices.blowupFamily H U (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun i x ↦ (rep U x).val i) (point U ⟨o, 0, fun _ ↦ (dist_self _).le⟩) (rep_dist U)

/-- Every finite placed price converges, independently of the chosen representatives. -/
theorem tendsto_price (U : Ultrafilter L) (H : ∀ i, SpectralPlacementPrices K (Z i))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Section Z o) :
    Tendsto (fun i ↦ (H i).price T (fun j ↦ (p j).val i)) (U : Filter L)
      (𝓝 ((prices U H o).price T (point U ∘ p))) := by
  let v := point U ∘ p
  have hv := SpectralPlacementPrices.tendsto_blowupFamily_price H U (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun i x ↦ (rep U x).val i)
    (point U ⟨o, 0, fun _ ↦ (dist_self _).le⟩) (rep_dist U) T v
  simp only [div_one] at hv
  have d (j : I) : Tendsto (fun i ↦ dist ((p j).val i) ((rep U (v j)).val i)) (U : Filter L)
      (𝓝 0) := by
    simpa only [point_rep, v, Function.comp_apply, dist_self] using
      tendsto_dist U (p j) (rep U (v j))
  have hcost := tendsto_finsetSum Finset.univ (fun j _ ↦ (d j).mul_const
    (Real.logb 2 (Fintype.card (T.Leg j))))
  simp only [zero_mul, Finset.sum_const_zero] at hcost
  apply hv.congr_dist
  simp only [dist_comm ((H _).price T ((fun x ↦ (rep U x).val _) ∘ v))]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (Eventually.of_forall fun i ↦ (H i).transport T (fun j ↦ (p j).val i)
      (fun j ↦ (rep U (v j)).val i)) hcost

/-- A coordinatewise choice of exact midpoints gives an exact midpoint in the limit. -/
theorem exists_midpoints (U : Ultrafilter L) (o : ∀ i, Z i)
    (hm : ∀ i (a b : Z i), ∃ m, IsWireMidpoint a b m) :
    ∀ a b : Space U Z o, ∃ m, IsWireMidpoint a b m := by
  rintro a b
  obtain ⟨s, rfl⟩ := surj_point U a
  obtain ⟨t, rfl⟩ := surj_point U b
  choose mid hmid using fun i ↦ hm i (s.val i) (t.val i)
  obtain ⟨R,hR⟩ := s.bound
  obtain ⟨D,hD⟩ := bound_dist s t
  let m : Section Z o := ⟨mid, R + D / 2, fun i ↦ by
    have h := dist_triangle (o i) (s.val i) (mid i)
    rw [(hmid i).1] at h
    linarith [hR i, (hD i).2]⟩
  exact ⟨point U m, tendsto_nhds_unique (tendsto_dist U s m)
    (((tendsto_dist U s t).div_const 2).congr (fun i ↦ (hmid i).1.symm)),
    tendsto_nhds_unique (tendsto_dist U t m)
      (((tendsto_dist U s t).div_const 2).congr (fun i ↦ (hmid i).2.symm))⟩

end SpectralUltralimit

end

end SpectralBooks
end LinearAlgebra
end OAI
end
