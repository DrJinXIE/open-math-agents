-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0139
import OAI.Fused.B0078x0
import OAI.Fused.B0052
import OAI.Fused.B0079x0
import OAI.Fused.B0144x2
import OAI.Fused.B0114x5
import OAI.Fused.B0140
import Mathlib.Logic.Equiv.Fin.Rotate

-- SOURCE OAI.LinearAlgebra.SpectralBooks.MetricLimitPrice
section
/-!
# Placement prices on a pointed metric ultralimit

For a fixed tensor, the vanishing of its price at a collapsed placement and
the finite-index transport inequality both pass to the metric ultralimit.
Every choice of bounded representatives yields the same price. The proof
uses a single ultrafilter for all finite index types and all price functions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology HyperbolicObstruction MetricLimit

universe u v
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}
variable {A : Type v} [Fintype A]

private def sectionCost (w : A → ℝ) (p q : A → Bounded U X o) (n : ℕ) : ℝ :=
  ∑ a, dist ((p a).val n) ((q a).val n) * w a

private theorem tendsto_sectionCost (w : A → ℝ) (p q : A → Bounded U X o) :
    Tendsto (sectionCost w p q) (U : Filter ℕ)
      (𝓝 (∑ a, dist (point (p a)) (point (q a)) * w a)) :=
  tendsto_finsetSum _ (fun a _ ↦ (tendsto_point_dist (p a) (q a)).mul_const (w a))

private def sectionPrice (H : (n : ℕ) → (A → X n) → ℝ) (p : A → Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n ↦ H n (fun a ↦ (p a).val n))

private theorem tendsto_sectionPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ) (𝓝 (sectionPrice H p)) := by
  let base : Bounded U X o := ⟨o, 0, by simp⟩
  let B := (∑ a, dist (point (p a)) (point base) * w a) + 1
  have hb : ∀ᶠ n in (U : Filter ℕ), sectionCost w p (fun _ ↦ base) n < B :=
    (tendsto_sectionCost w p (fun _ ↦ base)).eventually_lt_const (lt_add_one _)
  let f (n : ℕ) := H n (fun a ↦ (p a).val n)
  have hm : Metric.closedBall (0 : ℝ) B ∈ U.map f := by
    apply hb.mono
    intro n hn
    have h := hmove n (fun a ↦ (p a).val n) (fun _ ↦ o n)
    rw [hzero] at h
    exact h.trans hn.le
  obtain ⟨_, _, ht⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨_, ht⟩

private theorem dist_sectionPrice_le (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p q : A → Bounded U X o) :
    dist (sectionPrice H p) (sectionPrice H q) ≤ ∑ a, dist (point (p a)) (point (q a)) * w a :=
  le_of_tendsto_of_tendsto' ((tendsto_sectionPrice w H hzero hmove p).dist
    (tendsto_sectionPrice w H hzero hmove q)) (tendsto_sectionCost w p q)
    (fun n ↦ hmove n _ _)

private def representative (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_representative (x : Space (U := U) (X := X) (o := o)) :
    point (representative x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- The ultralimit price at a placement of points of the separated metric ultralimit. -/
def metricLimitPrice (H : (n : ℕ) → (A → X n) → ℝ)
    (q : A → Space (U := U) (X := X) (o := o)) : ℝ :=
  sectionPrice H (representative ∘ q)

/-- For any bounded representatives of the placed indices, the prices
converge to their value on the separated metric ultralimit. -/
theorem tendsto_metricLimitPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitPrice H (point ∘ p))) := by
  have h := dist_sectionPrice_le w H hzero hmove p (representative ∘ point ∘ p)
  simp only [Function.comp_apply, point_representative, dist_self, zero_mul, Finset.sum_const_zero,
    dist_le_zero] at h
  rw [metricLimitPrice, ← h]
  exact tendsto_sectionPrice w H hzero hmove p

/-- The weighted transport inequality and the zero price for a collapsed
placement hold on all points of the metric ultralimit. -/
theorem metricLimitPrice_spec (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a) :
    (∀ x : Space (U := U) (X := X) (o := o), metricLimitPrice H (fun _ ↦ x) = 0) ∧
    ∀ p q : A → Space (U := U) (X := X) (o := o),
      dist (metricLimitPrice H p) (metricLimitPrice H q) ≤ ∑ a, dist (p a) (q a) * w a := by
  refine ⟨fun x ↦ ?_, fun p q ↦ ?_⟩
  · apply tendsto_nhds_unique (tendsto_sectionPrice w H hzero hmove (fun _ ↦ representative x))
    exact tendsto_const_nhds.congr (fun n ↦ (hzero n _).symm)
  · simpa only [metricLimitPrice, Function.comp_apply, point_representative] using
      dist_sectionPrice_le w H hzero hmove (representative ∘ p) (representative ∘ q)

/-- Convexity along synchronized geodesics passes to the quotient prices in a
CAT(0) ultralimit. -/
theorem metricLimitPrice_jointConvex (hX : ∀ n, CATZero (X n)) (w : A → ℝ)
    (H : (n : ℕ) → (A → X n) → ℝ) (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (hconv : ∀ n p q t, t ∈ Set.Icc (0 : ℝ) 1 →
      H n (fun a ↦ CATZero.segment (hX n) (p a) (q a) t) ≤ (1-t) * H n p + t * H n q)
    (p q : A → Space (U := U) (X := X) (o := o)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    metricLimitPrice H (fun a ↦ CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t) ≤
      (1-t) * metricLimitPrice H p + t * metricLimitPrice H q := by
  let m (a : A) := MetricLimit.segment hX (representative (p a)) (representative (q a)) t
  have hm := tendsto_metricLimitPrice w H hzero hmove m
  have he (a : A) : point (m a) = CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t := by
    simp only [m, point_segment hX _ _ ht, point_representative]
  rw [show point ∘ m = _ by exact funext he] at hm
  apply le_of_tendsto_of_tendsto' hm
    (((tendsto_sectionPrice w H hzero hmove (representative ∘ p)).const_mul (1-t)).add
      ((tendsto_sectionPrice w H hzero hmove (representative ∘ q)).const_mul t))
  intro n
  simpa only [Function.comp_apply, m, segment_val hX _ _ ht] using
    hconv n (fun a ↦ (representative (p a)).val n) (fun a ↦ (representative (q a)).val n) t ht

/-- A unit binary wire has price equal to the distance in the actual metric ultralimit. -/
theorem metricLimitPrice_wire (p : Fin 2 → Space (U := U) (X := X) (o := o)) :
    metricLimitPrice (fun _ q ↦ dist (q 0) (q 1)) p = dist (p 0) (p 1) := by
  have h := tendsto_point_dist (representative (p 0)) (representative (p 1))
  rw [point_representative, point_representative] at h
  exact h.limUnder_eq

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralMetricLimit
section
/-! # Spectral structure on the pointed ultralimit of varying spectral spaces

Using the coordinate representatives with unit scale in the spectral blowup
construction puts spectral prices on the separated metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

private def rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) :
    point (rep x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- All tensor prices on the actual separated ultralimit of the varying
pointed spaces `(X n, o n)`. -/
def metricLimit (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n)) :
    SpectralPlacementPrices K (Space (U := U) (X := X) (o := o)) :=
  blowupFamily P U (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun n x ↦ (rep x).val n)
    (point (⟨o, 0, by simp⟩ : Bounded U X o))
    (fun x y ↦ by simpa only [div_one, point_rep] using tendsto_point_dist (rep x) (rep y))

/-- The ultralimit prices simultaneously agree with the limits on every
bounded representative of every finite placed tensor. -/
theorem metricLimit_price_tendsto (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Bounded U X o) :
    Tendsto (fun n ↦ (P n).price T (fun i ↦ (p i).val n)) (U : Filter ℕ)
      (𝓝 ((metricLimit U P).price T (point ∘ p))) := by
  change Tendsto _ _ (𝓝 (limUnder (U : Filter ℕ)
    (fun n ↦ (P n).price T (fun i ↦ (rep (point (p i))).val n) / 1)))
  simp only [div_one]
  exact tendsto_metricLimitPrice _ _ (fun n ↦ (P n).collapsed T) (fun n ↦ (P n).transport T) p

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MidpointTower.GeodesicExtensionUnion
section
/-! # The increasing union of finite spectral extensions

Each stage embeds into a single pointed ultralimit by following the site
through all later stages. The union of these images is closed under taking
midpoints and inherits every tensor price from the ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace MidpointTower

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] (T : MidpointTower K)

private def push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) : (T.stage m).carrier :=
  Nat.leRecOn (C := fun i ↦ (T.stage i).carrier) h (fun {i} ↦ (T.step i).map) x

private theorem push_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (x : (T.stage n).carrier) :
    T.push (h.trans h') x = T.push h' (T.push h x) :=
  Nat.leRecOn_trans (C := fun i ↦ (T.stage i).carrier) h h' x

private def pushEmbedding {n m : ℕ} (h : n ≤ m) :
    PriceEmbedding (T.stage n).prices (T.stage m).prices where
  map := T.push h
  isometry := by
    induction m, h using Nat.le_induction with
    | base =>
      apply Isometry.of_dist_eq
      intro x y
      simp only [push, Nat.leRecOn_self]
    | succ m h ih =>
      apply Isometry.of_dist_eq
      intro x y
      simpa only [push, Nat.leRecOn_succ h, (T.step m).isometry.dist_eq] using ih.dist_eq x y
  price := by
    intro I _ R p
    induction m, h using Nat.le_induction with
    | base => simp [push, Function.comp_def, Nat.leRecOn_self]
    | succ m h ih =>
      rw [← ih, ← (T.step m).price R (T.push h ∘ p)]
      simp only [push, Function.comp_def, Nat.leRecOn_succ h]

variable (o : (T.stage 0).carrier)

private abbrev basepoint (n : ℕ) := T.push (Nat.zero_le n) o

private abbrev tailU := Ultrafilter.of (atTop : Filter ℕ)

private def sectionAt (n : ℕ) (x : (T.stage n).carrier) :
    Bounded tailU (fun i ↦ (T.stage i).carrier) (T.basepoint o) where
  val k := if h : n ≤ k then T.push h x else T.basepoint o k
  bound := by
    refine ⟨dist (T.basepoint o n) x, fun k ↦ ?_⟩
    split_ifs with h
    · change dist (T.push (Nat.zero_le k) o) _ ≤ _
      rw [T.push_trans (Nat.zero_le n) h]
      exact ((T.pushEmbedding h).isometry.dist_eq _ _).le
    · simp [dist_nonneg]

private abbrev ambient := Space (U := tailU) (X := fun i ↦ (T.stage i).carrier) (o := T.basepoint o)

private abbrev prices : SpectralPlacementPrices K (T.ambient o) :=
  SpectralPlacementPrices.metricLimit tailU (fun n ↦ (T.stage n).prices)

private def embed (n : ℕ) : PriceEmbedding (T.stage n).prices (T.prices o) where
  map x := point (T.sectionAt o n x)
  isometry := by
    apply Isometry.of_dist_eq
    intro x y
    apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o n x) (T.sectionAt o n y))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    simpa only [sectionAt, dite_eq_left hk, pushEmbedding] using ((T.pushEmbedding hk).isometry.dist_eq x y).symm
  price := by
    intro I _ R p
    apply tendsto_nhds_unique (SpectralPlacementPrices.metricLimit_price_tendsto tailU
      (fun k ↦ (T.stage k).prices) R (T.sectionAt o n ∘ p))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    exact (by simpa only [Function.comp_def, sectionAt, dite_eq_left hk, pushEmbedding] using
      ((T.pushEmbedding hk).price R p).symm)

private theorem embed_push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) :
    (T.embed o m).map (T.push h x) = (T.embed o n).map x := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o m (T.push h x)) (T.sectionAt o n x))
  apply tendsto_const_nhds.congr'
  filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop m)] with k hk
  simp only [sectionAt, dite_eq_left hk, dite_eq_left (h.trans hk), T.push_trans h hk, dist_self]

/-- The union of the finite stages is a metric spectral space with exact
midpoints, preserving the placement prices of the first stage. -/
theorem exists_midpoint_union (o : (T.stage 0).carrier) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X),
      Nonempty (PriceEmbedding (T.stage 0).prices P) ∧
      ∀ a b : X, ∃ m, IsWireMidpoint a b m := by
  classical
  let S : Set (T.ambient o) := ⋃ n, Set.range (T.embed o n).map
  let ι (n : ℕ) (x : (T.stage n).carrier) : S :=
    ⟨(T.embed o n).map x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩
  let P := (T.prices o).pullback (Subtype.val : S → _) isometry_subtype_coe
  let f : PriceEmbedding (T.stage 0).prices P := {
    map := ι 0
    isometry := (T.embed o 0).isometry
    price := (T.embed o 0).price }
  refine ⟨S, inferInstance, P, ⟨f⟩, ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp hb
  let k := max i j
  let u := T.push (le_max_left i j) x
  let v := T.push (le_max_right i j) y
  obtain ⟨m, hm⟩ := T.midpoint k u v
  refine ⟨ι (k+1) m, ?_⟩
  change IsWireMidpoint ((T.embed o i).map x) ((T.embed o j).map y) ((T.embed o (k+1)).map m)
  have eqstep (w : (T.stage k).carrier) :
      (T.embed o (k+1)).map ((T.step k).map w) = (T.embed o k).map w := by
    simpa only [push, Nat.leRecOn_succ'] using T.embed_push o (Nat.le_succ k) w
  have h := hm.map (T.embed o (k+1)).isometry
  rw [eqstep, eqstep] at h
  dsimp only [u, v, k] at h
  rwa [T.embed_push, T.embed_push] at h

end MidpointTower

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MetricLimitComplete
section
/-! # Completeness of the countable pointed ultralimit

A Cauchy sequence in a cofinal ultralimit converges by following increasingly
long finite lists of representatives on an ultrafilter-large set of indices.
The factor spaces need only be metric spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction MetricLimit

/-- The separated metric ultralimit along any ultrafilter on the naturals
finer than the tail filter is complete. -/
theorem completeSpace_metricLimit {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n} :
    CompleteSpace (Space (U := U) (X := X) (o := o)) := by
  classical
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  have hb (j : ℕ) : 0 < b j := by dsimp [b]; positivity
  apply Metric.complete_of_convergent_controlled_sequences b hb
  intro q hq
  choose r hr using fun j ↦ SeparationQuotient.surjective_mk (q j)
  have hd (i j : ℕ) (hij : i ≤ j) :
      ∀ᶠ n in (U : Filter ℕ), dist ((r i).val n) ((r j).val n) ≤ 2 * b i := by
    have h := tendsto_point_dist (r i) (r j)
    change Tendsto _ _ (𝓝 (dist (SeparationQuotient.mk (r i)) (SeparationQuotient.mk (r j)))) at h
    rw [hr, hr] at h
    exact (h.eventually_lt_const (by linarith [hq i i j le_rfl hij, hb i])).mono
      (fun _ ↦ le_of_lt)
  let Good (n k : ℕ) : Prop := ∀ i ∈ Finset.range (k+1), ∀ j ∈ Finset.range (k+1),
    i ≤ j → dist ((r i).val n) ((r j).val n) ≤ 2 * b i
  have hevent (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), Good n k := by
    apply (Finset.eventually_all _).2
    intro i _
    apply (Finset.eventually_all _).2
    intro j _
    by_cases hij : i ≤ j
    · exact (hd i j hij).mono (fun _ hn _ ↦ hn)
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  let diag (n : ℕ) := Nat.findGreatest (Good n) n
  have hg (n : ℕ) : Good n (diag n) := by
    apply Nat.findGreatest_spec (Nat.zero_le _)
    simp [Good, mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (hb 0).le]
  have hdiag (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), i ≤ diag n := by
    filter_upwards [hU (eventually_ge_atTop i), hevent i] with n hin hgood
    exact Nat.le_findGreatest hin hgood
  obtain ⟨R, hR⟩ := (r 0).bound
  let x : Bounded U X o := ⟨fun n ↦ (r (diag n)).val n, R + 2 * b 0, fun n ↦
    (dist_triangle _ ((r 0).val n) _).trans (add_le_add (hR n)
      (hg n 0 (by simp) (diag n) (by simp) (Nat.zero_le _)))⟩
  have hclose (i : ℕ) : dist (q i) (point x) ≤ 2 * b i := by
    rw [← hr i]
    apply le_of_tendsto (tendsto_point_dist (r i) x)
    filter_upwards [hdiag i] with n hn
    exact hg n i (Finset.mem_range.mpr (by omega)) (diag n) (by simp) hn
  refine ⟨point x, Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)⟩
  have hlim : Tendsto (fun n ↦ 2 * b n) atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact (hlim.eventually_lt_const hε).mono (fun i hi ↦ (hclose i).trans_lt hi)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionUltrapower
section
/-! # A complete geodesic extension of a spectral space with exact midpoints

Constant sequences preserve every finite placement price in the metric ultrapower.
Choosing midpoints coordinatewise gives exact midpoints in that complete space.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

open Filter Topology HyperbolicObstruction MetricLimit

universe u
variable {X : Type u} [MetricSpace X]

private theorem metricLimit_has_midpoints (U : Ultrafilter ℕ) (o : X)
    (hm : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∀ a b : Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o), ∃ m, IsWireMidpoint a b m := by
  intro a b
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  choose v hv using fun n ↦ hm (a.val n) (b.val n)
  obtain ⟨R, hR⟩ := a.bound
  obtain ⟨D, hD⟩ := bounded_dist a b
  let m : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨v, R + D / 2, fun n ↦ by
    have ht := dist_triangle o (a.val n) (v n)
    rw [(hv n).1] at ht
    linarith [hR n, (hD n).2]⟩
  refine ⟨point m, ?_, ?_⟩
  · apply tendsto_nhds_unique (tendsto_point_dist a m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).1.symm
  · apply tendsto_nhds_unique (tendsto_point_dist b m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).2.symm

/-- A complete geodesic spectral space containing a price-preserving isometric copy
of a pointed spectral space with exact midpoints. -/
theorem exists_complete_geodesic_price_extension {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) (o : X) (hmid : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let Y := Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o)
  let c (x : X) : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨fun _ ↦ x, dist o x, fun _ ↦ le_rfl⟩
  let Q : SpectralPlacementPrices K Y := SpectralPlacementPrices.metricLimit U (fun _ ↦ P)
  let f : PriceEmbedding P Q := {
    map := point ∘ c
    isometry := Isometry.of_dist_eq fun x y ↦ tendsto_nhds_unique
      (tendsto_point_dist (c x) (c y)) tendsto_const_nhds
    price := fun T p ↦ tendsto_nhds_unique
      (SpectralPlacementPrices.metricLimit_price_tendsto U (fun _ ↦ P) T (c ∘ p)) tendsto_const_nhds }
  let : CompleteSpace Y := completeSpace_metricLimit (Ultrafilter.of_le atTop)
  choose mid h using metricLimit_has_midpoints U o hmid
  refine ⟨Y, inferInstance, Q, ⟨f⟩, inferInstance, isGeodesic_of_exactMidpoints mid ?_⟩
  exact fun a b ↦ ⟨(h a b).1, (dist_comm _ _).trans (h a b).2⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeodesicExtension
section
/-! # Complete geodesic extensions of finite spectral configurations

Finite one-party interpolation suffices to realize every finite spectral price
in a complete geodesic space over the same ground field. The embedding
preserves the prices of all tensors, including placements with repeated sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open HyperbolicObstruction SiteTensor

variable {K : Type*} [Field K]

/-- Pass from finite one-point interpolation to a complete geodesic spectral
space preserving every old placement price. -/
theorem HasFiniteMidpointExtensions.complete_geodesic_extension
    (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K) (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  obtain ⟨T, ⟨f⟩⟩ := h.tower A
  obtain ⟨X, _, P, ⟨g⟩, hm⟩ := T.exists_midpoint_union (f.map o)
  obtain ⟨Y, met, Q, ⟨j⟩, complete, geodesic⟩ :=
    exists_complete_geodesic_price_extension P (g.map (f.map o)) hm
  exact ⟨Y, met, Q, ⟨(f.trans g).trans j⟩, complete, geodesic⟩

/-- A single complete geodesic space realizes all the finite placed values
at the prescribed scaled normalized spectral point. -/
theorem HasFiniteMidpointExtensions.realize_point (h : HasFiniteMidpointExtensions K)
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) := by
  obtain ⟨X, met, P, q, hq, hd, hp⟩ := exists_metric_price_realization φ c hc
  let A : FinitePriceSpace K := ⟨X, met, Finite.of_surjective q hq, P⟩
  obtain ⟨Y, metY, Q, ⟨f⟩, hy, hgeo⟩ := h.complete_geodesic_extension A (q (Classical.arbitrary J))
  exact ⟨Y, metY, Q, f.map ∘ q, hy, hgeo, fun a b ↦ (f.isometry.dist_eq _ _).trans (hd a b),
    fun T v ↦ (f.price T (q ∘ v)).trans (hp T v)⟩

/-- Every nonempty finite spectral space over any field embeds in a complete
geodesic spectral space over that field, with all original prices preserved. -/
theorem FinitePriceSpace.exists_complete_geodesic_extension (A : FinitePriceSpace K)
    (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y :=
  SpectralPlacementPrices.exists_finite_midpoint_extension.complete_geodesic_extension A o

/-- Every finite normalized point, at any nonnegative scale, has a complete
geodesic metric realization. The same placement computes all raw tensor
prices and all wire distances. -/
theorem SpectralPlacementPrices.realize_finite_point_geodesic
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) :=
  exists_finite_midpoint_extension.realize_point φ c hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ArbitrarySpectralExtension
section
/-!
# Complete geodesic extension of an arbitrary pointed spectral space

Realize every finite subset together with the base point in a geodesic
spectral space. The ultrafilter on finite subsets contains every inclusion
tail. Consequently each fixed finite list of sites retains all distances
and tensor prices in the metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Filter Topology HyperbolicObstruction SiteTensor

universe u
variable {X : Type u} [MetricSpace X] {K : Type*} [Field K]

/-- Outside the finite set, assign the base point. This gives a uniformly
bounded section for each old point in the eventual ultralimit. -/
private theorem finite_midpoint_model (P : SpectralPlacementPrices K X) (o : X) (S : Finset X) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (g : X → Y),
      (∀ a b : Y, ∃ m, IsWireMidpoint a b m) ∧
      (∀ x, dist (g o) (g x) ≤ dist o x) ∧
      (∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) = dist x y) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X), (∀ i, p i ∈ S) →
        Q.price T (g ∘ p) = P.price T p := by
  classical
  let F := insert o S
  let e := Fintype.equivFin (↥F)
  let E : Fin (Fintype.card (↥F)) ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let := MetricSpace.induced E E.injective inferInstance
  have hE : Isometry E := Isometry.of_dist_eq fun _ _ ↦ rfl
  let r (x : X) : Fin (Fintype.card (↥F)) :=
    e (if hx : x ∈ F then ⟨x, hx⟩ else ⟨o, Finset.mem_insert_self ..⟩)
  have hre (x : X) (hx : x ∈ F) : E (r x) = x := by simp [E, e, r, hx]
  have ho : o ∈ F := Finset.mem_insert_self ..
  let A : FinitePriceSpace K := ⟨_, inferInstance, inferInstance, P.pullback E hE⟩
  obtain ⟨T, ⟨f⟩⟩ := SpectralPlacementPrices.exists_finite_midpoint_extension.tower A
  obtain ⟨Y, met, Q, ⟨j⟩, hmid⟩ := T.exists_midpoint_union (f.map (r o))
  let g := f.trans j
  have hd (x y : X) (hx : x ∈ F) (hy : y ∈ F) :
      dist (g.map (r x)) (g.map (r y)) = dist x y := by
    rw [g.isometry.dist_eq]
    change dist (E (r x)) (E (r y)) = _
    rw [hre x hx, hre y hy]
  refine ⟨Y, met, Q, g.map ∘ r, hmid, fun x ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
  · by_cases hx : x ∈ F
    · exact (hd o x ho hx).le
    · have hrx : r x = r o := by simp [r, hx, ho]
      simpa only [Function.comp_apply, hrx, dist_self] using (dist_nonneg : 0 ≤ dist o x)
  · exact hd x y (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
  · intro I _ T p hp
    have h := g.price T (r ∘ p)
    change Q.price T (g.map ∘ (r ∘ p)) = P.price T (E ∘ (r ∘ p)) at h
    have heq : E ∘ (r ∘ p) = p := funext fun i ↦ hre (p i) (Finset.mem_insert_of_mem (hp i))
    exact h.trans (congrArg (P.price T) heq)

/-- Every pointed spectral space admits a price-preserving isometric embedding
in a complete geodesic spectral space over the same field. -/
theorem SpectralPlacementPrices.exists_complete_geodesic_extension
    (P : SpectralPlacementPrices K X) (o : X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  classical
  choose Z met H g hmid hb hd hp using finite_midpoint_model P o
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let base (S : Finset X) := g S o
  let sec (x : X) : SpectralUltralimit.Section Z base :=
    ⟨fun S ↦ g S x, dist o x, fun S ↦ hb S x⟩
  let Q := SpectralUltralimit.prices U H base
  let f : PriceEmbedding P Q := {
    map := SpectralUltralimit.point U ∘ sec
    isometry := by
      apply Isometry.of_dist_eq
      intro x y
      apply tendsto_nhds_unique (SpectralUltralimit.tendsto_dist U (sec x) (sec y))
      apply tendsto_const_nhds.congr'
      filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop ({x, y} : Finset X))] with S hS
      exact (hd S x (hS (by simp)) y (hS (by simp))).symm
    price := by
      intro I _ T p
      apply tendsto_nhds_unique (SpectralUltralimit.tendsto_price U H T (sec ∘ p))
      apply tendsto_const_nhds.congr'
      filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop (Finset.univ.image p))] with S hS
      exact (hp S T p (fun i ↦ hS (Finset.mem_image_of_mem p (Finset.mem_univ i)))).symm }
  obtain ⟨Y, metY, QY, ⟨j⟩, hY, hg⟩ := exists_complete_geodesic_price_extension Q (f.map o)
    (SpectralUltralimit.exists_midpoints U base hmid)
  exact ⟨Y, metY, QY, ⟨f.trans j⟩, hY, hg⟩

/-- Every spectral space embeds in a complete geodesic spectral space. The
empty space already has both properties. -/
theorem SpectralPlacementPrices.exists_complete_geodesic_extension_unpointed
    (P : SpectralPlacementPrices K X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨X, inferInstance, P, ⟨PriceEmbedding.refl P⟩, inferInstance, fun a ↦ isEmptyElim a⟩
  | inr h => exact P.exists_complete_geodesic_extension h.some

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentContour
section
/-! # The oriented disk boundary of a trivalent tensor tree

A turn visits output, left input, and right input in that order. Crossing an
internal edge before turning visits the left subtree before the right one.
The root output and the leaf inputs are the unpaired darts of this walk.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch.TrivalentTree

open Equiv HyperbolicObstruction.PictureSwitch
open scoped Classical

variable {F V D : Type*} {d : V → ℕ} {q : ℕ}

/-- Progress to the next slot in the positive rotation. -/
def positivePosition : Perm (Option Bool) where
  toFun | none => some false | some false => some true | some true => none
  invFun | none => some true | some false => none | some true => some false
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- Vertex rotation on the actual internal ports and stubs. -/
def positiveTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  (t.treeEndEquiv h).trans (((Equiv.refl t.Role).prodCongr positivePosition).trans (t.treeEndEquiv h).symm)

/-- Crossing a retained wire interchanges its two darts and fixes the stubs. -/
def internalPairing (t : TrivalentTree F d q) : Perm t.TreeEnd where
  toFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  invFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  left_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl
  right_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl

/-- At a stub the walk turns, while at an internal port it first crosses the wire. -/
def diskTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  t.positiveTurn h * t.internalPairing

private abbrev Slots (D : Type*) := List Bool → Option Bool → D

private def descend (f : Slots D) (b : Bool) : Slots D := fun p => f (b :: p)

/-- Visit both input slots, traversing each child before returning through the output. -/
private def body : {q : ℕ} → TrivalentTree F d q → Slots D → List D
  | _, .port _, _ => []
  | _, .branch _ l r, f =>
    f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: (body r (descend f true) ++ [f [] none]))

private def atEnd (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Slots t.TreeEnd :=
  fun p pos => if hp : p ∈ t.branchAddresses then (t.treeEndEquiv h).symm (⟨p,hp⟩,pos) else .inr none

private theorem atEnd_valid (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (a : Option Bool) :
    t.atEnd h p.val a = (t.treeEndEquiv h).symm (p,a) := by simp [atEnd,p.property]

private theorem pair_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h (p.val ++ [b]) none := by
  simp only [atEnd, p.property, hc, ↓reduceDIte, treeEndEquiv]
  simp [openOutputEnd,openChildEnd,hc,internalPairing]

private theorem pair_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h p.val (some b) := by
  simp only [atEnd, p.property, ↓reduceDIte, treeEndEquiv]
  simp [openChildEnd,hc,internalPairing]

private theorem turn_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) :
    t.positiveTurn h (t.atEnd h p a) = t.atEnd h p (positivePosition a) := by
  simp [atEnd,hp,positiveTurn]

private theorem pair_root (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h [] none) = t.atEnd h [] none := by
  simp [atEnd,h,treeEndEquiv,openOutputEnd,internalPairing]

private theorem body_length (t : TrivalentTree F d q) (f : Slots D) :
    (body t f).length = 3*t.vertices := by
  induction t generalizing f with
  | port => rfl
  | branch B l r il ir =>
    simp only [body, List.length_cons, List.length_append,List.length_nil,il,ir,vertices]
    omega

private theorem mem_body (t : TrivalentTree F d q) (f : Slots D)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) : f p a ∈ body t f := by
  induction t generalizing f p with
  | port => simp [branchAddresses] at hp
  | branch B l r il ir =>
    cases p with
    | nil => rcases a with _ | (_ | _) <;> simp [body]
    | cons b p =>
      cases b
      · have h := il (descend f false) p ((left_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]
      · have h := ir (descend f true) p ((right_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]

/-- The port list begins at the distinguished output. -/
def diskWalk : {q : ℕ} → (t : TrivalentTree F d q) → [] ∈ t.branchAddresses → List t.TreeEnd
  | _, .port _, h => False.elim (by simp [branchAddresses] at h)
  | _, .branch B l r, h =>
    let f := (branch B l r).atEnd h
    f [] none :: f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: body r (descend f true))

private theorem body_perm_walk (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (body t (t.atEnd h)).Perm (diskWalk t h) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    unfold body diskWalk
    simp only [← List.cons_append,← List.append_assoc]
    exact List.perm_append_singleton ..

theorem diskWalk_all (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (e : t.TreeEnd) :
    e ∈ diskWalk t h := by
  let p := t.treeEndEquiv h e
  have he := mem_body t (t.atEnd h) p.1.val p.1.property p.2
  rw [atEnd_valid] at he
  exact (body_perm_walk t h).mem_iff.mp (by simpa [p] using he)

theorem diskWalk_nodup (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (diskWalk t h).Nodup := by
  have hl := (body_perm_walk t h).length_eq
  rw [body_length] at hl
  have hc := Fintype.card_congr (t.treeEndEquiv h)
  rw [Fintype.card_prod,card_role,Fintype.card_option,Fintype.card_bool] at hc
  classical
  refine Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup
    (m := ((diskWalk t h : List t.TreeEnd) : Multiset t.TreeEnd))).mp ?_)
  change (diskWalk t h).toFinset.card = (diskWalk t h).length
  have he : (diskWalk t h).toFinset = Finset.univ := by ext; simp [diskWalk_all]
  rw [he,Finset.card_univ,hc,← hl]; omega

/-- `Run f a xs b` visits the entries of `xs` in order, starting at `a`, and ends
one step beyond the final entry at `b`. -/
private inductive Run (f : D → D) : D → List D → D → Prop
  | nil (a : D) : Run f a [] a
  | cons {a b : D} {xs : List D} : Run f (f a) xs b → Run f a (a :: xs) b

private theorem Run.append {f : D → D} {a b c : D} {xs ys : List D}
    (hx : Run f a xs b) (hy : Run f b ys c) : Run f a (xs ++ ys) c := by
  induction hx with
  | nil => exact hy
  | cons _ ih => exact .cons (ih hy)

private theorem Run.one {f : D → D} {a b : D} (h : f a = b) : Run f a [a] b :=
  h ▸ Run.cons (Run.nil _)

private theorem Run.get_next {f : D → D} {a b : D} {xs : List D} (r : Run f a xs b) :
    ∀ i (hi : i < xs.length), f xs[i] = (xs ++ [b])[i+1]'(by simp; omega) := by
  induction r with
  | nil => simp
  | @cons a b xs h ih =>
    intro i hi
    cases i with
    | zero =>
      cases h <;> rfl
    | succ i =>
      exact ih i (by simpa using hi)

private theorem Run.boundary [DecidableEq D] {f : Perm D} {a : D} {xs : List D}
    (r : Run f a xs a) (hn : xs.Nodup) : IsBoundary f xs := by
  refine ⟨hn, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.formPerm_apply_getElem xs hn i hi]
  have h := r.get_next i hi
  by_cases hlt : i+1 < xs.length
  · simpa only [Nat.mod_eq_of_lt hlt,List.getElem_append_left hlt] using h
  · have he : i+1 = xs.length := by omega
    rw [List.getElem_concat_length he] at h
    have hhead : xs[0]'(by omega) = a := by
      cases r with
      | nil => simp at hi
      | cons => rfl
    simpa only [he,Nat.mod_self,hhead] using h

private theorem pair_return (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h (p.val ++ [b]) none) = t.atEnd h p.val (some b) := by
  rw [← t.pair_pos h p b hc]
  generalize t.atEnd h p.val (some b) = e
  rcases e with ⟨w, _ | _⟩ | s <;> rfl

private def subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p : List Bool) :
    Slots t.TreeEnd := fun a => t.atEnd h (p ++ a)

private theorem descend_subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p) (b) :
    descend (t.subslots h p) b = t.subslots h (p ++ [b]) := by
  funext a
  simp [descend,subslots]

private theorem child_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h p.val (some b))
      (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b])))
      (t.atEnd h p.val (positivePosition (some b))) := by
  induction u generalizing p b with
  | port v =>
    apply Run.one
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    exact (congrArg (t.positiveTurn h) (t.pair_leaf h p b hn)).trans
      (t.turn_pos h p.val p.property (some b))
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have descend_left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have descend_right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have enter : t.diskTurn h (t.atEnd h p.val (some b)) = t.atEnd h child.val (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_pos h p b hn)).trans (t.turn_pos h _ hn none)
    have leave : t.diskTurn h (t.atEnd h child.val none) =
        t.atEnd h p.val (positivePosition (some b)) :=
      (congrArg (t.positiveTurn h) (t.pair_return h p b hn)).trans (t.turn_pos h _ p.property _)
    apply Run.cons
    rw [enter]
    simp only [body, descend_subslots]
    simpa [positivePosition,subslots, child, List.append_assoc] using
      (descend_left.append (descend_right.append (Run.one leave)))

private theorem diskWalk_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h [] none) (diskWalk t h) (t.atEnd h [] none) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_run h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_run h r root true (fun a => right_mem_branchAddresses ..)
    apply Run.cons
    have he : t.diskTurn h (t.atEnd h [] none) = t.atEnd h [] (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_root h)).trans (t.turn_pos h [] h none)
    rw [he]
    change Run (t.diskTurn h) (t.atEnd h [] (some false))
      (t.atEnd h [] (some false) :: (body l (t.subslots h [false]) ++
        t.atEnd h [] (some true) :: body r (t.subslots h [true]))) (t.atEnd h [] none)
    simpa [positivePosition,root] using left.append right

/-- The literal port walk is the positive boundary of the vertex disks and all
internal tree bands. Every port occurs exactly once, including external stubs. -/
theorem diskWalk_isBoundary (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    IsBoundary (t.diskTurn h) (diskWalk t h) :=
  (t.diskWalk_run h).boundary (t.diskWalk_nodup h)

/-- Read only the unpaired darts of the disk, retaining each named stub. -/
def readStub (t : TrivalentTree F d q) : t.TreeEnd → Option t.Stub
  | .inl _ => none
  | .inr s => some s

private def stubPath (t : TrivalentTree F d q) (e : t.TreeEnd) : Option (Option (List Bool)) :=
  (t.readStub e).map (Option.map Subtype.val)

private theorem read_child_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = some (some (p.val ++ [b])) := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,hc,readStub]

private theorem skip_child (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = none ∧
    t.stubPath (t.atEnd h (p.val ++ [b]) none) = none := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,openOutputEnd,hc,readStub]

private theorem child_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b]))).filterMap t.stubPath =
      u.leafPaths.map (fun a => some ((p.val ++ [b]) ++ a)) := by
  induction u generalizing p b with
  | port v =>
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    simp [body,leafPaths,t.read_child_leaf h p b hn]
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have he := t.skip_child h p b hn
    rw [List.filterMap_cons, he.1]
    simp only [body,descend_subslots]
    have join (a z o : t.TreeEnd) (ls rs : List t.TreeEnd) :
        a :: (ls ++ z :: (rs ++ [o])) = ((a :: ls) ++ (z :: rs)) ++ [o] := by simp
    rw [join,List.filterMap_append,List.filterMap_append]
    have sub_empty (pos : Option Bool) : t.subslots h (p.val ++ [b]) [] pos = t.atEnd h child.val pos := by simp [subslots,child]
    simp only [sub_empty]
    change (t.atEnd h child.val (some false) :: body l (t.subslots h (child.val ++ [false]))).filterMap t.stubPath ++
      (t.atEnd h child.val (some true) :: body r (t.subslots h (child.val ++ [true]))).filterMap t.stubPath ++
      [t.atEnd h (p.val ++ [b]) none].filterMap t.stubPath = _
    rw [left,right]
    simp [he.2,leafPaths,Function.comp_def,child]

/-- The stubs as encountered on the positive boundary, based at the output. -/
theorem diskWalk_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (t.diskWalk h).filterMap t.readStub = none :: t.leafPaths.attach.map some := by
  apply List.map_injective_iff.mpr (Option.map_injective Subtype.val_injective)
  rw [List.map_filterMap]
  change (t.diskWalk h).filterMap t.stubPath = _
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_stubs h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_stubs h r root true (fun a => right_mem_branchAddresses ..)
    have he : t.stubPath (t.atEnd h [] none) = some none := by
      simp [stubPath,atEnd,treeEndEquiv,openOutputEnd,readStub]
    change (t.atEnd h [] none :: ((t.atEnd h root.val (some false) ::
      body l (t.subslots h (root.val ++ [false]))) ++ (t.atEnd h root.val (some true) ::
      body r (t.subslots h (root.val ++ [true]))))).filterMap t.stubPath = _
    rw [List.filterMap_cons,he,List.filterMap_append,left,right]
    simp [root,leafPaths,Function.comp_def]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedContour
section
/-! # Boundary names and numbered turns of a trivalent replacement

The names on the disk walk occur in the prescribed boundary order. Numbering
the slots as output, left, right identifies the disk's positive vertex rotation
with addition of one modulo three.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PlanarPatch.TrivalentTree

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses)

/-- Reading the external stubs on the disk, in order, recovers their original names. -/
theorem diskWalk_namedStubs (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    ((t.diskWalk h).filterMap t.readStub).map (t.stubNames out nd all) = out :: t.labels := by
  rw [diskWalk_stubs, List.map_cons, stubNames_output, List.map_map, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < t.leafPaths.length := t.leafPaths_length ▸ hj
    let k : Fin t.leafPaths.length := ⟨i, hi'⟩
    have ht : t.leafPaths.attach[i]'(by simpa using hi') =
        (t.leafPaths_nodup.getEquiv t.leafPaths) k := by
      apply Subtype.ext
      simp [k]
    simp only [List.getElem_map, Function.comp_apply, ht, stubNames_input, leafName, leafSlot,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

include h in
/-- The parent wire belongs to its nonroot child, and the root supplies the one extra role. -/
theorem card_internalWire_add_one : Fintype.card t.InternalWire + 1 = Fintype.card t.Role := by
  let r : t.Role := ⟨[],h⟩
  have hc := Fintype.card_congr (t.rootedTreeData h).edge
  have hn : Nonempty t.Role := ⟨r⟩
  have hp := Fintype.card_pos_iff.mpr hn
  change Fintype.card {v : t.Role // v ≠ r} = Fintype.card t.InternalWire at hc
  rw [Fintype.card_subtype_compl] at hc
  simp only [Fintype.card_unique] at hc
  omega

/-- Interpret an incident port carrying its original boundary name as an actual tree dart. -/
def namedDartEquiv (e : S ≃ t.Stub) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v} ≃
      {a : t.TreeEnd // t.endOwner h a = v} :=
  (Equiv.sumCongr (Equiv.refl _) (e.subtypeEquiv (fun _ => Iff.rfl))).trans (t.openDartEquiv h v)

theorem namedSlotEquiv_apply (e : S ≃ t.Stub) (v : t.Role)
    (p : t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v}) :
    t.namedSlotEquiv h e v p = slotOfPosition (t.endPosition h (t.namedDartEquiv h e v p).val) := rfl

private theorem slotOfPosition_positive (a : Option Bool) :
    slotOfPosition (positivePosition a) = finRotate 3 (slotOfPosition a) := by
  rcases a with _ | (_ | _) <;> decide

/-- The physical turn from a named port is the port with the next number in cyclic order. -/
theorem positiveTurn_namedSlot (e : S ≃ t.Stub) (v : t.Role) (i : Fin 3) :
    t.positiveTurn h ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm i)).val =
      ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm (finRotate 3 i))).val := by
  let a (j : Fin 3) := (t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm j)
  have hpos (j : Fin 3) : slotOfPosition (t.endPosition h (a j).val) = j :=
    (t.namedSlotEquiv h e v).apply_symm_apply j
  apply (t.treeEndEquiv h).injective
  change t.treeEndEquiv h ((t.positiveTurn h) (a i).val) = t.treeEndEquiv h (a (finRotate 3 i)).val
  simp only [positiveTurn, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  apply Prod.ext
  · exact (a i).property.trans (a _).property.symm
  · apply slotOfPosition.injective
    change slotOfPosition (positivePosition (t.endPosition h (a i).val)) =
      slotOfPosition (t.endPosition h (a (finRotate 3 i)).val)
    rw [slotOfPosition_positive, hpos, hpos]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnEmbedding
section
/-! # The return permutation inside each glued occurrence -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D A S T : Type*} [Fintype D] [Fintype A] (p : Perm D) (q : Perm A)
  (j : S ↪ D) (k : T ↪ A) (hp : Covers p j) (hq : Covers q k)
  (ι : D → A) (ιs : S → T)
  (hturn : ∀ x, ι (p x) = q (ι x)) (hmark : ∀ s, ι (j s) = k (ιs s))
  (hreflect : ∀ x, ι x ∈ Set.range k → x ∈ Set.range j)

include hturn hmark hreflect in
theorem firstStub_map (x : D) : firstStub q k hq (ι x) = ιs (firstStub p j hp x) := by
  induction x using (measure (arrivalTime p j hp)).wf.induction with
  | h x ih =>
    by_cases hx : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := hx
      rw [hmark, firstStub_mark, firstStub_mark]
    · have h₁ : ι x ∉ Set.range k := fun h => hx (hreflect x h)
      have h₂ : arrivalTime p j hp (p x) < arrivalTime p j hp x := by
        rw [arrivalTime_advance p j hp hx]
        exact Nat.lt_succ_self _
      rw [← firstStub_advance q k hq h₁, ← hturn, ← firstStub_advance p j hp hx]
      exact ih _ h₂

include hturn hmark hreflect in
theorem onStubs_map [Fintype S] [Fintype T] (s : S) :
    onStubs q k hq (ιs s) = ιs (onStubs p j hp s) := by
  rw [onStubs_apply, ← hmark, ← hturn]
  exact firstStub_map p q j k hp hq ι ιs hturn hmark hreflect _

/-- Surjectivity on genuine stubs and equality of the local rotation words
identify two maps' returns on the common boundary. -/
theorem onStubs_eq_of_local [Fintype S] {B : Type*} [Fintype B]
    (j' : S ↪ B) (q' : Perm B) (hq' : Covers q' j') {I : Type*} {U : I → Type*}
    [∀ i, DecidableEq (U i)] (index : (i : I) → U i → S)
    (cover : ∀ s, ∃ i u, index i u = s) (word : ∀ i, List (U i))
    (old : ∀ i u, onStubs p j hp (index i u) = index i ((word i).formPerm u))
    (new_ : ∀ i u, onStubs q' j' hq' (index i u) = index i ((word i).formPerm u)) :
    onStubs p j hp = onStubs q' j' hq' := by
  ext s
  obtain ⟨i,u,rfl⟩ := cover s
  exact (old i u).trans (new_ i u).symm

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end
