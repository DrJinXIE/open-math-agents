-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0110x2
import OAI.Fused.B0015x3
import Mathlib.Topology.MetricSpace.Completion
import OAI.Fused.B0077x1
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import OAI.Fused.B0024x0
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Monotone
import OAI.Computability.VPVNP.RAMBitTranscript
import OAI.Fused.B0105x1
import OAI.Fused.B0006
import OAI.Fused.B0080x4

-- SOURCE OAI.Computability.VPVNP.ConfigurationCompletion
section
/-!
# Realizable configurations in completions and limits of rescaled arrays

In Corollary 2.5 and Lemma 4.1 of *VP and VNP differ over every field*,
realizability of finite configurations passes to the metric completion.
Corollary 5.2 uses the same closedness to turn failure to realize the
distances of a cube into uniform exclusion over a class of metric spaces.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RealizableUpToScale

open Filter Set
open scoped Topology

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- The coordinatewise closed set of realizable distance matrices on a
fixed finite label set. -/
theorem isClosed : IsClosed {d : ι → ι → ℝ | RealizableUpToScale k d} :=
  IsSeqClosed.isClosed fun x _ hx hlim ↦ RealizableUpToScale.limit x hx
    fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j

/-- Realizability of every finite configuration passes from a pseudometric
space to its metric completion. -/
theorem completion {X : Type*} [PseudoMetricSpace X]
    (hX : ∀ y : ι → X, RealizableUpToScale k (fun i j ↦ dist (y i) (y j)))
    (z : ι → UniformSpace.Completion X) :
    RealizableUpToScale k (fun i j ↦ dist (z i) (z j)) := by
  let D (w : ι → UniformSpace.Completion X) := fun i j ↦ dist (w i) (w j)
  have hc : Continuous D := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).dist (continuous_apply j)
  let embed (y : ι → X) : ι → UniformSpace.Completion X := fun i ↦ ↑(y i)
  have hdense : DenseRange embed :=
    DenseRange.piMap (fun _ : ι ↦ UniformSpace.Completion.denseRange_coe (α := X))
  refine hdense.induction_on (p := fun w ↦ RealizableUpToScale k (D w)) z
    (isClosed.preimage hc) ?_
  intro y
  simpa only [D, embed, UniformSpace.Completion.dist_eq] using hX y

/-- A class of spaces whose finite configurations are realizable uniformly
excludes any distance matrix which fails realizability, allowing arbitrary
positive rescalings of the marked configurations. -/
theorem notMem_closure_markedDistances {κ : Type*} (X : κ → Type*)
    [∀ j, PseudoMetricSpace (X j)]
    (hX : ∀ (j : κ) (y : ι → X j), RealizableUpToScale k (fun a b ↦ dist (y a) (y b)))
    {d : ι → ι → ℝ} (hd : ¬ RealizableUpToScale k d) :
    d ∉ closure (VPVNP.Grassmann.markedDistances X ι) := by
  intro hm
  apply hd
  refine closure_minimal (t := {D : ι → ι → ℝ | RealizableUpToScale k D}) ?_ isClosed hm
  rintro _ ⟨j, scale, hscale, y, rfl⟩
  exact (hX j y).smul hscale

end WireTensor.RealizableUpToScale

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralTangent
section
/-!
# Rescaling at a basepoint of a wire metric space

Lemma 4.1 passes to a simultaneous limit of rescaled configurations. An
ultrafilter tending to infinity takes that limit for all bounded marked
sequences at once. Its pseudometric retains every finite configuration when
the cone of spectral configurations is closed. Fractional points can be
chosen term by term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The rescaling factors at the successive terms of a marked sequence. -/
def tangentScale (n : ℕ) : ℝ := n + 1

theorem tangentScale_pos (n : ℕ) : 0 < tangentScale n := by unfold tangentScale; positivity

/-- The filter used for simultaneous convergence of all marked distances. -/
noncomputable def tangentFilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem tangentFilter_le_atTop : (tangentFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

/-- Sequences at uniformly bounded rescaled distance from the basepoint. -/
structure Tangent (o : X) where
  /-- Sequence of marked points whose rescaled distances to the basepoint have a common upper
  bound. -/
  point : ℕ → X
  bounded : ∃ C : ℝ, ∀ n, tangentScale n * dist o (point n) ≤ C

variable {o : X}

private theorem bounded_pair (a b : Tangent o) :
    ∃ C : ℝ, ∀ n, tangentScale n * dist (a.point n) (b.point n) ≤ C := by
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨B, hB⟩ := b.bounded
  refine ⟨A+B, fun n ↦ ?_⟩
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (a.point n) o (b.point n))
    (tangentScale_pos n).le
  rw [dist_comm (a.point n) o, mul_add] at ht
  exact ht.trans (add_le_add (hA n) (hB n))

private noncomputable def tangentDist (a b : Tangent o) : ℝ :=
  limUnder tangentFilter (fun n ↦ tangentScale n * dist (a.point n) (b.point n))

private theorem tangentDist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter
      (𝓝 (tangentDist a b)) := by
  obtain ⟨C, hC⟩ := bounded_pair a b
  let d (n : ℕ) := tangentScale n * dist (a.point n) (b.point n)
  have hI : Icc (0 : ℝ) C ∈ tangentFilter.map d := by
    change ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ), d n ∈ Icc 0 C
    exact Eventually.of_forall fun n ↦ ⟨mul_nonneg (tangentScale_pos n).le dist_nonneg, hC n⟩
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (tangentFilter.map d) hI
  exact tendsto_nhds_limUnder ⟨v, hv⟩

noncomputable instance (o : X) : PseudoMetricSpace (Tangent o) where
  dist := tangentDist
  dist_self a := (tendsto_nhds_unique (tangentDist_tendsto a a) (by simp))
  dist_comm a b := by simp only [tangentDist, dist_comm (a.point _) (b.point _)]
  dist_triangle a b c := le_of_tendsto_of_tendsto (tangentDist_tendsto a c)
    ((tangentDist_tendsto a b).add (tangentDist_tendsto b c)) <| Eventually.of_forall fun n ↦ by
      simpa only [Pi.add_apply, ← mul_add] using
        mul_le_mul_of_nonneg_left (dist_triangle (a.point n) (b.point n) (c.point n))
          (tangentScale_pos n).le

/-- Rescaled distances converge to the distance in the tangent pseudometric. -/
theorem tangent_dist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter (𝓝 (dist a b)) :=
  tangentDist_tendsto a b

theorem tangent_dist_eq_of_tendsto {a b : Tangent o} {v : ℝ}
    (h : Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) atTop (𝓝 v)) :
    dist a b = v :=
  tendsto_nhds_unique (tangent_dist_tendsto a b) (h.mono_left tangentFilter_le_atTop)

/-- A geodesic fraction can be taken independently at each term. -/
theorem tangent_hasFractions (hf : HasFractions X) (o : X) : HasFractions (Tangent o) := by
  intro a b t ht ht'
  choose p hp using fun n ↦ hf (a.point n) (b.point n) t ht ht'
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨C, hC⟩ := bounded_pair a b
  have hbounded (n : ℕ) : tangentScale n * dist o (p n) ≤ A + t*C := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle o (a.point n) (p n)) (tangentScale_pos n).le
    rw [mul_add, (hp n).1, mul_left_comm] at htri
    exact htri.trans (add_le_add (hA n) (mul_le_mul_of_nonneg_left (hC n) ht))
  let q : Tangent o := ⟨p, A+t*C, hbounded⟩
  refine ⟨q, ?_, ?_⟩
  · apply tendsto_nhds_unique (tangent_dist_tendsto a q)
    exact ((tangent_dist_tendsto a b).const_mul t).congr fun n ↦ by simp [q, (hp n).1, mul_left_comm]
  · apply tendsto_nhds_unique (tangent_dist_tendsto q b)
    exact ((tangent_dist_tendsto a b).const_mul (1-t)).congr fun n ↦ by simp [q, (hp n).2, mul_left_comm]

/-- Finite configurations pass to the tangent space by closedness of each
realizable cone. The common positive scale absorbs the rescaling factor. -/
theorem tangent_realizableConfigurations {k : Type*} [Field k]
    (h : RealizableConfigurations k X) (o : X) : RealizableConfigurations k (Tangent o) := by
  intro n p
  apply (WireTensor.RealizableUpToScale.isClosed (k := k) (ι := Fin n)).mem_of_tendsto (f := fun i a b ↦
    tangentScale i * dist ((p a).point i) ((p b).point i)) (b := (tangentFilter : Filter ℕ))
  · exact tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ tangent_dist_tendsto _ _
  · exact Eventually.of_forall fun i ↦ (h n (fun a ↦ (p a).point i)).smul (tangentScale_pos i)

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralTangentRay
section
/-!
# Rays in the rescaled tangent space

The rescaling of three geodesic segments in Lemma 4.1 produces rays. For
each pair with common origin their equal-parameter distance is exactly
linear, with slope the infimum of the original positive-parameter ratios.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [MetricSpace X]

/-- A constant-speed geodesic on the unit interval, represented by a total
function on the real line for the coordinate sector constructions. -/
structure RadialSegment (o x : X) where
  /-- Parametrized path that runs at constant speed from the basepoint at zero to its endpoint
  at one. -/
  path : ℝ → X
  start : path 0 = o
  finish : path 1 = x
  speed : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    dist (path r) (path s) = dist o x * |r-s|

theorem exists_radialSegment (hf : HasFractions X) (hT : FractionTransport X) (o x : X) :
    Nonempty (RadialSegment o x) := by
  obtain ⟨g, hg0, hg1, hg⟩ := SpectralGeometry.exists_constantSpeedSegment
    (fun a b t ↦ by
      obtain ⟨z, hz⟩ := hf a b t t.property.1 t.property.2
      exact ⟨z, hz, fun w hw ↦ atFraction_unique hT t.property.1 t.property.2 hw hz⟩) o x
  let p (t : ℝ) := if h : t ∈ Icc (0 : ℝ) 1 then g ⟨t,h⟩ else o
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · simpa [p] using hg0
  · simpa [p] using hg1
  · intro r hr s hs
    simpa only [p, dite_eq_left hr, dite_eq_left hs, mul_comm] using hg ⟨r,hr⟩ ⟨s,hs⟩

variable {o x y : X}

private theorem RadialSegment.origin_dist (a : RadialSegment o x) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    dist o (a.path r) = r * dist o x := by
  simpa only [zero_sub, abs_neg, abs_of_nonneg hr.1, a.start, mul_comm] using a.speed 0 (by simp) r hr

private theorem RadialSegment.fraction (a : RadialSegment o x) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 < t) (ht' : t ≤ 1) : AtFraction o (a.path t) (s/t) (a.path s) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs, hst.trans ht'⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.le, ht'⟩
  constructor
  · rw [a.origin_dist _ hs', a.origin_dist _ htI]
    field_simp
  · rw [a.speed s hs' t htI, a.origin_dist _ htI, abs_of_nonpos (sub_nonpos.mpr hst)]
    field_simp
    ring

theorem radial_ratio_mono (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y) :
    MonotoneOn (fun t ↦ dist (a.path t) (b.path t) / t) (Ioc 0 1) := by
  intro s hs t ht hst
  have h := hT (div_nonneg hs.1.le ht.1.le) ((div_le_one ht.1).mpr hst)
    (a.fraction hs.1.le hst ht.1 ht.2) (b.fraction hs.1.le hst ht.1 ht.2)
  rw [dist_self, mul_zero, zero_add] at h
  apply (div_le_iff₀ hs.1).mpr
  convert h using 1
  ring

/-- The speed of separation in the tangent cone. -/
noncomputable def radialSlope (a : RadialSegment o x) (b : RadialSegment o y) : ℝ :=
  sInf ((fun t ↦ dist (a.path t) (b.path t)/t) '' Ioc 0 1)

theorem radialSlope_le_ratio (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    radialSlope a b ≤ dist (a.path t) (b.path t)/t := by
  apply csInf_le _ (mem_image_of_mem _ ht)
  exact ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ div_nonneg dist_nonneg hs.1.le⟩

theorem radialSlope_le_dist (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b ≤ dist x y := by
  simpa only [a.finish, b.finish, div_one] using
    radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩

private noncomputable def rayValue (a : RadialSegment o x) (r : ℝ) (n : ℕ) : X :=
  if r / tangentScale n ∈ Icc 0 1 then a.path (r / tangentScale n) else o

/-- Rescaling a segment produces a ray defined at every nonnegative time. -/
noncomputable def tangentRay (a : RadialSegment o x) (r : ℝ) : Tangent o := by
  refine ⟨rayValue a r, max 0 r * dist o x, fun n ↦ ?_⟩
  unfold rayValue
  split_ifs with ht
  · rw [a.origin_dist _ ht, ← mul_assoc, mul_div_cancel₀ r (tangentScale_pos n).ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · simp only [dist_self, mul_zero]
    exact mul_nonneg (le_max_left _ _) dist_nonneg

private theorem parameter_eventually (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / tangentScale n ∈ Icc 0 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
  exact ⟨div_nonneg hr (tangentScale_pos n).le, (div_le_one (tangentScale_pos n)).mpr
    (by unfold tangentScale; linarith)⟩

/-- The ray inherits the speed of its original segment. -/
theorem tangentRay_speed (a : RadialSegment o x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (tangentRay a r) (tangentRay a s) = dist o x * |r-s| := by
  apply tangent_dist_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [parameter_eventually r hr, parameter_eventually s hs] with n hnr hns
  change _ = tangentScale n * dist (rayValue a r n) (rayValue a s n)
  rw [rayValue, rayValue, ite_eq_left hnr, ite_eq_left hns, a.speed _ hnr _ hns,
    ← sub_div, abs_div, abs_of_pos (tangentScale_pos n)]
  field_simp [(tangentScale_pos n).ne']

/-- The distance between two rays at time `r` is exactly `r` times their
common infinitesimal separation. -/
theorem tangentRay_cross (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y)
    {r : ℝ} (hr : 0 ≤ r) : dist (tangentRay a r) (tangentRay b r) = radialSlope a b * r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · apply tangent_dist_eq_of_tendsto
    simp [tangentRay, rayValue, a.start, b.start]
  let d := dist (tangentRay a r) (tangentRay b r)
  have hd := tangent_dist_tendsto (tangentRay a r) (tangentRay b r)
  let q := fun t ↦ dist (a.path t) (b.path t)/t
  have heq : ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ),
      tangentScale n * dist ((tangentRay a r).point n) ((tangentRay b r).point n) =
      r * q (r / tangentScale n) := by
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n ht
    simp only [tangentRay, rayValue, ite_eq_left ht, q]
    field_simp [hr.ne']
  have hlim : Tendsto (fun n ↦ r * q (r / tangentScale n)) tangentFilter (𝓝 d) := hd.congr' heq
  apply le_antisymm
  · rw [← div_le_iff₀ hr]
    apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    apply (div_le_iff₀ hr).mpr
    apply le_of_tendsto hlim
    have htend : ∀ᶠ n : ℕ in atTop, r / tangentScale n ≤ t := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r / t)] with n hn
      apply (div_le_iff₀ (tangentScale_pos n)).mpr
      have := (div_le_iff₀ ht.1).mp hn
      unfold tangentScale
      nlinarith only [this, ht.1.le]
    filter_upwards [tangentFilter_le_atTop htend, tangentFilter_le_atTop (parameter_eventually r hr.le)]
      with n hn hi
    exact (mul_le_mul_of_nonneg_left (radial_ratio_mono hT a b ⟨div_pos hr (tangentScale_pos n), hi.2⟩ ht hn)
      hr.le).trans_eq (mul_comm _ _)
  · rw [mul_comm]
    apply ge_of_tendsto hlim
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n hn
    exact mul_le_mul_of_nonneg_left (radialSlope_le_ratio a b ⟨div_pos hr (tangentScale_pos n), hn.2⟩) hr.le

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralOppositeRays
section
/-! # Opposite rays in the spectral tangent space

At a midpoint the rays toward the two original endpoints separate at twice
the speed of either ray. Applying the triangle inequality to points arbitrarily
far along those rays gives the quadratic comparison of Lemma 4.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable {X : Type*} [MetricSpace X] {x y o : X}

/-- Equal-parameter points on the two halves of a segment have exactly the
sum of their distances from the midpoint. -/
theorem opposite_segment_distance (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a.path t) (b.path t) = 2 * t * dist o x := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hxy : dist x y = 2 * dist o x := by linarith only [hx]
  have hy : dist o y = dist o x := by linarith only [ho.2, hx]
  have hxa := a.speed 1 (by simp) t ht
  have hby := b.speed t ht 1 (by simp)
  have hao := a.speed t ht 0 (by simp)
  have hob := b.speed 0 (by simp) t ht
  rw [a.finish, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hxa
  rw [b.finish, hy, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hby
  rw [a.start, sub_zero, abs_of_nonneg ht.1] at hao
  rw [b.start, hy, zero_sub, abs_neg, abs_of_nonneg ht.1] at hob
  have hu := dist_triangle (a.path t) o (b.path t)
  have hl := (dist_triangle x (a.path t) y).trans
    (add_le_add (le_rfl (a := dist x (a.path t))) (dist_triangle (a.path t) (b.path t) y))
  rw [hxa, hby, hxy] at hl
  rw [hao, hob] at hu
  linarith only [hl, hu]

/-- Opposite directions at a midpoint attain the full separation speed. -/
theorem radialSlope_opposite (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) : radialSlope a b = 2 * dist o x := by
  have hratio (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      dist (a.path t) (b.path t) / t = 2 * dist o x := by
    rw [opposite_segment_distance ho a b ⟨ht.1.le, ht.2⟩]
    field_simp [ht.1.ne']
  apply le_antisymm
  · exact (radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩).trans_eq
      (hratio 1 ⟨zero_lt_one, le_rfl⟩)
  · apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    exact (hratio t ht).ge

/-- Opposite rays in the tangent space have linear separation at every
nonnegative parameter, including parameters beyond the original endpoints. -/
theorem tangentRay_opposite (hT : FractionTransport X) (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay b t) = 2 * t * dist o x := by
  rw [tangentRay_cross hT a b ht, radialSlope_opposite ho a b]
  ring

/-- If the two distances to the opposite rays obey the Euclidean quadratic
formula, the triangle inequality at arbitrarily large parameters bounds the
sum of the two squared distances at unit parameter. -/
theorem opposite_ray_quadratic_bound {A B α β : ℝ} (hA : 0 ≤ A) (a b : ℝ → ℝ)
    (htri : ∀ t, 0 ≤ t → 2 * t * A ≤ a t + b t)
    (ha : ∀ t, 0 ≤ t → a t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (α ^ 2 - A ^ 2 - B ^ 2))
    (hb : ∀ t, 0 ≤ t → b t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (β ^ 2 - A ^ 2 - B ^ 2)) :
    2 * (A ^ 2 + B ^ 2) ≤ α ^ 2 + β ^ 2 := by
  by_contra! h
  let gap := 2 * (A ^ 2 + B ^ 2) - (α ^ 2 + β ^ 2)
  have hgap : 0 < gap := sub_pos.mpr h
  let t := (2 * B ^ 2 + 1) / gap
  have ht : 0 ≤ t := div_nonneg (by positivity) hgap.le
  have hmul : t * gap = 2 * B ^ 2 + 1 := div_mul_cancel₀ _ hgap.ne'
  have hsq := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) ht) hA)
    ((mul_nonneg (mul_nonneg (by norm_num) ht) hA).trans (htri t ht))).mpr (htri t ht)
  dsimp only [gap] at hmul
  nlinarith only [hsq, sq_nonneg (a t - b t), ha t ht, hb t ht, hmul]

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TangentRatio
section
/-! # The radial slope and its equality case

The proof of Lemma 4.1 of *VP and VNP differ over every field* compares
the endpoint distance with the right limit of the equal-parameter ratios.
Equality forces the original segments to have the same equal-parameter
distances as their tangent rays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {o x y : X}

theorem radialSlope_nonneg (a : RadialSegment o x) (b : RadialSegment o y) : 0 ≤ radialSlope a b := by
  refine le_csInf ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg dist_nonneg ht.1.le

/-- The radial ratios converge from the right at zero to their infimum. -/
theorem radialRatio_tendsto (hT : FractionTransport X)
    (a : RadialSegment o x) (b : RadialSegment o y) :
    Tendsto (fun t ↦ dist (a.path t) (b.path t) / t) (𝓝[>] (0 : ℝ)) (𝓝 (radialSlope a b)) := by
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hl.trans_le (radialSlope_le_ratio a b ⟨ht.1, ht.2.le⟩)
  · obtain ⟨_, ⟨t, ht, rfl⟩, htu⟩ := exists_lt_of_csInf_lt
      ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) hu
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact (radial_ratio_mono hT a b ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le).trans_lt htu

/-- The distance between endpoints attains the radial slope exactly when the
equal-parameter distance between the two original segments grows linearly. -/
theorem radialSlope_eq_endpoint (hT : FractionTransport X)
    (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b = dist x y ↔
      ∀ t ∈ Icc (0 : ℝ) 1, dist (a.path t) (b.path t) = radialSlope a b * t := by
  constructor
  · intro heq t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp [a.start, b.start]
    · apply (div_eq_iff hpos.ne').mp
      apply le_antisymm _ (radialSlope_le_ratio a b ⟨hpos, ht.2⟩)
      have h := radial_ratio_mono hT a b ⟨hpos, ht.2⟩ (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) ht.2
      simpa [heq, a.finish, b.finish] using h
  · intro heq
    simpa [a.finish, b.finish] using (heq 1 ⟨zero_le_one, le_rfl⟩).symm

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMValidatorSuccessor
section
/-!
# Reading both successor fields at a site

The two eight-word fields occupy the first `16*w` incident bits in Lemma 10.1.
On an internal edge the site parses and checks the candidate successor. On a
missing edge it checks the zero clamp. The initial site supplies its own start
state, and the terminal site has no target cut. The same fields supply the
two records used in the predecessor check after sorting.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMLayout RAMSerialization

variable {d e w : ℕ}

/-- Read the contiguous field at base address `8*w*dir`. -/
def successorField (w : ℕ) (raw : ℕ → Bool) (dir : Fin 2) : Fin (8 * w) → Bool :=
  fun j ↦ raw (8 * w * dir.val + j.val)

private def zeroPrefix {n : ℕ} (b : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool × ℕ
  | 0, _ => (true, 1)
  | k+1, hk =>
    if b ⟨k, hk⟩ then (false, 6)
    else
      let next := zeroPrefix b k (by omega)
      (next.1, 6 + next.2)

private theorem zeroPrefix_spec {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (zeroPrefix b k hk).1 = true ↔ ∀ i : Fin n, i.val < k → b i = false := by
  induction k with
  | zero => simp [zeroPrefix]
  | succ k ih =>
    cases h : b ⟨k, hk⟩ with
    | true =>
      simp only [zeroPrefix, h, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact fun hall ↦ Bool.noConfusion (h.symm.trans (hall ⟨k, hk⟩ (by simp)))
    | false =>
      simp only [zeroPrefix, h, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
        · exact hall i hi
        · exact (Fin.ext hi : i = ⟨k, hk⟩) ▸ h
      · exact fun hall i hi ↦ hall i (Nat.lt_succ_of_lt hi)

private theorem zeroPrefix_all {n : ℕ} (b : Fin n → Bool) :
    (zeroPrefix b n le_rfl).1 = true ↔ b = fun _ ↦ false := by
  rw [zeroPrefix_spec]
  exact ⟨fun h ↦ funext fun i ↦ h i i.isLt, fun h i _ ↦ congrFun h i⟩

private theorem zeroPrefix_steps {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (zeroPrefix b k hk).2 ≤ 6 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih (by omega)
    rw [zeroPrefix]
    split <;> dsimp <;> omega

private structure EdgeRead (w cap : ℕ) where
  value : Option (Successor w cap)
  valid : Bool
  steps : ℕ

/-- Computing the base costs two multiplications. Each decoder bit read adds
the base to its within-field offset. In the zero test this addition is already
included in the six operations per iteration (test, decrement, address, load,
branch on bit, loop branch). The four fixed operations cover base setup,
dispatch and return. -/
private def readEdge {cap : ℕ} (hw : 2 ≤ w) (hc : cap < 2 ^ w) (raw : ℕ → Bool)
    (dir : Fin 2) (present : Bool) : EdgeRead w cap :=
  let bits := successorField w raw dir
  if present then
    let decoded := scanSuccessor hw hc bits
    ⟨some decoded.1.1, decoded.1.2, decoded.2 + 8 * w + 4⟩
  else
    let check := zeroPrefix bits (8 * w) le_rfl
    ⟨none, check.1, check.2 + 4⟩

private theorem readEdge_cost {cap : ℕ} (hw : 2 ≤ w) (hc : cap < 2 ^ w)
    (raw : ℕ → Bool) (dir : Fin 2) (present : Bool) :
    (readEdge hw hc raw dir present).steps ≤ 236 * (w+1) := by
  cases present
  · have := zeroPrefix_steps (successorField w raw dir) _ le_rfl
    simp only [readEdge, Bool.false_eq_true, ↓reduceIte]
    omega
  · have := scanSuccessor_cost hw hc (successorField w raw dir)
    simp only [readEdge, ↓reduceIte]
    omega

private def successorCut {cap : ℕ} (s : Successor w cap) : Cut w :=
  ⟨s.cost.val, s.state⟩

private def successorRecord {cap : ℕ} (s : Successor w cap) : Option (Record (Word w)) :=
  s.lastRecord.map WordRecord.record

/-- The parts of the successor fields needed before and after the local sort. -/
structure SiteSuccessors (w : ℕ) where
  /-- Incoming cumulative cost and persistent state for the site, using the prescribed initial
  cut at the first site. -/
  input : Cut w
  /-- Outgoing successor cut when the site has a following processor in the chain. -/
  output : Option (Cut w)
  /-- Predecessor's final record recovered from the incoming successor field for the boundary
  check. -/
  received : Option (Record (Word w))
  /-- Final record carried by the site's outgoing successor field and checked against its local
  record sequence. -/
  sent : Option (Record (Word w))
  /-- Whether both successor fields pass their decoding checks, including the zero clamp where
  an edge is absent. -/
  valid : Bool

/-- Check both fields even on malformed input. The fixed allowance covers
site endpoint tests, copies of the selected cut and record registers, and
combining the two success flags. -/
def scanSuccessors (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w) (v : Fin (2^d))
    (raw : ℕ → Bool) : SiteSuccessors w × ℕ :=
  let inc := readEdge hw hc raw 1 (decide (0 < v.val))
  let out := readEdge hw hc raw 0 (decide (v.val + 1 < 2^d))
  (⟨(inc.value.map successorCut).getD ⟨0, some initial⟩, out.value.map successorCut,
    inc.value.bind successorRecord, out.value.bind successorRecord, out.valid && inc.valid⟩,
    inc.steps + out.steps + 32)

/-- A uniform bound on raw incident arrays, including nonzero end fields
and unrecognized tags. -/
theorem scanSuccessors_cost (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w)
    (v : Fin (2^d)) (raw : ℕ → Bool) :
    (scanSuccessors hw hc initial v raw).2 ≤ 512 * (w+1) := by
  simp only [scanSuccessors]
  have := readEdge_cost hw hc raw 1 (decide (0 < v.val))
  have := readEdge_cost hw hc raw 0 (decide (v.val + 1 < 2^d))
  omega

/-- The first conjunct of the outgoing encoding check. -/
def SuccessorSendOK (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  if h : v.val + 1 < 2^d then
    a.1 ⟨v.val, by omega⟩ = (messageBits hw hc (parseMessages hw hc a)).1 ⟨v.val, by omega⟩
  else True

/-- The first conjunct of the incoming encoding check. -/
def SuccessorReceiveOK (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  if h : 0 < v.val then
    a.1 ⟨v.val - 1, by have := v.isLt; omega⟩ =
      (messageBits hw hc (parseMessages hw hc a)).1 ⟨v.val - 1, by have := v.isLt; omega⟩
  else True

private theorem successorField_at (raw : ℕ → Bool) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) (hraw : ∀ slot, raw (offset d (2^e) w slot).val =
      (incidentEquiv d (2^e) w a).val (v, slot)) (dir : Fin 2) (j : Fin (8*w)) :
    successorField w raw dir j = (incidentEquiv d (2^e) w a).val (v, .inl (dir, j)) := by
  simpa [successorField, offset_successor] using hraw (.inl (dir, j))

private theorem send_read_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : SendArrays d (2^e) w) (v : Fin (2^d)) (raw : ℕ → Bool)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    let out := readEdge hw hc raw 0 (decide (v.val + 1 < 2^d))
    (out.value = if h : v.val + 1 < 2^d then some ((parseMessages hw hc a).1 ⟨v.val, by omega⟩)
      else none) ∧ (out.valid = true ↔ SuccessorSendOK hw hc a v) := by
  by_cases hv : v.val + 1 < 2^d
  · let edge : Fin (2^d-1) := ⟨v.val, by omega⟩
    have he : successorField w raw 0 = a.1 edge := funext fun j ↦
      (successorField_at raw a v hraw 0 j).trans (incident_send a (.inl (edge, j)))
    simp only [hv, decide_true, readEdge, ↓reduceIte, ↓reduceDIte, he, scanSuccessor_value,
      scanSuccessor_valid, SuccessorSendOK]
    exact ⟨rfl, Iff.rfl⟩
  · have he : successorField w raw 0 = fun _ ↦ false := funext fun j ↦
      (successorField_at raw a v hraw 0 j).trans (incident_clamp a _ (peer_send_end v (by
        have := v.isLt; omega) j))
    simp [hv, readEdge, he, zeroPrefix_all, SuccessorSendOK]

private theorem receive_read_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : SendArrays d (2^e) w) (v : Fin (2^d)) (raw : ℕ → Bool)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    let inc := readEdge hw hc raw 1 (decide (0 < v.val))
    (inc.value = if h : 0 < v.val then
      some ((parseMessages hw hc a).1 ⟨v.val-1, by have := v.isLt; omega⟩) else none) ∧
      (inc.valid = true ↔ SuccessorReceiveOK hw hc a v) := by
  by_cases hv : 0 < v.val
  · let edge : Fin (2^d-1) := ⟨v.val-1, by have := v.isLt; omega⟩
    have he : successorField w raw 1 = a.1 edge := funext fun j ↦
      (successorField_at raw a v hraw 1 j).trans (incident_receive_successor a v hv j)
    simp only [hv, decide_true, readEdge, ↓reduceIte, ↓reduceDIte, he, scanSuccessor_value,
      scanSuccessor_valid, SuccessorReceiveOK]
    exact ⟨rfl, Iff.rfl⟩
  · have he : successorField w raw 1 = fun _ ↦ false := funext fun j ↦
      (successorField_at raw a v hraw 1 j).trans (incident_clamp a _ (peer_receive_start v (by omega) j))
    simp [hv, readEdge, he, zeroPrefix_all, SuccessorReceiveOK]

/-- Match both cut registers, both record registers and the validity flag
to the typed site validator on its incident shared-bit assignment. -/
structure SiteSuccessors.Spec (s : SiteSuccessors w) (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (initial : Word w) (v : Fin (2^d)) (a : SendArrays d (2^e) w) : Prop where
  input_eq : s.input = inputCut ⟨0, some initial⟩ (unpackMessages (parseMessages hw hc a)).chain v
  output_eq : s.output = outputCut (unpackMessages (parseMessages hw hc a)).chain v
  received_eq : s.received = RAMBoundary.receive (unpackMessages (parseMessages hw hc a)).memory.lastRecords v
  sent_eq : s.sent = RAMBoundary.outgoing (unpackMessages (parseMessages hw hc a)).memory.lastRecords v
  valid_iff : s.valid = true ↔ SuccessorSendOK hw hc a v ∧ SuccessorReceiveOK hw hc a v

theorem scanSuccessors_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w)
    (v : Fin (2^d)) (raw : ℕ → Bool) (a : SendArrays d (2^e) w)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    (scanSuccessors hw hc initial v raw).1.Spec hw hc initial v a := by
  obtain ⟨hout, hvalidOut⟩ := send_read_spec hw hc a v raw hraw
  obtain ⟨hin, hvalidIn⟩ := receive_read_spec hw hc a v raw hraw
  constructor
  · simp only [scanSuccessors, hin, inputCut]
    by_cases hv : 0 < v.val
    · simp [hv, Nat.ne_of_gt hv, successorCut, unpackMessages]
    · simp [show v.val = 0 by omega]
  · simp only [scanSuccessors, hout, outputCut]
    split <;> rfl
  · simp only [scanSuccessors, hin]
    rcases v with ⟨i, hi⟩
    cases i <;> rfl
  · simp only [scanSuccessors, hout, RAMBoundary.outgoing]
    split <;> rfl
  · simp only [scanSuccessors, Bool.and_eq_true, hvalidOut, hvalidIn]

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortIncident
section
/-!
# Linear addressing of a site's incident fields

The word validator sees a contiguous bit array. Restricting the sender
arrays to a site uses the physical port offsets, including clamped ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- Extend the finite local bit array by zero at unused addresses. -/
def readIncident {n : ℕ} (inc : Fin n → Bool) (a : ℕ) : Bool :=
  if h : a < n then inc ⟨a, h⟩ else false

@[simp] theorem readIncident_at {n : ℕ} (inc : Fin n → Bool) (i : Fin n) :
    readIncident inc i.val = inc i := by simp [readIncident, i.isLt]

end RAMSort

namespace BurstRAM

open RAMLayout RAMSort

variable {d e w : ℕ}

/-- Read the bit at a site’s linear incident address from its shared sender arrays, returning
false beyond the incident layout. -/
def sortIncident (b : SendArrays d (2^e) w) (v : Fin (2^d)) (a : ℕ) : Bool :=
  readIncident (fun j ↦ (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)) a

@[simp] theorem sortIncident_offset (b : SendArrays d (2^e) w) (v : Fin (2^d))
    (slot : RAMLayout.Slot d (2^e) w) :
    sortIncident b v (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w b).val (v, slot) := by
  simp [sortIncident]

theorem record_width (e : ℕ) : 2^(2+e) = 4*2^e := by rw [Nat.pow_add]

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortScanMessages
section
/-!
# Costed sorting replay on the validator's physical messages

The linear-address scan inspects the exact incident bit intervals allocated
to the site's own sort sends and to its partner's sends. Its acceptance
therefore checks canonicality of both physical fields and exactly the typed
send constraints. Its output recovers the typed validator's sorted block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSerialization RAMMemory RAMSort

variable {d e w : ℕ}

private abbrev layers (e d : ℕ) := phases ((2+e)+d) ((2+e)+d) le_rfl

private def physicalLayer (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride) :=
  (crossStageEquiv (2+e) d).symm ⟨s, hs⟩

private theorem rawSlice (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d))
    (hs : 2+e ≤ s.stride) (dir : Fin 2) (i : Fin (2^(2+e))) :
    (fun bit : Fin (5*w) ↦ sortIncident b v
      ((fieldStart (2+e) w s.phase s.stride dir i.val).eval + bit.val)) =
      recordSlice (2^e) w
        (b.2 (physicalLayer s hs) (if dir = 0 then v else (physicalLayer s hs).partner v))
        (recordPosition e i) := by
  funext bit
  rw [fieldStart_physical (record_width e) s hs dir i bit, sortIncident_offset]
  have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
  rcases hv with he | he
  · obtain rfl : dir = 0 := Fin.ext he
    simp only [ite_true]
    exact incident_send b (.inr (physicalLayer s hs, v, _))
  · obtain rfl : dir = 1 := Fin.ext he
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact incident_receive_sort ..

/-- Both blocks actually incident at this site in each cross-layer have
canonical record encoding. -/
def SortCanonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  ∀ l, b.2 l v = (messageBits hw hc (parseMessages hw hc b)).2 l v ∧
    b.2 l (l.partner v) = (messageBits hw hc (parseMessages hw hc b)).2 l (l.partner v)

private theorem readSlot_of_canonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride)
    (dir : Fin 2) (i : Fin (2^(2+e))) (hcan : SortCanonical hw hc b v) :
    (readSlot hw (sortIncident b v) s dir i).1 =
      some ((unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs)
        (if dir = 0 then v else (physicalLayer s hs).partner v) i) := by
  let l := physicalLayer s hs
  let u := if dir = 0 then v else l.partner v
  let records := (parseMessages hw hc b).2 l u
  have hbits : b.2 l u = (blockFormat (2^e) hw).encode records := by
    dsimp only [records, u]
    split
    · exact (hcan l).1
    · exact (hcan l).2
  have hslice : recordSlice (2^e) w (b.2 l u) (recordPosition e i) =
      (recordFormat hw).encode (records (recordPosition e i)) :=
    (congrArg (fun y ↦ recordSlice (2^e) w y (recordPosition e i)) hbits).trans (blockEncode_slice ..)
  simp only [readSlot, rawSlice b v s hs dir i, decodeSlot_eq]
  rw [show (recordFormat hw).decode (recordSlice (2^e) w (b.2 l u) (recordPosition e i)) =
    some (records (recordPosition e i)) from ((recordFormat hw).decode_iff ..).mpr hslice]
  rfl

private theorem loadsOfStages {h : ℕ} (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Fin (2^d))
    (f : ∀ s : Stage (h+d), Sends h d s (OrderedSlot (Word w)))
    (hf : ∀ s, Loads hw raw s (f s) v) (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    LoadsStages hw raw v ss ((fieldsOfStages ss hn) (fun s _ ↦ f s)) := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨hf s, ih hn.of_cons⟩

private theorem loadsMessages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (hcan : SortCanonical hw hc b v) :
    LoadsStages hw (sortIncident b v) v (layers e d)
      (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends) := by
  apply loadsOfStages hw _ v
    (fun s hs ↦ (unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs))
  intro s hs i
  constructor
  · simpa using readSlot_of_canonical hw hc b v s hs 0 i hcan
  · rw [sourceSite_eq_physical]
    simpa [physicalLayer] using readSlot_of_canonical hw hc b v s hs 1 i hcan
  exact phases_nodup le_rfl

private theorem canonicalOfScan (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w)))
    (hp : (scanStages hw (sortIncident b v) v (layers e d) input).ok = true) :
    SortCanonical hw hc b v := by
  intro l
  let s := (crossStageEquiv (2+e) d) l
  have hl : physicalLayer s.val s.property = l := (crossStageEquiv (2+e) d).symm_apply_apply l
  have hall (dir : Fin 2) :
      ∀ k, ∃ r, recordSlice (2^e) w (b.2 l (if dir = 0 then v else l.partner v)) k =
        (recordFormat hw).encode r := by
    intro k
    obtain ⟨i, rfl⟩ := (recordPosition e).surjective k
    obtain ⟨r, hr⟩ := scanStages_canonical hw (sortIncident b v) v _ input hp s.val (mem_fullPhases _)
      s.property dir i
    rw [rawSlice b v s.val s.property dir i, hl] at hr
    exact ⟨r, hr⟩
  constructor
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 0)
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 1)

/-- Exact acceptance criterion for the costed local sorting scan on an
arbitrary raw assignment. -/
theorem sortScan_messages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) :
    (scanStages hw (sortIncident b v) v (layers e d) input).ok = true ↔
      SortCanonical hw hc b v ∧ checks v (layers e d)
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        input := by
  constructor
  · intro hp
    have hcan := canonicalOfScan hw hc b v input hp
    exact ⟨hcan, ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mp hp⟩
  · rintro ⟨hcan, hp⟩
    exact ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mpr hp

/-- With canonically parsed sorting fields, the record array handed to the
predecessor check is the exact `outputAt` array of the typed validator. -/
theorem sortScan_output (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) (hcan : SortCanonical hw hc b v) :
    (fun i ↦ ((scanStages hw (sortIncident b v) v (layers e d) input).block i).record) =
      outputAt (unpackMessages (parseMessages hw hc b)).memory v input :=
  congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) ↦ fun i ↦ (f i).record)
    ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).1)

end BurstRAM

end VPVNP
end Computability
end OAI
end
