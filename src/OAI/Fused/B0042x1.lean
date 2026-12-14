-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Finset.Sort

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorChord
section
/-!
# Comparing affine chords with parallel displacements

Contract one chord toward a center chosen to land its initial point at the
interior base of the other chord. At a sufficiently small scale this center
lies in the parameter domain, so Busemann convexity compares the two speeds.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))

include hseg hcon

/-- Comparing proportional chords when the chord on the left starts in the interior. -/
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase : (1-t) • z t + t • r = p := by
    simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by
    rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      (1-t) • z t + t • s = ((1-t) • z t + t • r) + t • (s-r) := by rw [smul_sub]; abel
      _ = p + (t / c) • (q - p) := by rw [hbase, htq]
      _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring

/-- Proportional chords with both bases in the interior have equal rescaled lengths. -/
theorem convex_chord_dist_eq {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ interior C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s-r)) : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he' : s - r = c⁻¹ • (q-p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorBoundary
section
/-!
# Extending a seminorm description from the interior

Moving both endpoints toward a fixed interior point gives interior chords.
Their image endpoints tend to the original endpoints by the constant-speed law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

/-- An affine constant-speed map on a convex set with nonempty interior inherits
the interior seminorm distance formula on every chord of the set. -/
theorem convex_chord_dist_boundary {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p + t • q)) = t * dist (H p) (H q))
    (N : Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨o, ho⟩ := hI
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x : E) (hx : x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x : E) (hx : x ∈ C) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord, add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorTriangleSeminorm
section
/-!
# A seminorm from parallel chords of a convex domain

An interior neighborhood contains a homothetic copy of each finite
configuration. Proportionality for parallel chords makes the rescaled distance
independent of the copy and turns the triangle inequality into subadditivity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

private theorem seminorm_of_interior_chords {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (H : E → X)
    (hchord : ∀ {p q r s : E}, p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c : ℝ}, 0 < c → q - p = c • (s - r) → dist (H p) (H q) = c * dist (H r) (H s)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, ho⟩ := hne
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ U) (hq : q ∈ U) {c : ℝ} (hc : 0 < c) (v : E)
      (he : q - p = c • v) : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  have fzero : f 0 = 0 := by simp [f]
  have fneg (v : E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm, rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a : ℝ) (ha : 0 < a) (v : E) : f (a • v) = a * f v := by
    let t := k (a • v)
    have ht : 0 < t := hk _
    have h : o + t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left, smul_smul]), mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul, fneg] at h
      simpa [Real.norm_eq_abs, abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le, fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)

/-- A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space. -/
theorem convex_seminorm_of_affine {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨N, hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N, convex_chord_dist_boundary hC hI H hseg N hN⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorSeminorm
section
/-! # The seminorm on the parameter quadrant of an unbounded sector -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- The distance on a Busemann convex affine sector extends to a seminorm
on the difference space of its parameters. -/
theorem quadrant_seminorm_of_affine (H : (ℝ × ℝ) → X)
    (hseg : ∀ p q : ℝ × ℝ, 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z p q : ℝ × ℝ, 0 ≤ z → 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p - q) := by
  have hC : Convex ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (convex_Ici _).prod (convex_Ici _)
  have hI : (interior (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))).Nonempty := by
    refine ⟨(1,1), ?_⟩
    rw [interior_prod_eq, interior_Ici]
    change 0 < (1 : ℝ) ∧ 0 < (1 : ℝ)
    norm_num
  obtain ⟨N, hN⟩ := convex_seminorm_of_affine hC hI H
    (fun p hp q hq ↦ hseg p q hp hq) (fun z hz p hp q hq ↦ hcon z p q hz hp hq)
  exact ⟨N, fun p q hp hq ↦ hN p hp q hq⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Rank
section
/-! # The height and radical tests for rectangular matrix multiplication

The load at a site is the sum of its incident logarithmic wire dimensions.
This file proves the equivalence of the two numerical tests in the rectangular
rank theorem, including the cases of zero loads and saturated flattenings.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped BigOperators Topology
noncomputable section

/-- The three site loads for the cyclically ordered wires. -/
def loads (w12 w23 w31 : ℝ) : Fin 3 → ℝ := ![w31 + w12, w12 + w23, w23 + w31]

/-- Inequality (height-bound), tested at independently chosen positive heights. -/
def HeightTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1)

/-- The flattening and radical inequalities of the rectangular rank theorem. -/
def RadicalTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  (∀ i, m i ≤ L) ∧ L ≤ ∑ i, Real.sqrt (L ^ 2 - m i ^ 2)

/-- The diagonal-price upper bound is positive for every triple of heights. -/
theorem heightDenom_pos (a : Fin 3 → ℝ) : 0 < ∑ i, Real.sqrt (1 + a i ^ 2) - 1 := by
  have h i : 1 ≤ Real.sqrt (1 + a i ^ 2) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (a i)])
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem HeightTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : HeightTest m L) (hLU : L ≤ U) :
    HeightTest m U := by
  intro a ha
  exact (h a ha).trans (mul_le_mul_of_nonneg_right hLU (heightDenom_pos a).le)

private theorem le_at_right_endpoint {f g : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, x < y → f y ≤ g y) : f x ≤ g x := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] x) hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with y hy using h y hy

/-- Zero-height sites are obtained by approaching from positive heights. -/
theorem HeightTest.nonnegHeights {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1) := by
  let f (t : ℝ) := ∑ i, (a i + t) * m i
  let g (t : ℝ) := L * (∑ i, Real.sqrt (1 + (a i + t) ^ 2) - 1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have bound : f 0 ≤ g 0 := le_at_right_endpoint hf hg
    (fun t ht => h (fun i => a i + t) (fun i => add_pos_of_nonneg_of_pos (ha i) ht))
  simpa [f, g] using bound

theorem HeightTest.nonneg {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) : 0 ≤ L := by
  have hzero := h.nonnegHeights (fun _ => 0) (fun _ => le_rfl)
  norm_num [Fin.sum_univ_three] at hzero
  linarith

/-- Sending one height to infinity gives the corresponding flattening inequality. -/
theorem HeightTest.load_le {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) (i : Fin 3) :
    m i ≤ L := by
  by_contra! hsmall
  let x := (2 * L + 1) / (m i - L)
  have hx : 0 < x := div_pos (by linarith [h.nonneg]) (sub_pos.mpr hsmall)
  have hax := h.nonnegHeights (fun j => if j = i then x else 0)
    (fun j => by split <;> positivity)
  have hbound : x * m i ≤ L * (Real.sqrt (1 + x ^ 2) + 1) := by
    fin_cases i <;> simp [Fin.sum_univ_three] at hax ⊢ <;> linarith
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hden : x * (m i - L) = 2 * L + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hsmall.ne')
  nlinarith [mul_le_mul_of_nonneg_left hs h.nonneg]

private theorem minimizing_height {p b : ℝ} (hb : 0 ≤ b) (hbp : b < p) :
    let r := Real.sqrt (p ^ 2 - b ^ 2)
    p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r := by
  dsimp only
  let r := Real.sqrt (p ^ 2 - b ^ 2)
  have hdiff : 0 < p ^ 2 - b ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hbp) (show 0 < p + b by linarith)]
  have hr : 0 < r := Real.sqrt_pos.2 hdiff
  have hrsq : r ^ 2 = p ^ 2 - b ^ 2 := Real.sq_sqrt hdiff.le
  have hs : Real.sqrt (1 + (b / r) ^ 2) = p / r := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (hb.trans hbp.le) hr.le)).mpr
    field_simp
    nlinarith
  change p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r
  rw [hs]
  field_simp
  nlinarith

/-- Minimize each summand after increasing the rank parameter, then let it decrease to
its original value. This also handles sites with load equal to that parameter. -/
theorem HeightTest.radicalTest {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (hm : ∀ i, 0 ≤ m i) : RadicalTest m L := by
  refine ⟨h.load_le, ?_⟩
  apply le_at_right_endpoint (f := id) (g := fun p => ∑ i, Real.sqrt (p ^ 2 - m i ^ 2))
    continuous_id (by fun_prop)
  intro p hp
  let a i := m i / Real.sqrt (p ^ 2 - m i ^ 2)
  have htest := (h.mono hp.le).nonnegHeights a (fun i => div_nonneg (hm i) (Real.sqrt_nonneg _))
  have hmin : ∀ i, p * Real.sqrt (1 + a i ^ 2) - a i * m i = Real.sqrt (p ^ 2 - m i ^ 2) :=
    fun i => minimizing_height (hm i) (lt_of_le_of_lt (h.load_le i) hp)
  change p ≤ _
  simp only [← hmin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- The converse variational inequality follows from the two-dimensional Cauchy inequality. -/
theorem RadicalTest.heightTest {m : Fin 3 → ℝ} {L : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) : HeightTest m L := by
  intro a ha
  have hL := (hm 0).trans (h.1 0)
  have hterm (i) : a i * m i + Real.sqrt (L ^ 2 - m i ^ 2) ≤
      L * Real.sqrt (1 + a i ^ 2) := by
    let r := Real.sqrt (L ^ 2 - m i ^ 2)
    have hr : r ^ 2 = L ^ 2 - m i ^ 2 := Real.sq_sqrt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h.1 i)) (add_nonneg hL (hm i))])
    have hs : Real.sqrt (1 + a i ^ 2) ^ 2 = 1 + a i ^ 2 := Real.sq_sqrt (by positivity)
    change a i * m i + r ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg hL (Real.sqrt_nonneg _))
    calc
      (a i * m i + r) ^ 2 ≤ (a i * m i + r) ^ 2 + (a i * r - m i) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a i ^ 2 + 1) * (m i ^ 2 + r ^ 2) := by ring
      _ = _ := by rw [hr, mul_pow, hs]; ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith [h.2]

theorem heightTest_iff_radicalTest {m : Fin 3 → ℝ} {L : ℝ} (hm : ∀ i, 0 ≤ m i) :
    HeightTest m L ↔ RadicalTest m L := ⟨(·.radicalTest hm), (·.heightTest hm)⟩

/-- Replacing log asymptotic rank by the logarithm of a larger rank measure
preserves both inequalities. -/
theorem RadicalTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) (hLU : L ≤ U) : RadicalTest m U :=
  ((h.heightTest hm).mono hLU).radicalTest hm

/-- For three equal loads of size two the radical inequality gives the
superquadratic exponent constant. -/
theorem square_lower_bound {L : ℝ} (h : RadicalTest (fun _ => 2) L) :
    3 / Real.sqrt 2 ≤ L := by
  have hL : 2 ≤ L := h.1 0
  have hrad := h.2
  simp only [Fin.sum_univ_three] at hrad
  have hsq := Real.sq_sqrt (show 0 ≤ L ^ 2 - 2 ^ 2 by nlinarith [sq_nonneg (L - 2)])
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  rw [mul_pow, h2]
  nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (L ^ 2 - 2 ^ 2)] :
    -(3 * Real.sqrt (L ^ 2 - 2 ^ 2)) ≤ L) (by linarith : L ≤ 3 * Real.sqrt (L ^ 2 - 2 ^ 2))]

theorem loads_nonneg {w12 w23 w31 : ℝ} (h12 : 0 ≤ w12) (h23 : 0 ≤ w23)
    (h31 : 0 ≤ w31) (i : Fin 3) : 0 ≤ loads w12 w23 w31 i := by
  fin_cases i <;> dsimp [loads] <;> positivity

/-- The sum of the three wire weights always passes the radical test. -/
theorem radicalTest_of_totalWireLoad_le {w12 w23 w31 L : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) (htotal : w12 + w23 + w31 ≤ L) :
    RadicalTest (loads w12 w23 w31) L := by
  let m := loads w12 w23 w31
  have hbound (i : Fin 3) : m i ≤ L := by fin_cases i <;> dsimp [m, loads] <;> linarith
  have hterm (i : Fin 3) : L - m i ≤ Real.sqrt (L ^ 2 - m i ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have hprod : 0 ≤ m i * (L - m i) :=
      mul_nonneg (loads_nonneg h12 h23 h31 i) (sub_nonneg.mpr (hbound i))
    nlinarith
  refine ⟨hbound, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Fin.sum_univ_three] at hsum ⊢
  dsimp [m, loads] at hsum ⊢
  linarith

/-- At square order the log-rank bound is proportional to the base-two
logarithm of the order, including order one. -/
theorem square_log_lower_bound {b L : ℝ} (h : HeightTest (loads b b b) L) :
    3 / Real.sqrt 2 * b ≤ L := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt (1 + (2 * Real.sqrt 2) ^ 2) = 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    nlinarith
  have hh := h (fun _ => 2 * Real.sqrt 2) (fun _ => by positivity)
  simp only [Fin.sum_univ_three, loads, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hden] at hh
  change 2 * Real.sqrt 2 * (b + b) + 2 * Real.sqrt 2 * (b + b) +
    2 * Real.sqrt 2 * (b + b) ≤ L * (3 + 3 + 3 - 1) at hh
  have heq : 3 / Real.sqrt 2 = 3 * Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  rw [heq]
  linarith

/-- A square tensor with the finite height bound at rank measure r has
rank measure at least the stated power of its order. -/
theorem square_rpow_lower_bound {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (h : let b := Real.logb 2 n; HeightTest (loads b b b) (Real.logb 2 r)) :
    n ^ (3 / Real.sqrt 2) ≤ r := by
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hn _) hr).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn]
  exact square_log_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Elongated
section
/-! The exact threshold of the radical test for weights `(1,1,t)` (Section 6). -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

private theorem elongated_test_iff (t L : ℝ) :
    RadicalTest (loads 1 1 t) L ↔
      2 ≤ L ∧ 1 + t ≤ L ∧ L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) +
        2 * Real.sqrt (L ^ 2 - (1 + t) ^ 2) := by
  norm_num [RadicalTest, loads, Fin.forall_fin_succ, Fin.sum_univ_succ, add_comm t 1]
  constructor
  · rintro ⟨⟨hs, h₂, _⟩, h⟩
    exact ⟨h₂, hs, by linarith⟩
  · rintro ⟨h₂, hs, h⟩
    exact ⟨⟨hs, h₂, hs⟩, by linarith⟩

/-- The radical test at exponent two cuts off at exactly `√3 - 1`. -/
theorem radicalTest_loads_two_iff {t : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) 2 ↔ t ≤ Real.sqrt 3 - 1 := by
  rw [elongated_test_iff]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hsNonneg := Real.sqrt_nonneg 3
  norm_num
  constructor
  · rintro ⟨hle, h⟩
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by nlinarith)
    nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]
  · intro h
    have hslt : Real.sqrt 3 ≤ 2 := by nlinarith
    have hsq : (1 + t) ^ 2 ≤ 3 := by
      nlinarith [sq_le_sq' (show -Real.sqrt 3 ≤ 1 + t by linarith)
        (show 1 + t ≤ Real.sqrt 3 by linarith)]
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by linarith)
    exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]⟩

private theorem normalized_summand_strict {m L K : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hLK : L < K) :
    Real.sqrt (L ^ 2 - m ^ 2) / L < Real.sqrt (K ^ 2 - m ^ 2) / K := by
  have hL := hm.trans_le hmL
  have hK := hL.trans hLK
  have normalize (x : ℝ) (hx : 0 < x) :
      Real.sqrt (x ^ 2 - m ^ 2) / x = Real.sqrt (1 - (m / x) ^ 2) := by
    rw [show 1 - (m / x) ^ 2 = (x ^ 2 - m ^ 2) / x ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hx.le]
  rw [normalize L hL, normalize K hK]
  have hratio : m / K < m / L := div_lt_div_of_pos_left hm hL hLK
  have hmax : m / L ≤ 1 := (div_le_one hL).2 hmL
  have hnonneg : 0 ≤ m / K := by positivity
  apply Real.sqrt_lt_sqrt
  · nlinarith [sq_le_sq' (show -(1 : ℝ) ≤ m / L by linarith) hmax]
  · nlinarith [sq_lt_sq' (show -(m / L) < m / K by linarith) hratio]

/-- At and above `√3 - 1`, the closed-form expression in (6.2) is the least
real number admitted by the radical test. -/
theorem isLeast_radicalTest_elongated {t : ℝ} (ht : Real.sqrt 3 - 1 ≤ t) :
    IsLeast {L : ℝ | RadicalTest (loads 1 1 t) L}
      (t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) := by
  let s := 1 + t
  let u := Real.sqrt (s ^ 2 - 2)
  have hsq3 := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hroot : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs : Real.sqrt 3 ≤ s := by dsimp [s]; linarith
  have hs₀ : 0 < s := (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).trans_le hs
  have hs3 : 3 ≤ s ^ 2 := by nlinarith [sq_le_sq' (show -s ≤ Real.sqrt 3 by linarith) hs]
  have hu₂ : u ^ 2 = s ^ 2 - 2 := Real.sq_sqrt (by linarith)
  have hu : 1 ≤ u := by
    nlinarith only [hu₂, hs3, show 0 ≤ u from Real.sqrt_nonneg _]
  have hu₀ : 0 < u := by linarith
  have huv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu₀.ne'
  have hv₀ : 0 < u⁻¹ := inv_pos.mpr hu₀
  have hv : u⁻¹ ≤ u := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hv₀.le]
  let K := u + u⁻¹
  have hformula : t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) = K := by
    rw [show t ^ 2 + 2 * t - 1 = s ^ 2 - 2 by dsimp [s]; ring]
    change t * (t + 2) / u = u + u⁻¹
    apply (div_eq_iff hu₀.ne').mpr
    dsimp [s] at hu₂
    nlinarith only [hu₂, huv]
  rw [hformula]
  have hK₀ : 0 < K := add_pos hu₀ hv₀
  have hK₂ : K ^ 2 - 2 ^ 2 = (u - u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [huv]
  have hKs : K ^ 2 - s ^ 2 = (u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [hu₂, huv]
  have hKtwo : 2 ≤ K := le_of_sq_le_sq (by linarith only [hK₂, sq_nonneg (u - u⁻¹)]) hK₀.le
  have hsK : s ≤ K := le_of_sq_le_sq (by linarith only [hKs, sq_nonneg (u⁻¹)]) hK₀.le
  have h₁ : Real.sqrt (K ^ 2 - 2 ^ 2) = u - u⁻¹ := by
    rw [hK₂, Real.sqrt_sq (sub_nonneg.mpr hv)]
  have h₂ : Real.sqrt (K ^ 2 - s ^ 2) = u⁻¹ := by
    rw [hKs, Real.sqrt_sq hv₀.le]
  have heq : K = Real.sqrt (K ^ 2 - 2 ^ 2) + 2 * Real.sqrt (K ^ 2 - s ^ 2) := by
    rw [h₁, h₂]
    dsimp [K]
    ring
  constructor
  · exact (elongated_test_iff ..).2 ⟨hKtwo, hsK, heq.le⟩
  · intro L hL
    obtain ⟨hLtwo, hsL, hsum⟩ := (elongated_test_iff ..).1 hL
    change L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) + 2 * Real.sqrt (L ^ 2 - s ^ 2) at hsum
    by_contra! hLK
    have hL₀ : 0 < L := by linarith
    have hl := (le_div_iff₀ hL₀).2 (show 1 * L ≤ _ by simpa using hsum)
    have hk := (div_eq_iff hK₀.ne').2 (show _ = 1 * K by simpa using heq.symm)
    rw [add_div, mul_div_assoc] at hl hk
    linarith [normalized_summand_strict (by norm_num : (0 : ℝ) < 2) hLtwo hLK,
      normalized_summand_strict hs₀ hsL hLK]

/-- The complete solution of the radical inequality at elongated weights. -/
theorem radicalTest_elongated_iff {t L : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) L ↔
      (if t ≤ Real.sqrt 3 - 1 then 2 else t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) ≤ L := by
  have hm : ∀ i, 0 ≤ loads 1 1 t i := by
    intro i
    fin_cases i <;> simp [loads] <;> linarith
  split_ifs with hc
  · exact ⟨fun h => ((elongated_test_iff ..).1 h).1,
      fun h => ((radicalTest_loads_two_iff ht).2 hc).mono hm h⟩
  · have hmin := isLeast_radicalTest_elongated (le_of_lt (lt_of_not_ge hc))
    exact ⟨fun h => hmin.2 h, fun h => hmin.1.mono hm h⟩

/-- With an aspect at least one, the threshold strictly exceeds the largest flattening. -/
theorem flattening_lt_elongated_threshold {t : ℝ} (ht : 1 ≤ t) :
    1 + t < t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) := by
  have harg : 0 < t ^ 2 + 2 * t - 1 := by nlinarith [sq_nonneg t]
  apply (lt_div_iff₀ (Real.sqrt_pos.2 harg)).2
  have hs := Real.sq_sqrt harg.le
  have hsq : ((1 + t) * Real.sqrt (t ^ 2 + 2 * t - 1)) ^ 2 < (t * (t + 2)) ^ 2 := by
    rw [mul_pow, hs]
    ring_nf
    linarith
  nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t + 2 by linarith),
    mul_nonneg (show 0 ≤ 1 + t by linarith) (Real.sqrt_nonneg (t ^ 2 + 2 * t - 1))]

/-- The dual exponent attached to the arithmetic exponent at weights `(1,1,t)`. -/
def dualExponent (ω : ℝ → ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2}

/-- The rectangular radical test implies the upper bound for the dual exponent. -/
theorem dualExponent_le_of_radicalTest {ω : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, RadicalTest (loads 1 1 t) (ω t)) :
    dualExponent ω ≤ Real.sqrt 3 - 1 := by
  unfold dualExponent
  rcases Set.eq_empty_or_nonempty {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2} with hEmpty | hNonempty
  · rw [hEmpty, Real.sSup_empty]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_nonneg 3]
  · apply csSup_le hNonempty
    rintro t ⟨ht, hω⟩
    exact (radicalTest_loads_two_iff ht.1).1 (hω ▸ h t ht)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.Pascal
section
/-! # Pascal minors in the integral fermion pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

/-- The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices. -/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
