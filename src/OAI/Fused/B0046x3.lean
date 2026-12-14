-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import Mathlib.Probability.CDF
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- SOURCE OAI.LinearAlgebra.SpectralBooks.NormalTail
section
/-! # Standard normal upper tail -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set

section

/-- The standard normal upper-tail function. -/
noncomputable def normalTail (s : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Ioi s)

theorem normalTail_nonneg (s : ℝ) : 0 ≤ normalTail s := measureReal_nonneg

theorem normalTail_le_one (s : ℝ) : normalTail s ≤ 1 := measureReal_le_one

theorem normalTail_continuous : Continuous normalTail := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change Continuous (fun b : ℝ ↦ (gaussianReal 0 1).real (Ioi b))
  rw [continuous_iff_continuousAt]
  intro s
  have h : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (s - 1)) (gaussianReal 0 1) :=
    (integrable_const _).integrableOn
  simpa only [setIntegral_one_eq_measureReal] using
    (h.continuousOn_Ici_primitive_Ioi.continuousAt (Ici_mem_nhds (by linarith : s - 1 < s)))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.NormalHinge
section
/-! # A Gaussian first moment on a half-line

The explicit first moment evaluates the expected gain when a book tip
at height `a` exceeds a fixed spine support value `h`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open ProbabilityTheory MeasureTheory Filter Set Real
open scoped Topology

/-- The first moment of a standard normal restricted to a half-line is the
normal density at its endpoint. -/
theorem normal_truncated_first_moment (s : ℝ) :
    (∫ z in Ioi s, z ∂gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
  let b : ℝ := 1 / 2
  have hb : 0 < b := by norm_num [b]
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ -exp (-b * y ^ 2))
      (x * exp (-b * x ^ 2)) x := by
    convert! (((hasDerivAt_pow 2 x).const_mul (-b)).exp).neg using 1
    dsimp [b]
    ring
  have ht : Tendsto (fun y : ℝ ↦ -exp (-b * y ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).neg
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun x _ ↦ hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc
    _ = ∫ z, (Ioi s).indicator (fun z ↦ (√(2 * π))⁻¹ * (z * exp (-b * z ^ 2))) z := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Ioi s
      · simp [indicator_of_mem hz, gaussianPDFReal, smul_eq_mul, b, div_eq_mul_inv,
          mul_assoc, mul_comm, mul_left_comm]
      · simp [indicator_of_notMem hz]
    _ = (√(2 * π))⁻¹ * (∫ z in Ioi s, z * exp (-b * z ^ 2)) := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    _ = _ := by
      rw [hI]
      simp [b, div_eq_mul_inv, mul_comm]

/-- For positive height the expected positive part is a truncated first
moment minus the threshold times the upper-tail mass. -/
theorem normalHinge_integral (a h : ℝ) (ha : 0 < a) :
    (∫ z, max (a * z - h) 0 ∂gaussianReal 0 1) =
      a * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h / a) ^ 2 / 2) -
        h * normalTail (h / a) := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have hind : (fun z : ℝ ↦ max (a * z - h) 0) =
      (Ioi (h / a)).indicator (fun z ↦ a * z - h) := by
    funext z
    by_cases hz : z ∈ Ioi (h / a)
    · rw [indicator_of_mem hz, max_eq_left]
      exact sub_nonneg.mpr (by simpa [mul_comm] using ((div_lt_iff₀ ha).mp hz).le)
    · rw [indicator_of_notMem hz, max_eq_right]
      exact sub_nonpos.mpr (by simpa [mul_comm] using (le_div_iff₀ ha).mp (le_of_not_gt hz))
  rw [normalTail, hind, integral_indicator measurableSet_Ioi,
    integral_sub (hid.const_mul a).integrableOn (integrable_const h),
    integral_const_mul, normal_truncated_first_moment, setIntegral_const, smul_eq_mul]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianTest
section
/-! # Quantile consequences of the Gaussian rectangular bound

The normal tail is the real probability of an upper ray under the standard
normal measure. The quantile is the generalized inverse of its CDF.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

/-- The lower quantile `Φ⁻¹(p)` of the standard normal distribution. -/
def stdNormalQuantile (p : ℝ) : ℝ := sInf {x : ℝ | p ≤ cdf (gaussianReal 0 1) x}

theorem normalTail_eq_one_sub_cdf (x : ℝ) :
    normalTail x = 1 - cdf (gaussianReal 0 1) x := by
  rw [normalTail, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

theorem normalTail_zero : normalTail 0 = 1 / 2 := by
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hneg : μ.map (fun x : ℝ => -x) = μ := by simp [μ, gaussianReal_map_neg]
  have heq : μ.real (Ioi 0) = μ.real (Iio 0) := calc
    μ.real (Ioi 0) = (μ.map (fun x : ℝ => -x)).real (Ioi 0) := by rw [hneg]
    _ = μ.real (Iio 0) := by
      rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
      congr 1
      ext x
      simp
  have hleft : μ.real (Iio 0) = μ.real (Iic 0) := measureReal_congr Iio_ae_eq_Iic
  have hsum := measureReal_add_measureReal_compl (μ := μ) (s := Iic (0 : ℝ)) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at hsum
  change μ.real (Ioi 0) = 1 / 2
  linarith

/-- The finite Gaussian test, with the zero loads omitted as in the Gaussian corollary. -/
def GaussianBound (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < m i),
    normalTail (Real.sqrt (2 * Real.log (L / m i))) ≤ 1

theorem gaussianBound_smul_iff {m : Fin 3 → ℝ} {L c : ℝ} (hc : 0 < c) :
    GaussianBound (fun i => c * m i) (c * L) ↔ GaussianBound m L := by
  simp [GaussianBound, mul_div_mul_left _ _ hc.ne', mul_pos_iff_of_pos_left hc]

private theorem normalTail_antitone' : Antitone normalTail :=
  fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)

/-- Increasing the rank parameter weakens the Gaussian test. -/
theorem GaussianBound.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : GaussianBound m L)
    (hL : 0 ≤ L) (hLU : L ≤ U) : GaussianBound m U := by
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) h
  have hm := (Finset.mem_filter.mp hi).2
  apply normalTail_antitone'
  obtain rfl | hpos := hL.eq_or_lt
  · simp
  apply Real.sqrt_le_sqrt
  gcongr

/-- Decreasing a set of loads weakens the Gaussian test. In particular this
allows passage from rounded integer widths to the unrounded lower estimates. -/
theorem GaussianBound.lowerLoads {m n : Fin 3 → ℝ} {L : ℝ} (h : GaussianBound n L)
    (hL : 0 < L) (hmn : ∀ i, m i ≤ n i) : GaussianBound m L := by
  unfold GaussianBound at *
  simp only [Finset.sum_filter] at *
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  by_cases hi : 0 < m i
  · rw [ite_eq_left hi, ite_eq_left (hi.trans_le (hmn i))]
    apply normalTail_antitone'
    apply Real.sqrt_le_sqrt
    have hn := hi.trans_le (hmn i)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hL hn)
      (div_le_div_of_nonneg_left hL.le hi (hmn i))) (by norm_num)
  · rw [ite_eq_right hi]
    split
    · exact normalTail_nonneg _
    · rfl

/-- Fixed-load Gaussian bounds pass to limits of positive rank parameters. -/
theorem gaussianBound_of_tendsto {α : Type*} {f : Filter α} [f.NeBot]
    {m : Fin 3 → ℝ} {v : α → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hv : Filter.Tendsto v f (nhds L)) (h : ∀ᶠ t in f, GaussianBound m (v t)) :
    GaussianBound m L := by
  unfold GaussianBound at *
  apply le_of_tendsto _ h
  apply tendsto_finsetSum
  intro i hi
  have hm := (Finset.mem_filter.mp hi).2
  apply normalTail_continuous.continuousAt.tendsto.comp
  apply Filter.Tendsto.sqrt
  exact Filter.Tendsto.const_mul 2 ((hv.div_const (m i)).log (div_ne_zero hL hm.ne'))

/-- A positive load whose normal tail is at most `1 - p` gives a lower bound
on the ratio of the rank parameter to the load. -/
theorem exp_quantile_le_ratio {p m L : ℝ} (hp : 1 / 2 < p) (hm : 0 < m) (hmL : m ≤ L)
    (h : normalTail (Real.sqrt (2 * Real.log (L / m))) ≤ 1 - p) :
    Real.exp (stdNormalQuantile p ^ 2 / 2) ≤ L / m := by
  let z := Real.sqrt (2 * Real.log (L / m))
  let A := {x : ℝ | p ≤ cdf (gaussianReal 0 1) x}
  have hz : z ∈ A := by
    rw [normalTail_eq_one_sub_cdf] at h
    exact show p ≤ _ by linarith
  have hA : 0 ∈ lowerBounds A := by
    intro x hx
    by_contra! hxneg
    have hle := monotone_cdf (gaussianReal 0 1) hxneg.le
    have hhalf := normalTail_zero
    rw [normalTail_eq_one_sub_cdf] at hhalf
    exact (not_lt_of_ge (show p ≤ 1 / 2 by linarith [show p ≤ _ from hx])) hp
  have hq0 : 0 ≤ stdNormalQuantile p := le_csInf ⟨z, hz⟩ hA
  have hqz : stdNormalQuantile p ≤ z := csInf_le ⟨0, hA⟩ hz
  have hlog := Real.log_nonneg ((one_le_div hm).mpr hmL)
  have hzsq : z ^ 2 = 2 * Real.log (L / m) := Real.sq_sqrt (by positivity)
  calc
    _ ≤ Real.exp (Real.log (L / m)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_le_sq' (by linarith : -z ≤ stdNormalQuantile p) hqz]
    _ = L / m := Real.exp_log (div_pos (hm.trans_le hmL) hm)

/-- The Gaussian test at the three square loads gives the exponential square
constant in the characteristic-wise alternative. -/
theorem gaussian_square_lower_bound {L : ℝ} (hflat : 2 ≤ L)
    (h : GaussianBound (fun _ => 2) L) :
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ L := by
  simp [GaussianBound, -Real.sqrt_mul] at h
  have he := exp_quantile_le_ratio (p := 2 / 3) (by norm_num) (by norm_num) hflat (by linarith)
  linarith

/-- The two equal loads in a rectangular shape at exponent two give the
Gaussian bound on each admissible dual weight. -/
theorem gaussian_dual_weight_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : GaussianBound ![1 + t, 2, 1 + t] 2) :
    t ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 := by
  have hpos : 0 < 1 + t := by linarith
  simp [GaussianBound, -Real.sqrt_mul, Finset.sum_filter, Fin.sum_univ_three, hpos, normalTail_zero] at h
  have he := exp_quantile_le_ratio (p := 3 / 4) (by norm_num) hpos (by linarith : 1 + t ≤ 2)
    (by linarith)
  rw [le_div_iff₀ hpos] at he
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  linarith [(le_div_iff₀ (Real.exp_pos (stdNormalQuantile (3 / 4) ^ 2 / 2))).2
    (by linarith [mul_comm (1 + t) (Real.exp (stdNormalQuantile (3 / 4) ^ 2 / 2))] :
      (1+t) * Real.exp (stdNormalQuantile (3 / 4) ^ 2 / 2) ≤ 2)]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentEndpoints
section
/-!
# Independent height optimization at endpoint wire loads

In the proof of the Student bound, each interior load gives an attained
one-variable optimum. A zero load requires heights tending to zero. A load
equal to the log-rank can be decreased and recovered by continuity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- Optimize each positive height independently. Sites whose optimum is
attained only in the limit at zero use the same vanishing auxiliary height. -/
private theorem sum_le_of_height_choices {ι : Type*} [Fintype ι]
    {m gain : ι → ℝ} {cost : ℝ → ℝ} {C : ℝ}
    (hheight : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ C + ∑ i, cost (a i))
    (hzero : Tendsto cost (𝓝[>] 0) (𝓝 0))
    (hgainzero : ∀ i, m i = 0 → gain i = 0)
    (hgain : ∀ i, m i ≠ 0 → ∃ a > 0, gain i ≤ a * m i - cost a) :
    ∑ i, gain i ≤ C := by
  classical
  have aux (i : ι) : ∃ (a : ℝ → ℝ) (v : ℝ), gain i ≤ v ∧ (∀ t > 0, 0 < a t) ∧
      Tendsto (fun t ↦ a t * m i - cost (a t)) (𝓝[>] 0) (𝓝 v) := by
    by_cases hi : m i = 0
    · refine ⟨id, 0, (hgainzero i hi).le, fun t ht ↦ ht, ?_⟩
      simpa [hi] using hzero.neg
    · obtain ⟨a, ha, hva⟩ := hgain i hi
      exact ⟨fun _ ↦ a, _, hva, fun _ _ ↦ ha, tendsto_const_nhds⟩
  choose a v hv ha hlim using aux
  apply (Finset.sum_le_sum fun i _ ↦ hv i).trans
  apply le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hlim i)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Finset.sum_sub_distrib]
  linarith [hheight (fun i ↦ a i t) (fun i ↦ ha i t ht)]

/-- The independent height inequality and the interior one-variable optimum
imply the sum of tails bound for all loads between zero and the log-rank.
Only continuity of the tail as a function of load at the upper endpoint is used. -/
theorem student_bound_of_height {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {cost tailAtLoad : ℝ → ℝ} {C L : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hheight : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ C + ∑ i, cost (a i))
    (hzero : Tendsto cost (𝓝[>] 0) (𝓝 0))
    (hopt : ∀ x, 0 < x → x < L → ∃ a > 0, C * tailAtLoad x ≤ a * x - cost a)
    (hcont : ContinuousWithinAt tailAtLoad (Iio L) L) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i), tailAtLoad (m i) ≤ 1 := by
  classical
  let s := Finset.univ.filter (fun i ↦ 0 < m i)
  let load (x : ℝ) (i : ι) := if m i = L then x else m i
  have hlim (i : ι) : Tendsto (fun x ↦ tailAtLoad (load x i))
      (𝓝[<] L) (𝓝 (tailAtLoad (m i))) := by
    by_cases hi : m i = L
    · simpa [load, hi] using hcont.tendsto
    · simp [load, hi]
  apply le_of_tendsto (tendsto_finsetSum s fun i _ ↦ hlim i)
  filter_upwards [Ioo_mem_nhdsLT hL] with x hx
  have hle (i : ι) : load x i ≤ m i := by
    by_cases hi : m i = L <;> simp [load, hi, hx.2.le]
  have hlt (i : ι) : load x i < L := by
    by_cases hi : m i = L
    · simpa [load, hi] using hx.2
    · simpa [load, hi] using lt_of_le_of_ne (hmL i) hi
  have hpos (i : ι) : 0 < load x i ↔ 0 < m i := by
    by_cases hi : m i = L <;> simp [load, hi, hL, hx.1]
  have hnonneg (i : ι) : 0 ≤ load x i := by
    by_cases hi : m i = L <;> simp [load, hi, hx.1.le, hm i]
  let g i := if 0 < m i then C * tailAtLoad (load x i) else 0
  have hsum : ∑ i, g i ≤ C := by
    apply sum_le_of_height_choices (m := load x) (cost := cost) _ hzero
    · intro i hi
      have hn : ¬ 0 < m i := fun h ↦ (ne_of_gt ((hpos i).2 h)) hi
      simp [g, hn]
    · intro i hi
      have hp := lt_of_le_of_ne (hnonneg i) (Ne.symm hi)
      simpa [g, (hpos i).1 hp] using hopt _ hp (hlt i)
    · intro a ha
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (ha i).le).trans
        (hheight a ha)
  apply (mul_le_mul_iff_right₀ hC).mp
  simpa [g, s, Finset.mul_sum, Finset.sum_filter] using hsum

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentOptimizer
section
/-! # Choice of heights in the Student bound -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite height at which the coefficient of the linear term equals the load. -/
theorem exists_studentHeight {q : ℕ} (hq : 0 < q) {L m : ℝ} (hm : 0 < m)
    (hmL : m < L) :
    ∃ a : ℝ, 0 < a ∧ L * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2) = m ∧
      Real.sqrt ((q : ℝ) + 1) / a =
        Real.sqrt (((q : ℝ) + 1) * ((L / m) ^ (2 / (q : ℝ)) - 1)) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hratio : 1 < L / m := (one_lt_div hm).mpr hmL
  have hr : 0 < (L / m) ^ (2 / (q : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hratio (by positivity))
  refine ⟨(Real.sqrt _)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hr), ?_, ?_⟩
  · rw [inv_inv, Real.sq_sqrt hr.le, add_sub_cancel, ← Real.rpow_mul (by linarith : 0 ≤ L/m)]
    have hpow : (2 / (q : ℝ)) * (-(q : ℝ) / 2) = -1 := by field_simp
    rw [hpow, Real.rpow_neg_one]
    field_simp [(hm.trans hmL).ne']
  · rw [div_inv_eq_mul, Real.sqrt_mul (by positivity : 0 ≤ (q : ℝ) + 1)]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentThreshold
section
/-! # The limiting threshold in the Student bound

The squared threshold for a fixed positive wire load tends to twice the natural
logarithm of the ratio of the log-rank to the load, as the flat dimension grows.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

/-- The squared threshold in the Student tail bound tends to its Gaussian counterpart. -/
theorem tendsto_studentThreshold_sq {L m : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * ((L / m) ^ (2 / ((d : ℝ) - 1)) - 1))
      atTop (𝓝 (2 * Real.log (L / m))) := by
  have hden : Tendsto (fun d : ℕ ↦ (d : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hpos : 0 < L / m := div_pos (hm.trans_le hmL) hm
  have hderiv : HasDerivAt (fun x : ℝ ↦ (L / m) ^ (2 * x))
      (2 * Real.log (L / m)) 0 := by
    simpa [mul_comm] using
      (HasDerivAt.const_rpow hpos ((hasDerivAt_id (0 : ℝ)).const_mul 2))
  have hslope := hderiv.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp hden)
  have hfactor : Tendsto (fun d : ℕ ↦ 1 + ((d : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hden).const_add 1
  have h := hfactor.mul hslope
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with d hd
  have hd' : (d : ℝ) - 1 ≠ 0 := by exact_mod_cast (by omega : (d : ℤ) - 1 ≠ 0)
  simp only [Function.comp_apply, zero_add, inv_inv, mul_zero, Real.rpow_zero,
    smul_eq_mul, div_eq_mul_inv]
  field_simp
  ring

/-- Continuity of the square root gives convergence of the Student threshold itself. -/
theorem tendsto_studentThreshold {L m : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) * ((L / m) ^ (2 / ((d : ℝ) - 1)) - 1)))
      atTop (𝓝 (Real.sqrt (2 * Real.log (L / m)))) :=
  (tendsto_studentThreshold_sq hm hmL).sqrt

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProjectionGrowth
section
/-! # Transfer of a border-size exponent through polynomial padding

These are the numerical estimates in the projection to the universal polynomial
at the end of the characteristic-wise alternative. With padding `N ≥ A * n ^ b`,
a quadratic homogeneous-specialization overhead preserves every positive
exponent below `ε / b`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

/-- The source size chosen by inverting the real polynomial padding bound and rounding down. -/
noncomputable def paddingIndex {A b : ℝ} (N : ℕ) : ℕ := ⌊((N : ℝ) / A) ^ (1 / b)⌋₊

/-- The selected source sizes tend to infinity with the padded size. -/
theorem paddingIndex_tendsto {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    Tendsto (paddingIndex (A := A) (b := b)) atTop atTop := by
  unfold paddingIndex
  apply tendsto_nat_floor_atTop.comp
  exact (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hA)

/-- The selected source size fits the prescribed target size, including at zero. -/
theorem paddingIndex_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (N : ℕ) :
    A * (paddingIndex (A := A) (b := b) N : ℝ) ^ b ≤ N := by
  unfold paddingIndex
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  have hp := Real.rpow_le_rpow (by positivity) (Nat.floor_le (Real.rpow_nonneg hbase (1 / b))) hb.le
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hb.ne', Real.rpow_one] at hp
  exact (le_div_iff₀ hA).mp hp |>.trans_eq' (mul_comm _ _)

private theorem floor_scale_growth {A b ε ε' : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hε : 0 < ε) (hgap : ε' < ε / b) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ε' ≤ (⌊((N : ℝ) / A) ^ (1 / b)⌋₊ : ℝ) ^ ε := by
  let K := A ^ (ε / b) * (2 : ℝ) ^ ε
  have hK : 0 < K := by dsimp [K]; positivity
  have hg : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (ε / b - ε')) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun N : ℕ ↦ ((N : ℝ) / A) ^ (1 / b)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hA)
  filter_upwards [hg.eventually_ge_atTop (c * K), hx.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hlarge hxlarge hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  change c * K ≤ (N : ℝ) ^ (ε / b - ε') at hlarge
  rw [Real.rpow_sub hpos] at hlarge
  have hmain := (le_div_iff₀ (Real.rpow_pos_of_pos hpos ε')).mp hlarge
  calc
    c * (N : ℝ) ^ ε' ≤ (N : ℝ) ^ (ε / b) / K := by
      apply (le_div_iff₀ hK).mpr
      simpa [mul_right_comm] using hmain
    _ = (((N : ℝ) / A) ^ (1 / b) / 2) ^ ε := by
      rw [Real.div_rpow (Real.rpow_nonneg hbase _) (by norm_num), ← Real.rpow_mul hbase,
        show (1 / b) * ε = ε / b by ring, Real.div_rpow hpos.le hA.le]
      exact (div_div _ _ _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      have hf := Nat.sub_one_lt_floor (((N : ℝ) / A) ^ (1 / b))
      change 2 ≤ ((N : ℝ) / A) ^ (1 / b) at hxlarge
      linarith

private theorem eventually_poly_overhead_le {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) + 1) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
  have hT := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_rpow_exp_pos_mul_atTop (2 / r) (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hT
  have hbound := hsmall.bound (show 0 < (4 * C)⁻¹ by positivity)
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow : ((N : ℝ) ^ r) ^ (2 / r) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hr.ne', Real.rpow_two]
  change ‖((N : ℝ) ^ r) ^ (2 / r)‖ ≤ (4 * C)⁻¹ * ‖Real.exp (Real.log 2 * (N : ℝ) ^ r)‖ at hN
  rw [hpow, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hN
  have hmul : 4 * C * (N : ℝ) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
    calc
      _ ≤ (4 * C) * ((4 * C)⁻¹ * 2 ^ ((N : ℝ) ^ r)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by field_simp
  calc
    C * ((N : ℝ) + 1) ^ 2 ≤ C * ((N : ℝ) + N) ^ 2 := by gcongr
    _ = 4 * C * (N : ℝ) ^ 2 := by ring
    _ ≤ _ := hmul

/-- Absorb the quadratic cost of homogeneous specialization once the exponent
at the source size dominates the exponent sought at the padded size. -/
private theorem eventually_le_of_projected_bound {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {e s : ℕ → ℝ} (hlarge : ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ^ r ≤ e N)
    (hproj : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (e N) ≤ C * ((N : ℝ) + 1) ^ 2 * (1 + s N)) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ r) ≤ s N := by
  filter_upwards [eventually_poly_overhead_le hC hr, hlarge, hproj, eventually_ge_atTop 1] with
    N hpoly hlarge hproj hN1
  let a : ℝ := (N : ℝ) ^ r
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hN1) hr.le
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h2a : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha'.le
  have hcost : 0 < C * ((N : ℝ) + 1) ^ 2 := by positivity
  by_contra! hsmall
  have hlt : (2 : ℝ) ^ (e N) < 2 ^ (3 * a) := calc
    _ ≤ _ := hproj
    _ < C * ((N : ℝ) + 1) ^ 2 * (1 + 2 ^ a) := by gcongr
    _ ≤ 2 ^ a * (1 + 2 ^ a) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ 2 ^ a * ((2 : ℝ) * 2 ^ a) := by gcongr; linarith
    _ = (2 : ℝ) ^ (a + 1 + a) := by rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hle : (2 : ℝ) ^ (3 * a) ≤ 2 ^ (e N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change 4 * a ≤ e N at hlarge; linarith)
  exact (not_lt_of_ge hle) hlt

/-- The transfer only needs a projection from the one source size selected for each
target. Projections from every smaller source size may belong to different targets. -/
theorem borderSize_lower_of_indexed_padding {source target : ℕ → ℕ} {A b C ε ε' : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hC : 0 < C) (hε : 0 < ε)
    (hε' : 0 < ε') (hgap : ε' < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ source n)
    (hprojection : ∀ᶠ N : ℕ in atTop, (source (paddingIndex (A := A) (b := b) N) : ℝ) ≤
      C * ((N : ℝ) + 1) ^ 2 * (1 + (target N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ ε') ≤ target N := by
  apply eventually_le_of_projected_bound hC hε' (floor_scale_growth hA hb hε hgap 4)
  filter_upwards [(paddingIndex_tendsto hA hb).eventually hlower, hprojection] with N hN hp
  exact hN.trans hp

/-- A stretched exponential lower bound for the source degree-component border
size transfers to the target as soon as padding supplies the paper's quadratic
specialization inequality. The exponent may be any `0 < ε' < ε / b`. -/
theorem borderSize_lower_of_polynomial_padding {source target : ℕ → ℕ} {A b C ε ε' : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hC : 0 < C) (hε : 0 < ε)
    (hε' : 0 < ε') (hgap : ε' < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ source n)
    (hprojection : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, A * (n : ℝ) ^ b ≤ N →
      (source n : ℝ) ≤ C * ((N : ℝ) + 1) ^ 2 * (1 + (target N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ ε') ≤ target N := by
  apply borderSize_lower_of_indexed_padding hA hb hC hε hε' hgap hlower
  exact hprojection.mono fun N hp ↦ hp _ (paddingIndex_bound hA hb N)

end SpectralBooks
end LinearAlgebra
end OAI
end
