-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0070x0
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.Fused.B0034x0
import OAI.Fused.B0070x4
import OAI.Fused.B0061x2
import OAI.Computability.BorderVNP.CoverHeckeCoverDegree
import OAI.Fused.B0084x4
import OAI.Computability.BorderVNP.CoverProductSamples
import OAI.Computability.BorderVNP.CoverDeckTower
import OAI.Fused.B0026
import OAI.Fused.B0076x4
import OAI.Computability.BorderVNP.TeamRecords
import OAI.Fused.B0006
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange
import OAI.Fused.B0084x2
import OAI.Fused.B0060x3
import Mathlib.RingTheory.Valuation.ValuationSubring

-- SOURCE OAI.Computability.BorderVNP.CrossingFusionEnergy
section
/-!
# The least energy budget of a fresh wire

Section 4.2 chooses the first positive `H` with `Q(H) > 2H · 2^m`.
Taking logarithms at this budget and at its predecessor gives the exact
leading constant even though the least budget need not be a smooth function.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter VPVNP.Crossing
open scoped Topology

/-- The manuscript's count uses half-integral energies. -/
abbrev stateCountAt (H : ℕ) : ℕ := cutoffCount (2*H)

/-- Growth constant in the manuscript's original, undoubled energy units. -/
noncomputable def countExponent : ℝ := stateExponent * Real.sqrt 2

/-- Equation (4.1), in base two and the original energy units. -/
theorem stateCountAt_limit :
    Tendsto (fun H : ℕ => Real.logb 2 (stateCountAt H) / Real.sqrt H)
      atTop (𝓝 countExponent) := by
  have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
  apply ((cutoffCount_limit.comp hh).mul_const (Real.sqrt 2)).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold stateCountAt
  field_simp

/-- The constant in the state-count asymptotic is strictly positive. -/
theorem countExponent_pos : 0 < countExponent := mul_pos stateExponent_pos (by positivity)

private theorem logb_over_sqrt :
    Tendsto (fun n : ℕ => Real.logb 2 n / Real.sqrt n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.logb, Real.sqrt_eq_rpow]
  ring

private noncomputable def netBits (H : ℕ) : ℝ :=
  Real.logb 2 (stateCountAt H) - Real.logb 2 (2*(H:ℝ))

private theorem netBits_rate :
    Tendsto (fun H : ℕ => netBits H / Real.sqrt H) atTop (𝓝 countExponent) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := stateCountAt_limit.sub (hinv.add logb_over_sqrt)
  simp only [zero_add, sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
  have hpos : (H:ℝ) ≠ 0 := by positivity
  simp only [netBits, Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) hpos, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),
    sub_div, add_div]

private theorem log_cost (H m : ℕ) (hH : 0 < H) :
    Real.logb 2 ((2*H*2^m : ℕ) : ℝ) = Real.logb 2 (2*(H:ℝ)) + m := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem budget_iff (H m : ℕ) (hH : 0 < H) :
    2*H*2^m < stateCountAt H ↔ (m:ℝ) < netBits H := by
  rw [netBits, lt_sub_iff_add_lt, add_comm, ← log_cost H m hH]
  have h₁ : (0:ℝ) < ((2*H*2^m:ℕ):ℝ) := by positivity
  have h₂ : (0:ℝ) < (stateCountAt H:ℝ) := by exact_mod_cast cutoffCount_pos _
  constructor
  · intro h
    exact Real.logb_lt_logb (by norm_num) h₁ (by exact_mod_cast h)
  · intro h
    by_contra! h'
    exact h.not_ge (Real.logb_le_logb_of_le (by norm_num) h₂ (by exact_mod_cast h'))

private theorem exists_budget (m : ℕ) :
    ∃ H : ℕ, 0 < H ∧ 2*H*2^m < stateCountAt H := by
  have lim := netBits_rate.pos_mul_atTop countExponent_pos
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨H,hH,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually_gt_atTop (m:ℝ))).exists
  have hs : Real.sqrt (H:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hH)).ne'
  exact ⟨H,hH,(budget_iff H m hH).2 (by simpa only [div_mul_cancel₀ _ hs, Function.comp_apply] using h)⟩

/-- Least positive energy cutoff allowing a fresh `m`-bit wire to cross. -/
noncomputable def leastEnergy (m : ℕ) : ℕ := Nat.find (exists_budget m)

/-- The selected cutoff admits the integral crossing at every incoming energy. -/
theorem leastEnergy_spec (m : ℕ) :
    0 < leastEnergy m ∧ 2 * leastEnergy m * 2^m < stateCountAt (leastEnergy m) :=
  Nat.find_spec (exists_budget m)

private theorem count_mono : Monotone stateCountAt := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.range_mono
    omega
  · intros
    positivity

/-- The least budget diverges with the number of bits in the wire. -/
theorem leastEnergy_atTop : Tendsto leastEnergy atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (stateCountAt b)] with m hm
  by_contra! h
  obtain ⟨hp, hc⟩ := leastEnergy_spec m
  have h1 := count_mono h.le
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 : 2^m ≤ 2 * leastEnergy m * 2^m := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Adjacent budgets sandwich the wire bits between two copies of the same
state-count asymptotic. Equivalently `H ∼ (m / c)^2`. -/
theorem leastEnergy_sqrt_rate :
    Tendsto (fun m : ℕ => Real.sqrt (leastEnergy m) / m) atTop (𝓝 countExponent⁻¹) := by
  have predTop := (tendsto_sub_atTop_nat 1).comp leastEnergy_atTop
  have hre : Tendsto (fun m : ℕ => (1:ℝ) / (leastEnergy m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop)
  have hratio : Tendsto (fun m : ℕ =>
      Real.sqrt ((leastEnergy m - 1 : ℕ):ℝ) / Real.sqrt (leastEnergy m)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hre
    simp only [sub_zero] at h
    have hs := h.sqrt
    rw [Real.sqrt_one] at hs
    apply hs.congr fun n => ?_
    have hn := (leastEnergy_spec n).1
    rw [← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub hn, Nat.cast_one]
    congr 1
    have hn' : (leastEnergy n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hu := netBits_rate.comp leastEnergy_atTop
  have hl := (netBits_rate.comp predTop).mul hratio
  rw [mul_one] at hl
  have sandwich : Tendsto (fun m : ℕ => m / Real.sqrt (leastEnergy m)) atTop (𝓝 countExponent) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [leastEnergy_atTop.eventually_ge_atTop 2] with m hm
      have hn : 0 < leastEnergy m - 1 := by omega
      have no := Nat.find_min (exists_budget m) (show leastEnergy m - 1 < leastEnergy m by omega)
      have hle : netBits (leastEnergy m - 1) ≤ m :=
        le_of_not_gt (fun h => no ⟨hn, (budget_iff _ _ hn).2 h⟩)
      simp only [Function.comp_apply]
      have hden := (Real.sqrt_pos.mpr (show (0:ℝ) < ((leastEnergy m - 1:ℕ):ℝ) by exact_mod_cast hn)).ne'
      rw [div_mul_div_cancel₀ hden]
      exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
    · filter_upwards with m
      obtain ⟨hp,hc⟩ := leastEnergy_spec m
      exact div_le_div_of_nonneg_right ((budget_iff _ _ hp).1 hc).le (Real.sqrt_nonneg _)
  simpa only [inv_div] using sandwich.inv₀ countExponent_pos.ne'

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionRate
section
/-!
# The width of the fused cut

The ceiling in the number of base-`2^m` ports accounts for the entire cut,
including the sequence of mode labels and the occupation state at energy
`D H`. The proof bounds the mode overhead while allowing the number of
directions to grow with the wire width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- Number of base-`2^m` ports used for the padded cut index on PDF page 12. -/
noncomputable def bridgePorts (m d : ℕ) : ℕ :=
  ⌈((d : ℝ) * Real.logb 2 (2 * (leastEnergy m : ℝ)) +
    Real.logb 2 (stateCountAt (d * leastEnergy m))) / m⌉₊

private theorem mode_overhead :
    Tendsto (fun m : ℕ => Real.logb 2 (2 * (leastEnergy m:ℝ)) / Real.sqrt m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (leastEnergy m:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop
  have hp := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp ht
  have hpl := hp.div_const (Real.log 2)
  rw [zero_div] at hpl
  have hroot (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  have hu : Tendsto (fun m : ℕ => 1 / Real.sqrt (Real.sqrt (leastEnergy m))) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ht))
  have hv := leastEnergy_sqrt_rate.sqrt
  have hz := (hu.add hpl).mul hv
  simp only [zero_add, zero_mul] at hz
  apply hz.congr fun m => ?_
  have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
  have hhs : Real.sqrt (Real.sqrt (leastEnergy m:ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH)).ne'
  simp only [Function.comp_apply, Real.sqrt_div (Real.sqrt_nonneg _),
    Real.logb, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hH.ne']
  rw [← hroot _ hH.le]
  field_simp

/-- The encoded cut has asymptotically one square root of the direction
count in ports. This also allows any diverging number of directions
eventually bounded by the bit width. -/
theorem bridgePorts_limit {D : ℕ → ℕ} (hD : Tendsto D atTop atTop)
    (hsub : ∀ᶠ m : ℕ in atTop, D m ≤ m) :
    Tendsto (fun m : ℕ => (bridgePorts m (D m) : ℝ) / Real.sqrt (D m)) atTop (𝓝 1) := by
  have hprod := hD.atTop_mul_atTop leastEnergy_atTop
  have hcount := (stateCountAt_limit.comp hprod).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hcount
  have hstate : Tendsto (fun m : ℕ =>
      Real.logb 2 (stateCountAt (D m * leastEnergy m)) / m / Real.sqrt (D m)) atTop (𝓝 1) := by
    apply hcount.congr'
    filter_upwards [hD.eventually_gt_atTop 0] with m hd
    have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
    have hs := (Real.sqrt_pos.mpr hH).ne'
    simp only [Function.comp_apply, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hmode : Tendsto (fun m : ℕ =>
      D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) / m / Real.sqrt (D m)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ mode_overhead
    · filter_upwards with m
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      positivity [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1]
    · filter_upwards [hsub, hD.eventually_gt_atTop 0] with m hm hd
      have hd' : 0 < (D m : ℝ) := by exact_mod_cast hd
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (hd.trans_le hm)
      have hle := Real.sqrt_le_sqrt (show (D m:ℝ) ≤ m by exact_mod_cast hm)
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1
      have hs := Real.sqrt_pos.mpr hd'
      have hmpos := Real.sqrt_pos.mpr hm'
      rw [div_le_div_iff₀ hs hmpos, div_mul_eq_mul_div, div_le_iff₀ hm']
      have h := mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hs.le hmpos.le) hl)
      nlinarith only [h,
        Real.sq_sqrt hd'.le, Real.sq_sqrt hm'.le,
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt m)
          (Real.sq_sqrt hd'.le),
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt (D m))
          (Real.sq_sqrt hm'.le)]
  let raw (m : ℕ) := (D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) +
    Real.logb 2 (stateCountAt (D m * leastEnergy m))) / m
  have hraw : Tendsto (fun m => raw m / Real.sqrt (D m)) atTop (𝓝 1) := by
    simpa only [raw, add_div, zero_add] using hmode.add hstate
  have hinv : Tendsto (fun m : ℕ => 1 / Real.sqrt (D m)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hD))
  have hupper := hraw.add hinv
  rw [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hraw hupper
  · filter_upwards with m
    exact div_le_div_of_nonneg_right (Nat.le_ceil (raw m)) (Real.sqrt_nonneg _)
  · filter_upwards [hraw.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with m hm
    change _ ≤ raw m / _ + 1 / _
    rw [← add_div]
    have hp : 0 ≤ raw m := by
      by_contra! h
      exact hm.not_ge (div_nonpos_of_nonpos_of_nonneg h.le (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hp).le (Real.sqrt_nonneg _)

/-- The fused cut at `D = ⌊c₀ √m⌋` meets the numerical hypothesis used to
move a junction in §4.4. -/
theorem bridgePorts_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, (bridgePorts m (directions c₀ m):ℝ) ≤
      21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  filter_upwards [(bridgePorts_limit hd hm).eventually_lt_const (by norm_num : (1:ℝ) < 21/20),
    hd.eventually_gt_atTop 0] with m h hpos
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hpos))).mp h).le

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingInputFit
section
/-!
# Fitting signed crossing programs into the universal clocked input

The query interpreter accepts a literal program prefix, fixed padding and payload at
every length above its resource estimate. A polynomial bound in the alphabet
cardinality `q=2^m` therefore permits one positive constant `c₁` in `m=⌊c₁ log₂ n⌋`,
uniformly over the choice of side and its coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- The bit width grows without bound along the selected input lengths. -/
theorem tendsto_width {c : ℝ} (hc : 0 < c) : Tendsto (width c) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc)

/-- The full table of initial wire labels can be stored using only polynomially
many entries in the fresh wire alphabet. Final occupation states use the rank circuit
instead, since their energy is the much larger `D H`. -/
theorem eventually_initial_table_le :
    ∀ᶠ m : ℕ in atTop, stateCountAt (leastEnergy m) ≤ (2^m)^2 ∧ 2 * leastEnergy m ≤ 2^m := by
  have hlim := (stateCountAt_limit.comp leastEnergy_atTop).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hlim
  filter_upwards [hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    eventually_gt_atTop (0 : ℕ)] with m h hm
  have hs : Real.sqrt (leastEnergy m) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (leastEnergy_spec m).1)).ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he : Real.logb 2 (stateCountAt (leastEnergy m)) / m < 2 := by
    simpa only [Function.comp_apply, div_mul_div_cancel₀ hs] using h
  have hq : (0 : ℝ) < stateCountAt (leastEnergy m) := by exact_mod_cast VPVNP.Crossing.cutoffCount_pos _
  have hl := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hq).mp
    ((div_lt_iff₀ hm').mp he).le
  have hb : stateCountAt (leastEnergy m) ≤ (2^m)^2 := by
    rw [mul_comm (2 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      pow_mul] at hl
    exact_mod_cast hl
  refine ⟨hb, ?_⟩
  have hc := (leastEnergy_spec m).2.trans_le hb
  rw [pow_two] at hc
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right hc)

/-- An eventual exponential bound on input bits as a function of the width can be
paid at the single source length `n`, with a constant fixed before `n`. -/
theorem fits_source_length {bits : ℕ → ℕ} {a : ℕ}
    (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ 2^(a*m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  let c : ℝ := 1 / (a+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) a]
  refine ⟨c, hc, hc1, ?_⟩
  filter_upwards [(tendsto_width hc).eventually hbits, eventually_ge_atTop (1 : ℕ)] with n h hn
  apply h.trans
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.logb 2 n
  have hx : 0 ≤ x := Real.logb_nonneg (by norm_num) hn'
  have hm : (width c n : ℝ) ≤ c*x := Nat.floor_le (mul_nonneg hc.le hx)
  have ha : (a : ℝ) * c ≤ 1 := by
    dsimp [c]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hcap : (a : ℝ) * width c n ≤ x := by
    calc
      _ ≤ a * (c*x) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg a)
      _ ≤ 1*x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hx
      _ = _ := one_mul _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcap
  change (2 : ℝ)^((a : ℝ) * width c n) ≤ 2^(Real.logb 2 n) at hpow
  rw [Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hn'),
    ← Nat.cast_mul, Real.rpow_natCast] at hpow
  exact_mod_cast hpow

/-- A polynomial bound on the prefix and free bits in `q` gives the uniform choice of
`c₁` required on PDF page 12. This applies to any uniform upper bound for the side programs. -/
theorem fits_source_length_of_polynomial {f bits : ℕ → ℕ}
    (hf : VPVNP.PolynomiallyBounded f) (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ f (2^m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  obtain ⟨A,d,N,h⟩ := hf
  apply fits_source_length (a := d+1)
  filter_upwards [hbits, eventually_ge_atTop (max A N)] with m hm hmax
  have hpower : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have hA : A ≤ 2^m := ((le_max_left ..).trans hmax).trans hpower
  have hN : N ≤ 2^m := ((le_max_right ..).trans hmax).trans hpower
  calc
    _ ≤ A * (2^m)^d := hm.trans (h _ hN)
    _ ≤ 2^m * (2^m)^d := Nat.mul_le_mul_right _ hA
    _ = _ := by rw [← pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm d m, pow_add, Nat.mul_comm]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingBalancedLayouts
section
/-!
# The finite collection of layouts for the border identity

An index specifies an orientation of the antipodal pairs and a balanced
group cut. The geometry is chosen once for each index and is independent
of the table entries at the approximating points.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Group cuts for which both sides contain between one third and two thirds of the groups. -/
def balancedCuts (D p : ℕ) : Finset (Finset (Fin D ⊕ Fin p)) :=
  Finset.univ.filter fun I ↦ D + p ≤ 3 * I.card ∧ 3 * I.card ≤ 2 * (D + p)

/-- Number of layouts after choosing the crossing orientations and balanced cut. -/
abbrev LayoutIndex (D p : ℕ) := (Fin D → Bool) × ↥(balancedCuts D p)

/-- There are at most `2^(D+ℓ)` networks in the sum, where `ℓ=D+p`. -/
theorem card_layoutIndex_le (D p : ℕ) : Fintype.card (LayoutIndex D p) ≤ 2 ^ (D + (D + p)) := by
  have h : (balancedCuts D p).card ≤ 2 ^ (D + p) := by
    simpa [Fintype.card_sum] using (balancedCuts D p).card_le_univ
  simp only [LayoutIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, pow_add 2 D (D + p)]
  exact Nat.mul_le_mul_left _ h

/-- When there are at least two groups a cut of half their number is balanced. -/
theorem card_layoutIndex_pos (h : 2 ≤ D + p) : 0 < Fintype.card (LayoutIndex D p) := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin D ⊕ Fin p))) (n := (D + p)/2)
    (by simp [Fintype.card_sum]; omega)
  have hs : S ∈ balancedCuts D p := by simp [balancedCuts, hS]; omega
  exact Fintype.card_pos_iff.mpr ⟨(fun _ ↦ false, ⟨S, hs⟩)⟩

/-- Geometry data for each network of a fixed fused crossing. -/
structure BalancedPlacements (D p : ℕ) where
  /-- Which of the two cut factors is displaced. -/
  moved : LayoutIndex D p → Bool
  /-- Junction positions in the same Euclidean coordinate system as the external ports. -/
  point : LayoutIndex D p → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ i, ‖point i‖ ≤ 1

/-- Assemble the previously chosen network at an index. -/
noncomputable def BalancedPlacements.net (g : BalancedPlacements D p) (m R : ℕ)
    (i : LayoutIndex D p) : Network D (Fin D × Bool) (fun _ ↦ m) :=
  junctionNetwork m R i.1 i.2.val (g.moved i) (g.point i) (g.in_ball i)

/-- Geometry exists simultaneously for all terms, using the same width bound. -/
theorem exists_balancedPlacements {m R : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D)) :
    ∃ g : BalancedPlacements D p, ∀ i, (g.net m R i).cost ≤ 2 * D * m - m/500 := by
  have h (i : LayoutIndex D p) := exists_junctionNetwork_saving i.1 i.2.val hD hp
    (Finset.mem_filter.mp i.2.property).2.1 (Finset.mem_filter.mp i.2.property).2.2 hlarge hrank
  choose moved z hz hc using h
  exact ⟨⟨moved, z, hz⟩, hc⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCoverArea
section
/-!
# Exact covering degree by normalized Haar area

Counting the tiles in a fundamental domain gives the relative index.
Translating such a domain gives a domain for the conjugated subgroup,
with exactly the same Haar volume. The central quotient preserves the
index because every positive-level lattice injects into the projective group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Hecke MeasureTheory Set Finset
open scoped ENNReal Pointwise

private theorem index_eq_card_cosets {G : Type*} [Group G] (S : Subgroup G)
    [Fintype (Cosets S)] : S.index = Fintype.card (Cosets S) :=
  (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm).trans
    Nat.card_eq_fintype_card

private theorem area_expanded {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (S : Subgroup Γ) [Fintype (Cosets S)] (μ : Measure G)
    [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (hμ : μ D = 1) :
    μ (expandedTile Γ S D) = S.index := by
  rw [expandedTile, measure_iUnion (disjoint_expandedTile Γ S hd)
    (fun i : Cosets S => hD.const_smul (i.out : G)), tsum_fintype]
  simp [measure_smul, hμ, index_eq_card_cosets]

private theorem equal_index_by_area {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) [Countable Γ] (S T : Subgroup Γ) [Fintype (Cosets S)] [Fintype (Cosets T)]
    (z : G) (e : S ≃* T) (he : ∀ b : S, (((e b : T) : Γ) : G) = z * ((b : Γ) : G) * z⁻¹)
    (μ : Measure G) [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hμ : μ D = 1) : S.index = T.index := by
  let E := expandedTile Γ S D
  have hzt : IsFundamentalDomain T (z • E) μ := by
    apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ S hD).const_smul z).nullMeasurableSet
    intro x
    obtain ⟨b,hb,hu⟩ := exact_expandedTile Γ S hd (z⁻¹*x)
    have heq (a : S) : e a • x ∈ z • E ↔ ((a : Γ) : G) * (z⁻¹*x) ∈ E := by
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      change z⁻¹ * ((((e a : T) : Γ) : G)*x) ∈ E ↔ _
      rw [he]; simp [mul_assoc]
    refine ⟨e b,(heq b).mpr hb,?_⟩
    intro t ht
    obtain ⟨t,rfl⟩ := e.surjective t
    exact congrArg e (hu t ((heq t).mp ht))
  have h := hzt.measure_eq (fundamental_expandedTile Γ T hD hd μ)
  rw [measure_smul,area_expanded Γ S μ hD hd hμ,area_expanded Γ T μ hD hd hμ] at h
  exact_mod_cast h

/-- The degree of the moved lattice is the exact tile-count ratio, hence equals
`(7³)^(2a)` at every stable depth. -/
theorem movedLattice_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) = (7^3)^(2*a) := by
  let l := d+2
  let Γ := lattice l
  let A := lattice (l+2*a)
  let B := movedLattice g (l+2*a)
  have ha : A ≤ Γ := by
    rintro _ ⟨v,rfl⟩
    have hn : gamma (l+2*a) ≤ gamma l := by
      have h (k : ℕ) : gamma (l+k) ≤ gamma l := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (gamma_next _).trans ih
      exact h _
    exact ⟨⟨v.val, hn v.property⟩, rfl⟩
  have hb : B ≤ Γ := (movedLattice_bounds hg l).2
  let S := A.subgroupOf Γ
  let T := B.subgroupOf Γ
  have hfin (L : Subgroup Γ) (hL : L.index ≠ 0) : Fintype (Cosets L) := by
    have : Finite (Γ ⧸ L) := Nat.finite_of_card_ne_zero hL
    exact Fintype.ofFinite (Γ ⧸ L) |>.ofEquiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  let : Fintype (Cosets S) := hfin S (by change A.relIndex Γ ≠ 0; rw [lattice_index]; positivity)
  let : Fintype (Cosets T) := hfin T (movedLattice_index_bounds hg d).1.ne'
  let e : S ≃* T := ((Subgroup.subgroupOfEquivOfLe ha).trans ((MulAut.conj g).subgroupMap A)).trans
    (Subgroup.subgroupOfEquivOfLe hb).symm
  obtain ⟨μ,D,hμ,hD,hd,hm,_⟩ := exists_normalized_frameHaar l
  have he := equal_index_by_area Γ S T g e (fun _ => rfl) μ hD hd hm
  exact he.symm.trans (lattice_index d (2*a))

/-- Passing to the projective frame group keeps the exact degree of the covering. -/
theorem projective_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    ((movedLattice g (d+2+2*a)).map project).relIndex ((lattice (d+2)).map project) =
      (7^3)^(2*a) := by
  let B := lattice (d+2)
  let A := movedLattice g (d+2+2*a)
  have hAB : A ≤ B := (movedLattice_bounds hg (d+2)).2
  have he : (A.map project).subgroupOf (B.map project) =
      (A.subgroupOf B).map (project.subgroupMap B) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y,hAB hy⟩,hy,Subtype.ext h⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  have hi : Function.Injective (project.subgroupMap B) := by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ e
    apply Subtype.ext
    exact congrArg (gammaSL (d+2)) ((gammaPSL_injective (d+1)) (congrArg Subtype.val e))
  change ((A.map project).subgroupOf (B.map project)).index = _
  rw [he]
  exact (Subgroup.index_map_of_bijective ⟨hi,project.subgroupMap_surjective B⟩ _).trans
    (movedLattice_index_eq hg d)

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverProductSamplesDeck
section
/-!
# Rational pack samples with uniform permutation and post-translation of deck labels

A pack chooses its speed permutation, one motion word per surface factor, and one deck
translation per factor. The pre-translation deck address can depend on the permutation and
on every word. Uniform post-translation still makes the resulting address uniform
conditionally on these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset Set MeasureTheory BorderVNP.Cover
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- A finite sample for the whole pack, with the speed permutation and all deck translations. -/
abbrev PackSample (I : Type*) (d n : ℕ) := Equiv.Perm I × ProductSample Γ z I n × (I → Deck d)

/-- Exact weight of one pack sample. Deck labels are independent and uniform on the product. -/
noncomputable def packWeight {d n : ℕ} (s : PackSample Γ z I d n) : ℚ :=
  ((Fintype.card (Equiv.Perm I) : ℚ) * Fintype.card (I → Deck d))⁻¹ * productWeight Γ z n s.2.1

/-- Every sample has strictly positive rational weight. -/
theorem packWeight_pos {d n : ℕ} (s : PackSample Γ z I d n) : 0 < packWeight Γ z s := by
  unfold packWeight
  exact mul_pos (by positivity) (productWeight_pos Γ z n _)

/-- The pack probabilities, including the permutation and deck choices, sum to one in ℚ. -/
theorem sum_packWeight (d n : ℕ) : ∑ s : PackSample Γ z I d n, packWeight Γ z s = 1 := by
  have hd : (Fintype.card (I → Deck d) : ℚ) ≠ 0 := by positivity
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  simp only [packWeight, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← Finset.mul_sum, sum_productWeight, mul_one]
  field_simp

/-- A left post-translation, coordinate by coordinate, of any pre-existing deck address. -/
def shiftedAddress {d : ℕ} (h a : I → Deck d) : I → Deck d := h * a

/-- Conditional on all frame motions, summing over deck labels erases dependence on the old
address. It is the finite right-multiplication permutation of the product deck group. -/
theorem sum_shiftedAddress {d : ℕ} {R : Type*} [AddCommMonoid R] (a : I → Deck d)
    (test : (I → Deck d) → R) : ∑ h, test (shiftedAddress h a) = ∑ h, test h :=
  Equiv.sum_comp (Equiv.mulRight a) test

variable [MeasurableSpace (Cosets Γ)]

/-- The exact event mean of the actual finite pack samples. The expected value is the uniform
average of the true frame event probabilities over permutations and destination addresses.
The address before translation may depend arbitrarily on the selected words. -/
theorem pack_event_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d)
    (B : Equiv.Perm I → (I → Deck d) → Set (I → Cosets Γ)) (hB : ∀ π h, MeasurableSet (B π h)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (B s.1 (shiftedAddress s.2.2 (a s.1 s.2.1))).indicator 1 (productPoint Γ z n (x s.1) s.2.1)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, ∑ h, (productLaw Γ z n (x π)).toMeasure.real (B π h) := by
  simp only [packWeight, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Fintype.sum_prod_type,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hr (w : ProductSample Γ z I n) :
      (∑ h, (B π (shiftedAddress h (a π w))).indicator (1 : (I → Cosets Γ) → ℝ)
        (productPoint Γ z n (x π) w)) =
      ∑ h, (B π h).indicator 1 (productPoint Γ z n (x π) w) :=
    sum_shiftedAddress (a π w) (fun h => (B π h).indicator 1 (productPoint Γ z n (x π) w))
  simp_rw [hr]
  simp_rw [productLaw_real Γ z n (x π) _ (hB π _)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- For an individual destination address the expected indicator count is the corresponding
frame bin probability, averaged over permutations and divided by the number of product tiles. -/
theorem pack_single_address_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (h₀ : I → Deck d)
    (B : Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ π, MeasurableSet (B π)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (if shiftedAddress s.2.2 (a s.1 s.2.1) = h₀ then
        (B s.1).indicator 1 (productPoint Γ z n (x s.1) s.2.1) else 0)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, (productLaw Γ z n (x π)).toMeasure.real (B π) := by
  let E (π : Equiv.Perm I) (h : I → Deck d) := if h = h₀ then B π else ∅
  have he π h : MeasurableSet (E π h) := by by_cases hh : h = h₀ <;> simp [E,hh,hB]
  have hb π h y : (E π h).indicator (1 : (I → Cosets Γ) → ℝ) y =
      if h = h₀ then (B π).indicator 1 y else 0 := by by_cases hh : h = h₀ <;> simp [E,hh]
  have hsum π : (∑ h, (productLaw Γ z n (x π)).toMeasure.real (E π h)) =
      (productLaw Γ z n (x π)).toMeasure.real (B π) := by
    rw [Finset.sum_eq_single h₀]
    · simp [E]
    · intro h _ hn; simp [E,hn]
    · simp
  simpa only [hb, hsum] using pack_event_mean Γ z x a E he

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverProductSamplesCount
section
/-!
# Counts of the actual wires in one moved pack

All wires in a given pack use one common permutation, one tuple of motion words and one
tuple of deck post-translations. Linearity of expectation identifies the exact rational
mean of these integer counts with a sum of frame bin probabilities, without requiring
independence between wires of the pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W : Type*} [Group G] (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [Fintype I] [MeasurableSpace (Cosets Γ)] {d n : ℕ}

/-- Count wires of a pack arriving in the given tile and the indicated frame event. -/
noncomputable def packBinCount (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) : ℕ :=
  (wire.filter fun e => shiftedAddress s.2.2 (a e s.1 s.2.1) = tile ∧
    productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1).card

omit [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)] in
/-- The actual count of distinct wire records (also when their positions coincide) is
bounded by the total number of wire records in the pack. -/
theorem packBinCount_le (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) :
    packBinCount Γ z wire x a tile B s ≤ wire.card := Finset.card_filter_le ..

/-- Exact expectation of an integer count in a shared pack motion, expressed as the
permutation-averaged sum of individual frame event probabilities divided by the tile count. -/
theorem packBinCount_mean (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ e π, MeasurableSet (B e π)) :
    (↑(∑ s : PackSample Γ z I d n, packWeight Γ z s * (packBinCount Γ z wire x a tile B s : ℚ)) : ℝ) =
      ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
        ∑ e ∈ wire, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (B e π) := by
  push_cast
  simp only [packBinCount, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have h := pack_single_address_mean Γ z (x e) (a e) tile (B e) (hB e)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro s _
    by_cases ha : shiftedAddress s.2.2 (a e s.1 s.2.1) = tile <;>
      by_cases he : productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1 <;> simp [ha,he]
  · simp only [Finset.mul_sum]

omit [MeasurableSpace (Cosets Γ)] in
/-- Sampling independently across packs with these rational weights instantiates the
variance bound on the actual natural-valued bin tables. Within each pack one sample is
used for every wire. -/
theorem exists_concentrated_packSamples {P J : Type*} [Fintype P] [Nonempty P] [Fintype J]
    (counts : P → PackSample Γ z I d n → J → ℕ) {tiles radius : ℝ}
    (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i s, tiles * Epoch.binEnergy (fun b => (counts i s b : ℝ)) ≤ radius^2) :
    ∃ ω : P → PackSample Γ z I d n, Real.sqrt tiles *
      Real.sqrt (Epoch.binEnergy (fun b => (∑ i, (counts i (ω i) b : ℝ)) / Fintype.card P -
        (∑ i, ∑ s, (packWeight Γ z s : ℝ) * counts i s b) / Fintype.card P)) ≤
      radius / Real.sqrt (Fintype.card P) := by
  apply Epoch.exists_concentrated_motions (fun _ s => (packWeight Γ z s : ℝ))
    (fun _ s => Rat.cast_nonneg.mpr (packWeight_pos Γ z s).le) _
    (fun i s b => (counts i s b : ℝ)) ht hr hbound
  intro _
  exact_mod_cast sum_packWeight (I := I) Γ z d n

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCoverScale
section
/-!
# Choosing the initial product cover in §7.1

The depth used in a placed pack is one below the congruence level. From
congruence level two onwards, the volume of the product host grows by a fixed
integer factor at each step. Choosing the largest level below the target
volume leaves arbitrarily many levels after all epochs, uniformly in team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Ratio of consecutive product-cover volumes in the stable range. -/
def factor : ℕ := (7 ^ 3) ^ Fintype.card I

/-- Product tile count at the depth used by a placed pack. -/
noncomputable def sites (depth : ℕ) : ℕ := Fintype.card (I → Deck (depth + 1))

/-- Exact volume at offset `k` from the first stable depth. -/
theorem sites_stable (k : ℕ) : sites I (k + 1) = factor I ^ k * sites I 1 := by
  simp only [sites, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Deck _), deck_card]
  rw [tileCount_eq k, mul_pow, factor, ← pow_mul (7 ^ 3) k,
    ← pow_mul (7 ^ 3) (Fintype.card I), Nat.mul_comm k (Fintype.card I)]

/-- Every additional stable level contributes exactly one growth factor. -/
theorem sites_add {h : ℕ} (hh : 1 ≤ h) (loss : ℕ) :
    sites I (h + loss) = factor I ^ loss * sites I h := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  calc
    _ = factor I ^ (k + loss) * sites I 1 := by
      rw [show h + loss = (k + loss) + 1 by omega, sites_stable]
    _ = factor I ^ loss * (factor I ^ k * sites I 1) := by rw [pow_add]; ring
    _ = _ := by rw [← sites_stable, show k + 1 = h by omega]

/-- With a nonempty factor set, product-cover volume strictly increases. -/
theorem one_lt_factor [Nonempty I] : 1 < factor I :=
  one_lt_pow₀ (by decide : 1 < (7 ^ 3 : ℕ)) Fintype.card_pos.ne'

/-- Largest stable depth whose tile count is at most the target, provided
the target reaches the first stable level. -/
noncomputable def initialDepth (r n : ℕ) : ℕ :=
  Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ + 1

private theorem sites_pos (h : ℕ) : 0 < sites I h := Fintype.card_pos

/-- The rounded cover count lies between the target and the target divided
by one tower step. -/
theorem initial_sites [Nonempty I] {r n : ℕ}
    (h : (sites I 1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ)) :
    (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I (initialDepth I r n) ∧
    (sites I (initialDepth I r n) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
  let x := (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by simpa using h)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  let k := Nat.log (factor I) ⌊x⌋₊
  have hlo : (factor I : ℝ) ^ k ≤ x := by
    have hz := Nat.pow_log_le_self (factor I) (by omega : ⌊x⌋₊ ≠ 0)
    exact (show (factor I : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hz).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hhi : x < (factor I : ℝ) ^ (k + 1) := by
    have hz := Nat.lt_pow_succ_log_self (one_lt_factor I) ⌊x⌋₊
    simpa using (Nat.floor_lt (zero_le_one.trans hx)).mp hz
  change _ < (sites I (k + 1) : ℝ) ∧ (sites I (k + 1) : ℝ) ≤ _
  rw [sites_stable, Nat.cast_mul, Nat.cast_pow]
  refine ⟨(div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (one_lt_factor I)))).mpr ?_,
    (le_div_iff₀ hb).mp hlo⟩
  have hhi' := (div_lt_iff₀ hb).mp hhi
  simpa only [pow_succ, mul_right_comm] using hhi'

/-- For any prescribed terminal depth, all sufficiently large processor
lengths admit the same depth formula for every positive team size. The last
inequality controls the final volume after the full epoch loss. -/
theorem eventually_depths [Nonempty I] (loss m : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ)
    (he : τ * Real.logb 2 ((factor I : ℝ) ^ loss) ≤ α / 10)
    (hα : α / 10 < 9 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := initialDepth I r n
      let terminal := start - loss * epochs τ n
      m + 1 ≤ terminal ∧ terminal + loss * epochs τ n = start ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start ∧
      (sites I start : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 - α / 10 : ℝ) / factor I < sites I terminal := by
  have hbase : 1 ≤ (factor I : ℝ) := by exact_mod_cast (one_lt_factor I).le
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hg := eventually_rpow_gap hα ((factor I : ℝ) ^ m * sites I 1)
  filter_upwards [hg, eventually_ge_atTop 1] with n hn hn1
  intro r hr start terminal
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  let L := loss * epochs τ n
  have hL : (factor I : ℝ) ^ L ≤ (n : ℝ) ^ (α / 10) := by
    rw [show L = loss * epochs τ n by rfl, pow_mul]
    exact epoch_growth_le (one_le_pow₀ hbase) hn1 hτ he
  have htarget : (factor I : ℝ) ^ (m + L) * sites I 1 ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ = ((factor I : ℝ) ^ m * sites I 1) * (factor I : ℝ) ^ L := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := hn
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _) hr1
  have hoff : m + L ≤ Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ := by
    apply Nat.le_log_of_pow_le (one_lt_factor I)
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using (le_div_iff₀ hb).mpr htarget
  have hstart : m + L + 1 ≤ start := Nat.succ_le_succ hoff
  have ht : m + 1 ≤ terminal := by dsimp only [terminal]; change m + 1 ≤ start - L; omega
  have hsum : terminal + L = start := by dsimp only [terminal]; change start - L + L = start; omega
  have hbottom := (le_mul_of_one_le_left hb.le (one_le_pow₀ hbase (n := m + L))).trans htarget
  obtain ⟨hlo, hhi⟩ := initial_sites I hbottom
  refine ⟨ht, hsum, hlo, hhi, ?_⟩
  have heq : (sites I start : ℝ) = (factor I : ℝ) ^ L * sites I terminal := by
    rw [← hsum, sites_add I (show 1 ≤ terminal by omega), Nat.cast_mul, Nat.cast_pow]
  have hfactor : 0 < (factor I : ℝ) := zero_lt_one.trans_le hbase
  change (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start at hlo
  rw [heq] at hlo
  apply (div_lt_iff₀ hfactor).mpr
  apply lt_of_mul_lt_mul_right (a := (n : ℝ) ^ (α / 10)) _ (Real.rpow_nonneg hnpos.le _)
  calc
    _ = (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ < ((factor I : ℝ) ^ L * sites I terminal) * factor I := (div_lt_iff₀ hfactor).mp hlo
    _ ≤ ((n : ℝ) ^ (α / 10) * sites I terminal) * factor I := by gcongr
    _ = _ := by ring

end Packing.CoverScale

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSorting
section
/-!
# Routing the team record sort

In Lemma 7.1 the number of processors need not be a power of two. The next power of two
supplies the block addresses for the XOR sorting schedule. Each extra block belongs to one
of the initial processors. Physical send checks at these owners determine all messages and
recover the sorted array of four-word records, with the empty slots last.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSorting

open VPVNP RAMSort

/-- Power-of-two padding requires strictly fewer than twice the original number of blocks. -/
theorem padding_lt_twice {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  by_cases he : r = 1
  · simp [he]
  · have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < r by omega)
    rw [Nat.pred_eq_sub_one] at hpred
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < r by omega)
    have h : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
    calc
      _ = 2 ^ ((Nat.clog 2 r - 1) + 1) := congrArg (2 ^ ·) h
      _ = 2 ^ (Nat.clog 2 r - 1) * 2 := Nat.pow_succ ..
      _ < 2 * r := by omega

/-- Processor that owns a block. Padding block `r+j` is handled by processor `j`. -/
def owner {r : ℕ} (hr : 0 < r) (v : Fin (2 ^ Nat.clog 2 r)) : Fin r :=
  if hv : v.val < r then ⟨v.val, hv⟩
  else ⟨v.val - r, by have := v.isLt; have := padding_lt_twice hr; omega⟩

/-- The physical blocks that a given processor must replay. -/
abbrev Owned {r : ℕ} (hr : 0 < r) (j : Fin r) :=
  {v : Fin (2 ^ Nat.clog 2 r) // owner hr v = j}

/-- At most one ordinary and one padding block reside at any processor. -/
theorem owned_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) : Fintype.card (Owned hr j) ≤ 2 := by
  let extra (v : Owned hr j) : Bool := decide (r ≤ v.val.val)
  have hinj : Function.Injective extra := by
    intro a b hab
    have ha := congrArg Fin.val a.property
    have hb := congrArg Fin.val b.property
    apply Subtype.ext
    apply Fin.ext
    have hs : r ≤ a.val.val ↔ r ≤ b.val.val := by simpa only [extra, decide_eq_decide] using hab
    by_cases ha' : a.val.val < r
    · have hb' : b.val.val < r := by omega
      simpa only [owner, dite_eq_left ha', dite_eq_left hb'] using ha.trans hb.symm
    · have hb' : ¬ b.val.val < r := by omega
      simp only [owner, dite_eq_right ha', dite_eq_right hb'] at ha hb
      omega
  simpa using Fintype.card_le_of_injective extra hinj

/-- Processor-local send checks for the sort, including each extra block at its owner.
The partner and the layer number are determined by the XOR schedule. -/
def ChecksAt {r : ℕ} (hr : 0 < r) {h : ℕ} {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (j : Fin r) : Prop :=
  ∀ v : Owned hr j, checks v.val _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends)
    (block h v.val.val x)

private theorem allChecks_iff {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) :
    (∀ j, ChecksAt hr sends x j) ↔
      ∀ v, checks v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x) :=
  ⟨fun hc v => hc (owner hr v) ⟨v, rfl⟩, fun hc _ v => hc v.val⟩

/-- For any positive team size and any input, a unique assignment of sorting link messages
passes every physical processor's checks. -/
theorem existsUnique_sends {r : ℕ} (hr : 0 < r) (h : ℕ) {α : Type*} [LinearOrder α]
    (x : ℕ → α) :
    ∃! sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α,
      ∀ j, ChecksAt hr sends x j := by
  exact existsUnique_congr (fun s => (allChecks_iff hr s x).symm) |>.mp
    (existsUnique_physicalFields h (Nat.clog 2 r) x)

/-- The concatenated local replay outputs are exactly the ascending network's output. -/
theorem flatten_replay {r h : ℕ} (hr : 0 < r) {α : Type*} [LinearOrder α]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h α)
    (x : ℕ → α) (hc : ∀ j, ChecksAt hr sends x j) :
    (List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn
      (replay v _ (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) α sends) (block h v.val x))).flatten =
      List.ofFn (sort (h + Nat.clog 2 r) true (block (h + Nat.clog 2 r) 0 x)) := by
  simp_rw [replay_phases _ x ((allChecks_iff hr sends x).mp hc)]
  rw [flatten_ofFn_blocks, block_runPhases]
  rfl

/-- Testing the neighboring occupied records produced by the local replays recovers precisely
the chronological memory transcript, even for team sizes between successive powers of two. -/
theorem replayCheck_iff_transcript {r h : ℕ} (hr : 0 < r)
    {Word : Type*} [LinearOrder Word] [Zero Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (TeamRecords.Slot Word))
    (x : ℕ → TeamRecords.Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (TeamRecords.Access Word)} {rs : List (TeamRecords.Record Word)}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap TeamRecords.Slot.record)) :
    TeamRecords.NeighborCheck none
      ((List.ofFn fun v : Fin (2 ^ Nat.clog 2 r) => List.ofFn (replay v _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x))).flatten.filterMap
        TeamRecords.Slot.record) ↔ rs = TeamRecords.transcript (fun _ => 0) es := by
  rw [flatten_replay hr sends x hc]
  exact TeamRecords.sortedCheck_iff_transcript he ht hp

/-- A reserved bit position at a processor, indexed by its local block and its position
in the two successor fields or the send/receive pair of a cross-block layer. The sort
uses five words per padded record (one tag word and four data words). -/
abbrev BitPort {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :=
  Owned hr j × Fin (RAMLayout.width (Nat.clog 2 r) (2 ^ e) w)

/-- Each processor reserves at most twice the per-block routing width, including the
record slots at list boundaries. There are `4 * 2^e` record positions per block. -/
theorem bitPort_card_le {r : ℕ} (hr : 0 < r) (j : Fin r) (e w : ℕ) :
    Fintype.card (BitPort hr j e w) ≤
      112 * 2 ^ e * w * ((4 * 2 ^ e * 2 ^ Nat.clog 2 r).log2) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have h := Nat.mul_le_mul (owned_card_le hr j) (RAMLayout.width_le (Nat.clog 2 r) e w)
  exact h.trans_eq (by ring)

private theorem siteBits_le {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r + 1 ≤ TeamScales.logWidth r n := by
  have hdouble : Nat.clog 2 (2 * r) = Nat.clog 2 r + 1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega), show (2 * r + 2 - 1) / 2 = r by omega]
  rw [← hdouble]
  have he : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- For `H` RAM ticks per processor the padded sort fits in this many incident bit positions,
uniformly in the positive team size. The two initial padding operations are both included. -/
theorem bitPort_card_le_logWidth {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H)
    (j : Fin r) (w : ℕ) :
    Fintype.card (BitPort hr j (Nat.clog 2 H) w) ≤
      192 * H * w * TeamScales.logWidth r n ^ 2 := by
  let L := TeamScales.logWidth r n
  have hd : Nat.clog 2 r + 1 ≤ L := siteBits_le hr hn
  have hl : 1 ≤ L^2 := Nat.one_le_pow _ _ (by omega)
  have hc : (Nat.clog 2 r + 1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hd (by omega))
  have hs : 16 * w ≤ 16 * H * w * L^2 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 hH)).trans
      (Nat.le_mul_of_pos_right _ hl)
  have hb := Nat.mul_le_mul
    (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 40 (padding_lt_twice hH).le)) hc
  rw [Fintype.card_prod, Fintype.card_fin, RAMLayout.width_eq]
  calc
    _ ≤ 2 * (16 * H * w * L^2 + 40 * (2*H) * w * L^2) :=
      Nat.mul_le_mul (owned_card_le hr j) (Nat.add_le_add hs hb)
    _ = _ := by dsimp [L]; ring

/-- The actual bit positions for sorter exchanges and list boundaries occupy `o(n)` bits,
uniformly for every team of at most `2^(n^ω)` processors. The exponent `D` specifies the
word length, and one choice of `ω` works for every requested constant factor `c`. -/
theorem eventually_bitPorts (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (r : ℕ) (hr : 0 < r), (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ∀ j : Fin r,
      c * Fintype.card (BitPort hr j (Nat.clog 2 (TeamScales.block ξ n))
        (TeamScales.logWidth r n ^ D)) ≤ n := by
  obtain ⟨ω, hω, hsmall⟩ := TeamScales.eventually_sorting_links (D + 2) hξ
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hsmall (c * 192), Filter.eventually_ge_atTop 1] with n hbudget hn
  intro r hr hmax j
  have hH : 0 < TeamScales.block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (show 0 ≤ 1 - ξ / 3 by linarith)
  refine (Nat.mul_le_mul_left c (bitPort_card_le_logWidth hr hn hH j _)).trans ?_
  simpa only [pow_add, Nat.mul_assoc] using hbudget r hr hmax

section BoundaryChecks

open TeamRecords

variable {Word : Type*} [Zero Word]

/-- Predecessor scan on physical slots. A padding slot clears the predecessor. -/
def scanSlots (previous : Option (Record Word)) : List (Slot Word) → Prop
  | [] => True
  | ⟨none⟩ :: rest => scanSlots none rest
  | ⟨some r⟩ :: rest => NeighborCheck previous [r] ∧ scanSlots (some r) rest

private theorem scan_append (xs ys : List (Slot Word)) (previous : Option (Record Word)) :
    scanSlots previous (xs ++ ys) ↔
      scanSlots previous xs ∧ scanSlots ((xs.getLast?.map Slot.record).getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [scanSlots]
  | cons s ss ih =>
    rcases s with ⟨_ | r⟩ <;> rw [List.cons_append, scanSlots, scanSlots, ih] <;>
      simp [List.getLast?_cons, and_assoc]

private theorem scan_sorted [LinearOrder Word] (xs : List (Slot Word))
    (hs : xs.Pairwise (· ≤ ·)) (previous : Option (Record Word)) :
    scanSlots previous xs ↔ NeighborCheck previous (xs.filterMap Slot.record) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    rcases s with ⟨_ | r⟩
    · have hempty : ss.filterMap Slot.record = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        obtain ⟨⟨t⟩, ht, hrec⟩ := List.mem_filterMap.mp hr
        change t = some r at hrec
        subst t
        have bad := hh ⟨some r⟩ ht
        change Slot.code ⟨none⟩ ≤ Slot.code ⟨some r⟩ at bad
        exact (WithTop.coe_lt_top (toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))).not_ge bad
      rw [scanSlots, ih ht, List.filterMap_cons_none (by rfl), hempty]
      rfl
    · simp [scanSlots, NeighborCheck, ih ht]

/-- One shared predecessor record on each boundary between successive sorted blocks. -/
abbrev Boundary (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

omit [Zero Word] in
private def receive {S : ℕ} (initial : Option (Record Word)) (sent : Boundary S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨k + 1, _⟩ => sent ⟨k, by omega⟩

omit [Zero Word] in
private def endSlot {B : ℕ} (hB : 0 < B) (row : Fin B → Slot Word) : Option (Record Word) :=
  (row ⟨B - 1, by omega⟩).record

omit [Zero Word] in
private def boundaryMessages {S B : ℕ} (hB : 0 < B)
    (rows : Fin S → Fin B → Slot Word) : Boundary S Word :=
  fun i => endSlot hB (rows ⟨i.val, by have := i.isLt; omega⟩)

/-- Each local validator checks the physical final slot sent to its successor, and scans
its own slots using the incoming predecessor. At the first block the predecessor is empty. -/
def BoundaryAt {S B : ℕ} (hB : 0 < B) (sent : Boundary S Word)
    (v : Fin S) (row : Fin B → Slot Word) : Prop :=
  scanSlots (receive none sent v) (List.ofFn row) ∧
    ∀ hv : v.val + 1 < S, sent ⟨v.val, by omega⟩ = endSlot hB row

private theorem scanRows {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (previous : Option (Record Word)) :
    scanSlots previous (List.ofFn fun v => List.ofFn (rows v)).flatten ↔
      ∀ v, scanSlots (receive previous (boundaryMessages hB rows) v) (List.ofFn (rows v)) := by
  induction S generalizing previous with
  | zero => simp [scanSlots]
  | succ S ih =>
    let tail := fun v : Fin S => rows v.succ
    have hl : ((List.ofFn (rows 0)).getLast?.map Slot.record).getD previous =
        endSlot hB (rows 0) := by
      have hne : List.ofFn (rows 0) ≠ [] := mt List.ofFn_eq_nil_iff.mp hB.ne'
      rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
      rfl
    rw [List.ofFn_succ, List.flatten_cons, scan_append, hl, ih tail, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v => ?_)
    rcases v with ⟨k, hk⟩
    cases k <;> rfl

private theorem boundaryAt_iff {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    (sent : Boundary S Word) :
    (∀ v, BoundaryAt hB sent v (rows v)) ↔
      sent = boundaryMessages hB rows ∧ scanSlots none (List.ofFn fun v => List.ofFn (rows v)).flatten := by
  constructor
  · intro hc
    have he : sent = boundaryMessages hB rows := by
      funext i
      have hi := i.isLt
      exact (hc ⟨i.val, by omega⟩).2 (show i.val + 1 < S by omega)
    subst sent
    exact ⟨rfl, (scanRows hB rows none).mpr fun v => (hc v).1⟩
  · rintro ⟨rfl, hc⟩ v
    exact ⟨(scanRows hB rows none).mp hc v, fun _ => rfl⟩

/-- All locally accepted boundary assignments on the same blocks agree, since each
interior outgoing field is checked against its sender's final physical slot. -/
theorem boundary_ext {S B : ℕ} (hB : 0 < B) (rows : Fin S → Fin B → Slot Word)
    {sent other : Boundary S Word} (hs : ∀ v, BoundaryAt hB sent v (rows v))
    (ho : ∀ v, BoundaryAt hB other v (rows v)) : sent = other :=
  ((boundaryAt_iff hB rows sent).mp hs).1.trans ((boundaryAt_iff hB rows other).mp ho).1.symm

/-- A single boundary-record assignment passes all local checks exactly when the
claimed chronological records agree with actual RAM execution. This also covers the
singleton team whose sole block has no outgoing predecessor field. -/
theorem existsUnique_boundary_iff_transcript {r h : ℕ} (hr : 0 < r) [LinearOrder Word]
    (sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → Wires h (Slot Word))
    (x : ℕ → Slot Word) (hc : ∀ j, ChecksAt hr sends x j)
    {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es)
    (hp : rs.Perm ((List.ofFn (block (h + Nat.clog 2 r) 0 x)).filterMap Slot.record)) :
    (∃! sent : Boundary (2 ^ Nat.clog 2 r) Word, ∀ j, ∀ v : Owned hr j,
      BoundaryAt (Nat.two_pow_pos h) sent v.val (replay v.val _
        (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val.val x))) ↔
      rs = transcript (fun _ => 0) es := by
  let rows := fun v : Fin (2 ^ Nat.clog 2 r) => replay v _
    (physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ sends) (block h v.val x)
  let flat := (List.ofFn fun v => List.ofFn (rows v)).flatten
  have sorted : flat.Pairwise (· ≤ ·) := by
    dsimp only [flat, rows]
    rw [flatten_replay hr sends x hc]
    exact List.pairwise_ofFn.mpr fun _ _ hij => sort_monotone _ _ hij.le
  have hscan : scanSlots none flat ↔ rs = transcript (fun _ => 0) es :=
    (scan_sorted flat sorted none).trans (replayCheck_iff_transcript hr sends x hc he ht hp)
  have checksIff (sent : Boundary (2 ^ Nat.clog 2 r) Word) :
      (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        sent = boundaryMessages (Nat.two_pow_pos h) rows ∧ scanSlots none flat :=
    (show (∀ j, ∀ v : Owned hr j, BoundaryAt (Nat.two_pow_pos h) sent v.val (rows v.val)) ↔
        ∀ v, BoundaryAt (Nat.two_pow_pos h) sent v (rows v) from
      ⟨fun hv v => hv (owner hr v) ⟨v, rfl⟩, fun hv _ v => hv v.val⟩).trans (boundaryAt_iff ..)
  constructor
  · rintro ⟨sent, hs, _⟩
    exact hscan.mp ((checksIff sent).mp hs).2
  · intro hactual
    exact ⟨boundaryMessages _ rows, (checksIff _).mpr ⟨rfl, hscan.mpr hactual⟩,
      fun sent hs => ((checksIff sent).mp hs).1⟩

end BoundaryChecks

end TeamSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTranscript
section
/-!
# Weighted RAM histories in processor teams

In §7.2 of *An explicit VNP family requires superpolynomial border circuit size
over every field*, an ordinary instruction can access at most one word and a
local subroutine can read a consecutive interval. Fixing a path fixes these
operations, their private choices and their weights. The greedy processor
boundaries, guessed words and physical sorting messages are then uniquely
recoverable from their local checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTranscript

open Filter VPVNP

/-- Memory action specified by a path at one instruction. Ordinary instructions can
omit the probe, read its address, or write a new value. A subroutine reads a burst. -/
inductive Action (Word : Type*) where
  | ordinary (probe : Option (ℕ × Option Word))
  | burst (start length : ℕ)

variable {Word A : Type*}

/-- Extra ticks charged for subroutine input. -/
def Action.extra : Action Word → ℕ
  | .ordinary _ => 0
  | .burst _ q => q

/-- Records emitted by an instruction starting at a given tick. -/
def Action.accesses (t : ℕ) : Action Word → List (TeamRecords.Access Word)
  | .ordinary none => []
  | .ordinary (some (a, v)) => [⟨a, t, v⟩]
  | .burst a q => TeamRecords.readBurst a t q

private theorem burst_bounds (a t q : ℕ) :
    let es := TeamRecords.readBurst (Word := Word) a t q
    es.length = q ∧ es.Pairwise (fun e f => e.tick < f.tick) ∧
      ∀ e ∈ es, t ≤ e.tick ∧ e.tick < t + q := by
  induction q generalizing a t with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    obtain ⟨hlen, hp, hb⟩ := ih (a + 1) (t + 1)
    simp only [TeamRecords.readBurst, List.length_cons, hlen, List.pairwise_cons, true_and]
    refine ⟨⟨fun e he => (hb e he).1, hp⟩, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have := hb e he; omega

private theorem action_bounds (t : ℕ) (x : Action Word) :
    (x.accesses t).length ≤ 1 + x.extra ∧
    (x.accesses t).Pairwise (fun e f => e.tick < f.tick) ∧
    ∀ e ∈ x.accesses t, t ≤ e.tick ∧ e.tick < t + (1 + x.extra) := by
  cases x with
  | ordinary p =>
    cases p with
    | none => simp [Action.accesses, Action.extra]
    | some p => obtain ⟨a, v⟩ := p; simp [Action.accesses, Action.extra]
  | burst a q =>
    obtain ⟨hlen, hp, hb⟩ := burst_bounds (Word := Word) a t q
    refine ⟨by simp [Action.accesses, Action.extra, hlen], hp, ?_⟩
    intro e he
    have ⟨hlo, hhi⟩ := hb e he
    exact ⟨hlo, by simp only [Action.extra]; omega⟩

/-- Chronological probes of a path, with the actual one-plus-burst tick charges. -/
def probes (action : A → Action Word) : ℕ → List A → List (TeamRecords.Access Word)
  | _, [] => []
  | t, x :: xs => (action x).accesses t ++ probes action (t + (1 + (action x).extra)) xs

/-- A path produces at most one record per charged tick. Its occupied slots are
strictly increasing in time, including when consecutive instructions share an address. -/
theorem probes_spec (action : A → Action Word) (t : ℕ) (xs : List A) :
    let es := probes action t xs
    es.length ≤ RAMBuckets.cost (fun x => (action x).extra) xs ∧
      es.Pairwise (fun e f => e.tick < f.tick) ∧ ∀ e ∈ es, t ≤ e.tick := by
  induction xs generalizing t with
  | nil => simp [probes, RAMBuckets.cost]
  | cons x xs ih =>
    have ⟨hlen, horder, htime⟩ := action_bounds t (action x)
    have ⟨hrest, horder', htime'⟩ := ih (t + (1 + (action x).extra))
    simp only [probes, List.length_append, RAMBuckets.cost, List.pairwise_append]
    refine ⟨Nat.add_le_add hlen hrest, ⟨horder, horder', fun e he f hf =>
      (htime e he).2.trans_le (htime' f hf)⟩, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (htime e he).1
    · exact (Nat.le_add_right ..).trans (htime' _ he)

/-- All prescribed inputs are written at time zero. Logical instructions start at one. -/
def accesses (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    List (TeamRecords.Access Word) := TeamRecords.initialization S header ++ probes action 1 xs

/-- The chronology required by the adjacent-record test follows from the path clock. -/
theorem accesses_timed (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    TeamRecords.Timed (accesses action S header xs) := by
  have ⟨_, ho, hpos⟩ := probes_spec action 1 xs
  apply TeamRecords.timed_initialization _ hpos
  exact List.pairwise_map.mpr (ho.imp fun h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

/-- For all sufficiently large lengths the processor boundary tests uniquely split
every admissible path, uniformly over positive team sizes. -/
theorem eventually_unique_blocks {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    (action : A → Action Word) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ xs : List A,
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      ∃! bs : List (List A), bs.length = r ∧ bs.flatten = xs ∧
        Team.ValidBlocks (fun x => (action x).extra) (TeamScales.block ξ n) bs := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr xs bounded ht
  exact Team.existsUnique_teamBlocks _ _ _ _ _ bounded (ht.trans (hcap _ hr).le)

/-- At most three blocks of initialization plus one block of genuine instruction records
suffice for the initial sorting array. -/
theorem accesses_length_le {ξ : ℝ} {r n S : ℕ} (action : A → Action Word) (header : ℕ → Word)
    (xs : List A) (hi : S ≤ r * (3 * TeamScales.block ξ n))
    (ht : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * TeamScales.block ξ n) :
    (accesses action S header xs).length ≤
      2 ^ (Nat.clog 2 (4 * TeamScales.block ξ n) + Nat.clog 2 r) := by
  have hp := (probes_spec action 1 xs).1
  rw [accesses, List.length_append, TeamRecords.initialization, List.length_map, List.length_range]
  calc
    _ ≤ r * (3 * TeamScales.block ξ n) + r * TeamScales.block ξ n := Nat.add_le_add hi (hp.trans ht)
    _ = (4 * TeamScales.block ξ n) * r := by ring
    _ ≤ 2 ^ Nat.clog 2 (4 * TeamScales.block ξ n) * 2 ^ Nat.clog 2 r :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = _ := (Nat.pow_add ..).symm


private def padded (rs : List (TeamRecords.Record Word)) (N : ℕ) : List (TeamRecords.Slot Word) :=
  rs.map (fun r => ⟨some r⟩) ++ List.replicate (N - rs.length) ⟨none⟩

/-- A placement of the chronological records into physical input slots. The permutation
allows local initialization and execution records to occupy consecutive slots at their owner. -/
def slotInput {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b))) (rs : List (TeamRecords.Record Word))
    (i : ℕ) : TeamRecords.Slot Word :=
  if hi : i < 2 ^ b then ((padded rs (2 ^ b))[(place ⟨i, hi⟩).val]?).getD ⟨none⟩ else ⟨none⟩

private theorem slotInput_perm {b : ℕ} (place : Equiv.Perm (Fin (2 ^ b)))
    (rs : List (TeamRecords.Record Word)) (hfit : rs.length ≤ 2 ^ b) :
    rs.Perm ((List.ofFn (RAMSort.block b 0 (slotInput place rs))).filterMap TeamRecords.Slot.record) := by
  let p := padded rs (2 ^ b)
  have hlen : p.length = 2 ^ b := by simp [p, padded, Nat.add_sub_cancel' hfit]
  let f (i : Fin (2 ^ b)) := p[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : List.ofFn f = p := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj; simp [f]
  have hblock : RAMSort.block b 0 (slotInput place rs) = f ∘ place := by
    funext i
    have hpos : (place i).val < p.length := by rw [hlen]; exact (place i).isLt
    simp [RAMSort.block, slotInput, i.isLt, f, p, List.getElem?_eq_getElem (l := p) hpos]
  rw [hblock]
  have hp := ((place.ofFn_comp_perm f).symm).filterMap TeamRecords.Slot.record
  simpa only [hf, p, padded, List.filterMap_append, List.filterMap_map,
    Function.comp_def, List.filterMap_some, List.filterMap_replicate, List.append_nil] using hp

/-- A typed history records all processor chunks, the four-word chronological
transcript, and the actual cross-block messages of the Batcher network. -/
structure History (A Word : Type*) (r h : ℕ) where
  /-- Instructions and their chosen private data at each processor. -/
  chunks : List (List A)
  /-- Chronological records, including time-zero initialization. -/
  records : List (TeamRecords.Record Word)
  /-- Data sent by a block on each cross-block comparison layer. -/
  sends : RAMLayout.Layer (Nat.clog 2 r) → Fin (2 ^ Nat.clog 2 r) → RAMSort.Wires h (TeamRecords.Slot Word)
  /-- Record sent across each boundary between two adjacent sorted blocks. -/
  boundary : TeamSorting.Boundary (2 ^ Nat.clog 2 r) Word

/-- The local replays test their own adjacent words and the predecessor record on
each incoming boundary. The outgoing value is the final record of the local block. -/
def History.Boundaries [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) : Prop :=
  ∀ j, ∀ v : TeamSorting.Owned hr j, TeamSorting.BoundaryAt (Nat.two_pow_pos h) t.boundary v.val
    (RAMSort.replay v.val _ (RAMSort.physicalFieldsEquiv.{_,0} h (Nat.clog 2 r) _ t.sends)
      (RAMSort.block h v.val.val (slotInput place t.records)))

/-- The processor stop rule, local instruction fields, cross-block sends and neighboring
word comparisons that must pass for the path `xs`. -/
def History.Valid [LinearOrder Word] [Zero Word] {r h : ℕ} (t : History A Word r h)
    (hr : 0 < r) (H : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A) : Prop :=
  t.chunks.length = r ∧ t.chunks.flatten = xs ∧ Team.ValidBlocks (fun x => (action x).extra) H t.chunks ∧
  TeamRecords.Matches (accesses action S header xs) t.records ∧
  (∀ j, TeamSorting.ChecksAt hr t.sends (slotInput place t.records) j) ∧
  t.Boundaries hr place

/-- Product of the path weights recorded locally by the processors, in processor order. -/
def History.weight {M : Type*} [Monoid M] {r h : ℕ} (t : History A Word r h) (w : A → M) : M :=
  (t.chunks.map fun chunk => (chunk.map w).prod).prod

/-- All local multiplications retain the weight of the global chronological path. -/
theorem History.Valid.weight_eq {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs) (w : A → M) :
    t.weight w = (xs.map w).prod := Team.prod_block_weights w valid.2.1

/-- Passing the local boundary and send tests forces the global chronological memory
record, including the guessed old words at store instructions. -/
theorem History.Valid.records_eq [LinearOrder Word] [Zero Word] {r h H S : ℕ}
    {t : History A Word r h} {hr : 0 < r} {action : A → Action Word} {header : ℕ → Word}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))} {xs : List A}
    (valid : t.Valid hr H action S header place xs)
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    t.records = TeamRecords.transcript (fun _ => 0) (accesses action S header xs) := by
  obtain ⟨_, _, _, hm, hs, hb⟩ := valid
  apply (TeamSorting.existsUnique_boundary_iff_transcript hr t.sends _ hs hm (accesses_timed ..)
    (slotInput_perm place t.records (hm.length_eq ▸ fit))).mp
  refine ⟨t.boundary, hb, fun other ho => ?_⟩
  exact TeamSorting.boundary_ext (Nat.two_pow_pos h) _
    (fun v => ho (TeamSorting.owner hr v) ⟨v, rfl⟩) (fun v => hb (TeamSorting.owner hr v) ⟨v, rfl⟩)

/-- Below the effective tick capacity, a path has one accepted typed history at every
fixed physical placement of its records. Neither old words nor sorting sends contribute
additional path multiplicity. -/
theorem existsUnique_history [LinearOrder Word] [Zero Word] {r : ℕ} (hr : 0 < r)
    (h H maxBurst : ℕ) (action : A → Action Word) (S : ℕ) (header : ℕ → Word)
    (place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))) (xs : List A)
    (bounded : ∀ x ∈ xs, (action x).extra ≤ maxBurst)
    (cap : RAMBuckets.cost (fun x => (action x).extra) xs ≤ r * (H - maxBurst))
    (fit : (accesses action S header xs).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    ∃! t : History A Word r h, t.Valid hr H action S header place xs := by
  obtain ⟨bs, hb, hub⟩ := Team.existsUnique_teamBlocks _ H maxBurst r xs bounded cap
  let es := accesses action S header xs
  let rs := TeamRecords.transcript (fun _ => 0) es
  have hm : TeamRecords.Matches es rs := TeamRecords.matches_transcript ..
  have ht : TeamRecords.Timed es := accesses_timed ..
  obtain ⟨ss, hs, hus⟩ := TeamSorting.existsUnique_sends hr h (slotInput place rs)
  have hp := slotInput_perm place rs (hm.length_eq ▸ fit)
  obtain ⟨boundary, hboundary, unique_boundary⟩ :=
    (TeamSorting.existsUnique_boundary_iff_transcript hr ss _ hs hm ht hp).mpr rfl
  let t : History A Word r h := ⟨bs, rs, ss, boundary⟩
  refine ⟨t, ⟨hb.1, hb.2.1, hb.2.2, hm, hs, hboundary⟩, ?_⟩
  intro t' hv
  obtain ⟨bs', rs', ss', boundary'⟩ := t'
  obtain rfl : rs' = rs := hv.records_eq fit
  obtain ⟨hn', hf', hb', _, hs', hc'⟩ := hv
  obtain rfl : bs' = bs := hub bs' ⟨hn', hf', hb'⟩
  obtain rfl := hus ss' hs'
  obtain rfl := unique_boundary boundary' hc'
  rfl

/-- Quantitative, weight-preserving transcript extension at the exact tick cutoff of
Lemma 7.1, uniformly in team size. The prescribed initialization field can include the
literal, exterior links and optional second pin field (at most `3H` bits per processor). -/
theorem eventually_unique_weighted_history {M : Type*} [Monoid M] [LinearOrder Word] [Zero Word]
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) (action : A → Action Word) (w : A → M) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ S : ℕ, S ≤ r * (3 * TeamScales.block ξ n) →
      ∀ (header : ℕ → Word) (xs : List A),
      (∀ x ∈ xs, (action x).extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun x => (action x).extra) xs ≤ TeamScales.ticks ξ r n →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r))), ∃! t : History A Word r h,
        t.Valid hr (TeamScales.block ξ n) action S header place xs ∧ t.weight w = (xs.map w).prod := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr S hi header xs bounded ht h place
  have hc := ht.trans (hcap r hr).le
  have hp := accesses_length_le action header xs hi (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨t, hv, hu⟩ := existsUnique_history hr h _ _ action S header place xs bounded hc hp
  exact ⟨t, ⟨hv, hv.weight_eq w⟩, fun t' ht' => hu t' ht'.1⟩

end TeamTranscript

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueOutputAtPlace
section
/-!
# Reading prime-field boundary coordinates in the completed place

A regular coordinate which differs from a prime-field scalar by a nonunit at
the selected place has exactly that scalar as its Laurent constant coefficient.
This converts the output condition of Proposition 9.2 to the hypotheses of
the polynomial specialization and pin lemmas.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing HahnSeries MvPolynomial

variable {K : Type*} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V]
  (p : ℕ) [Fact p.Prime] [CharP V p] [CharP (ResidueField V) p]
  [Finite (ResidueField V)] [Algebra (ZMod p) K] [Algebra (ZMod p) (ResidueField V)]
  (s : V) (hs : Irreducible s)

/-- Regularity and value of a coefficient on the branch, expressed directly in
the Laurent completion used by the pin tests. -/
theorem completed_prime_output {y : K} (z : ZMod p) (hy : y ∈ V)
    (hz : y - algebraMap (ZMod p) K z ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    0 ≤ (ρ y).order ∧ (ρ y).coeff 0 = algebraMap (ZMod p) (ResidueField V) z := by
  let φ : ZMod p →+* V := ZMod.castHom (by rfl) V
  have hK : V.subtype.comp φ = algebraMap (ZMod p) K := RingHom.ext_zmod _ _
  have hκ : (residue V).comp φ = algebraMap (ZMod p) (ResidueField V) := RingHom.ext_zmod _ _
  let b : V := ⟨y, hy⟩
  have hb : b - φ z ∈ maximalIdeal V := by
    apply V.coe_mem_nonunits_iff.mp
    change y - (V.subtype.comp φ) z ∈ V.nonunits
    rwa [hK]
  have hres := (residue_eq_zero_iff _).mpr hb
  rw [map_sub, sub_eq_zero] at hres
  have he : branchLaurentExpansion p s hs K y =
      ofPowerSeries ℤ (ResidueField V) (branchExpansion p s hs b) :=
    branchLaurentExpansion_regular p s hs K b
  dsimp only
  rw [he]
  refine ⟨ofPowerSeries_nonnegative _, ?_⟩
  have hcoeff := ofPowerSeries_apply_coeff (Γ := ℤ) (branchExpansion p s hs b) 0
  rw [coeff_zero_branchExpansion, hres] at hcoeff
  exact hcoeff.trans (RingHom.congr_fun hκ z)

/-- The same completion evaluates the integer parse table, including coefficients
with repeated variables. -/
theorem completed_table_outputs {σ ι : Type*} (x : σ → K)
    (Y : ι → MvPolynomial σ ℤ) (c : ι → ZMod p)
    (hy : ∀ i, eval₂ (Int.castRingHom K) x (Y i) ∈ V)
    (hc : ∀ i, eval₂ (Int.castRingHom K) x (Y i) - algebraMap (ZMod p) K (c i) ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    ∀ i, let y := eval₂ (Int.castRingHom (LaurentSeries (ResidueField V))) (ρ ∘ x) (Y i)
         0 ≤ y.order ∧ y.coeff 0 = algebraMap (ZMod p) (ResidueField V) (c i) := by
  intro ρ i
  have h := completed_prime_output V p s hs (c i) (hy i) (hc i)
  change 0 ≤ (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).order ∧
    (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).coeff 0 = _ at h
  rw [map_eval₂Hom, Subsingleton.elim (ρ.comp (Int.castRingHom K)) (Int.castRingHom _)] at h
  exact h

end Residue

end BorderVNP
end Computability
end OAI
end
