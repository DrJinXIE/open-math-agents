-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.Nat.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

-- SOURCE OAI.Computability.VPVNP.RAMSortPulse
section
/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

/-- The smaller Boolean output at each opposite pair is a pulse with the
excess over half the original width. -/
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- The larger Boolean output at each opposite pair is a pulse capped at
half the original width. -/
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- A rising segment at cut `a` followed by a falling segment at cut `b`
forms one cyclic pulse of length `n - a + b`. -/
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [ite_eq_left (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMClock
section
/-!
# The word-step exponent for parsimonious RAM transcripts

The site loop can charge a linear scan of the private-write log at each
instruction. The sorting term pays for every offset at every comparator
layer. Since the word width and the stage counts are polylogarithmic, their
constants and powers fit the slack in the exponent of Lemma 10.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

/-- The logarithmic number of address bits and the prescribed quartic word
width simultaneously fit the bounds used below. `r ≤ B(log₂ n+1)` includes
the rounded address format of the live and virtual RAMs. -/
theorem eventually_word_stage_le (B D : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r t : ℕ,
    r ≤ B * (n.log2 + 1) → t ≤ D * (n.log2 + 1) →
    (r + 10)^4 ≤ n ∧ t ≤ n := by
  filter_upwards [eventually_polylog_le ((B+10)^4) 4, eventually_polylog_le D 1] with n hw ht
  intro r t hr hts
  constructor
  · have h : r+10 ≤ (B+10)*(n.log2+1) := by
      rw [Nat.add_mul]; omega
    exact (Nat.pow_le_pow_left h 4).trans (by simpa [mul_pow] using hw)
  · simpa using hts.trans (by simpa using ht)

/-- An upper envelope in primitive word steps. Here `stages` is the number
of bitonic phases, `H` the bucket capacity, and `k` a fixed program constant.
Each of the `4H` slots is visited at each sorting layer. -/
def transcriptWorkBound (k w H stages fuel : ℕ) : ℕ :=
  2048 * (w + 1) + 2048 * (H + 1) * (fuel + 1) * (fuel + 1) * (w + k + 2) +
    (stages + 1).choose 2 * (4 * H * (1024 * (w + 1)) + 9)

set_option maxRecDepth 8192 in
/-- The envelope with private fuel `n^u` is within the paper's site clock.
The threshold on the fixed program constant and the polylogarithmic
parameters can be taken before choosing the messages. -/
theorem transcriptWorkBound_le_clock {n u k w H stages : ℕ} (hn : 2048 ≤ n)
    (hk : k+2 ≤ n) (hw : w ≤ n) (hH : H ≤ 2*n) (hstage : stages+1 ≤ n) :
    transcriptWorkBound k w H stages (n^u) ≤ n^(10*u+30) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hs : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn2
  have hw' : w+1 ≤ n^2 := (by omega : w+1 ≤ 2*n).trans hs
  have hk' : w+k+2 ≤ n^2 := (by omega : w+k+2 ≤ 2*n).trans hs
  have hH' : H+1 ≤ n^2 := by
    rw [pow_two]
    exact (by omega : H+1 ≤ 3*n).trans (Nat.mul_le_mul_right n (by omega))
  have hf : n^u + 1 ≤ n^(u+1) := by
    rw [pow_succ]
    have h := Nat.pow_pos (by omega : 0 < n) (n := u)
    exact (by omega : n^u+1 ≤ n^u*2).trans (Nat.mul_le_mul_left _ hn2)
  have hb : 4*H ≤ n^2 := by
    rw [pow_two]
    exact (by omega : 4*H ≤ 8*n).trans (Nat.mul_le_mul_right n (by omega))
  have hc : (stages+1).choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hstage (by omega))
  have a : 2048*(w+1) ≤ n^3 := by
    calc _ ≤ n*n^2 := Nat.mul_le_mul hn hw'
         _ = _ := by ring
  have b : 2048*(H+1)*(n^u+1)*(n^u+1)*(w+k+2) ≤ n^(2*u+7) := by
    calc _ ≤ n*n^2*n^(u+1)*n^(u+1)*n^2 := by gcongr
         _ = _ := by rw [show 2*u+7 = 1+2+(u+1)+(u+1)+2 by omega]; simp only [pow_add, pow_one]
  have c : 4*H*(1024*(w+1)) ≤ n^5 := by
    calc _ ≤ n^2*(n*n^2) := by gcongr; omega
         _ = _ := by ring
  have cc : (stages+1).choose 2 * (4*H*(1024*(w+1))+9) ≤ n^8 := by
    calc _ ≤ n^2 * n^6 := by
           apply Nat.mul_le_mul hc
           rw [show n^6=n^5*n by ring]
           have hp : 9 ≤ n^5 := (by omega : 9 ≤ n).trans (Nat.le_self_pow (by decide) n)
           exact (by omega : 4*H*(1024*(w+1))+9 ≤ n^5*2).trans (Nat.mul_le_mul_left _ hn2)
         _ = _ := by ring
  have ha := a.trans (Nat.pow_le_pow_right hn1 (show 3 ≤ 2*u+8 by omega))
  have hbb := b.trans (Nat.pow_le_pow_right hn1 (show 2*u+7 ≤ 2*u+8 by omega))
  have hcc := cc.trans (Nat.pow_le_pow_right hn1 (show 8 ≤ 2*u+8 by omega))
  calc
    transcriptWorkBound k w H stages (n^u) ≤ n^(2*u+8)*3 := by unfold transcriptWorkBound; omega
    _ ≤ n^(2*u+8)*n := Nat.mul_le_mul_left _ (by omega)
    _ = n^(2*u+9) := (pow_succ n (2*u+8)).symm
    _ ≤ n^(10*u+30) := Nat.pow_le_pow_right hn1 (by omega)

/-- With `S=2^d`, `H=2^e`, a logarithmic site identifier and
`H ≤ 2n`, the site-clock estimate holds eventually and uniformly over all
permitted choices of the parameters. -/
theorem eventually_transcriptWorkBound_le_clock (B D k u : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r d e : ℕ, r ≤ B * (n.log2 + 1) → d ≤ D * (n.log2 + 1) →
      2^e ≤ 2*n →
      transcriptWorkBound k ((r+10)^4) (2^e) (2+e+d) (n^u) ≤ n^(10*u+30) := by
  filter_upwards [eventually_ge_atTop 2048, eventually_ge_atTop (k+2),
    eventually_word_stage_le B (D+4)] with n hn hk hparams
  intro r d e hr hd hH
  have hn0 : n ≠ 0 := by omega
  have he := (Nat.le_log2 (by omega : 2*n ≠ 0)).mpr hH
  rw [Nat.log2_two_mul hn0] at he
  have ht : 2+e+d+1 ≤ (D+4)*(n.log2+1) := by rw [Nat.add_mul]; omega
  obtain ⟨hw, hstage⟩ := hparams r _ hr ht
  exact transcriptWorkBound_le_clock hn hk hw hH hstage

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeCeilLogCost
section
/-!
# Cost of computing the ceiling binary logarithm on a unary tape

Each round pairs the remaining marks, keeps a mark for an unpaired last one,
outputs `B` marks, and transfers the shortened tally for the next round.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

theorem clog_step {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
  simpa using Nat.clog_of_two_le (by decide : 1 < 2) hn

/-- Count the unary scan, pair emission, fixed output and return transfer. -/
def roundCost (B n : ℕ) : ℕ := n + 3 * ((n + 1) / 2) + B + 3

/-- The stopping tests take one instruction on an empty tally and two on a singleton. -/
def cost (B n : ℕ) : ℕ :=
  if _h : 2 ≤ n then roundCost B n + cost B ((n + 1) / 2) else n + 1
termination_by n
decreasing_by omega

@[simp] theorem cost_zero (B : ℕ) : cost B 0 = 1 := by rw [cost, dite_eq_right (by decide)]

@[simp] theorem cost_one (B : ℕ) : cost B 1 = 2 := by rw [cost, dite_eq_right (by decide)]

theorem cost_step (B : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    cost B n = roundCost B n + cost B ((n + 1) / 2) := by
  rw [cost, dite_eq_left hn]

/-- For fixed output width the total instruction count is linear in the initial tally. -/
theorem cost_le (B n : ℕ) : cost B n ≤ (B + 32) * (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hhalf : (n + 1) / 2 < n := by omega
      have hB : B * ((n + 1) / 2 + 1) + B ≤ B * (n + 1) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left B (by omega)
      rw [cost_step B hn]
      calc
        _ ≤ roundCost B n + (B + 32) * ((n + 1) / 2 + 1) :=
          Nat.add_le_add_left (ih _ hhalf) _
        _ ≤ (B + 32) * (n + 1) := by simp only [roundCost, Nat.add_mul]; omega
    · rw [cost, dite_eq_right hn]
      exact Nat.le_mul_of_pos_left _ (by omega)

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CompressionParameters
section
/-!
# Rounded compression and bucket exponents

Section 9.1 of *VP and VNP differ over every field* chooses the number of
compressor blocks and the sizes of the live and virtual transcript buckets
by rounding multiples of the binary logarithm of the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Number of compressor blocks used in §12. -/
noncomputable def blockCount (θ : ℝ) (n : ℕ) : ℕ := ⌊θ * Real.logb 2 n⌋₊

/-- Binary exponent of a transcript bucket. -/
noncomputable def bucketExponent (x : ℝ) (n : ℕ) : ℕ := ⌈x * Real.logb 2 n⌉₊

/-- The live group uses buckets of size `K`. -/
noncomputable def liveBucket (δ : ℝ) (n : ℕ) : ℕ := 2 ^ bucketExponent (1 - δ) n

/-- The virtual network uses buckets of size `K′`. -/
noncomputable def virtualBucket (n : ℕ) : ℕ := 2 ^ bucketExponent (1 / 4) n

/-- Comparing a rounded-down rational exponent requires only an integer power comparison. -/
theorem le_blockCount_ratio_iff {a b n k : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    k ≤ blockCount ((a : ℝ) / b) n ↔ 2 ^ (k * b) ≤ n ^ a := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ a := pow_pos (zero_lt_one.trans_le hn') _
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  rw [blockCount, Nat.le_floor_iff (mul_nonneg (by positivity) hlog), div_mul_eq_mul_div,
    le_div_iff₀ hb', ← Real.logb_pow, ← Nat.cast_mul,
    Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
  norm_cast

/-- Comparing a rounded-up rational exponent requires only an integer power comparison. -/
theorem bucketExponent_ratio_le_iff {a b n k : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    bucketExponent ((a : ℝ) / b) n ≤ k ↔ n ^ a ≤ 2 ^ (k * b) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ a := pow_pos (zero_lt_one.trans_le hn') _
  rw [bucketExponent, Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ hb',
    ← Real.logb_pow, ← Nat.cast_mul, Real.logb_le_iff_le_rpow (by norm_num) hpos,
    Real.rpow_natCast]
  norm_cast

/-- An executable integer formula for the number of compressor blocks. -/
theorem blockCount_ratio_eq {a b n : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    blockCount ((a : ℝ) / b) n = Nat.log 2 (n ^ a) / b := by
  apply eq_of_forall_le_iff
  intro k
  rw [le_blockCount_ratio_iff hb hn, Nat.le_div_iff_mul_le hb,
    Nat.le_log_iff_pow_le Nat.one_lt_two (pow_ne_zero _ (by omega))]

/-- An executable integer formula for the binary exponent of a transcript bucket. -/
theorem bucketExponent_ratio_eq {a b n : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    bucketExponent ((a : ℝ) / b) n = (Nat.clog 2 (n ^ a) + b - 1) / b := by
  apply eq_of_forall_ge_iff
  intro k
  rw [bucketExponent_ratio_le_iff hb hn, ← Nat.ceilDiv_eq_add_pred_div,
    ceilDiv_le_iff_le_mul hb, Nat.clog_le_iff_le_pow Nat.one_lt_two, Nat.mul_comm b k]

private theorem two_rpow_mul_logb (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ (x * Real.logb 2 y) = y ^ x := by
  rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_logb (by norm_num) (by norm_num) hy]

/-- Rounding a nonnegative bucket exponent upwards costs at most a factor of two. -/
theorem bucketExponent_bounds {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 1 ≤ n) :
    (n : ℝ) ^ x ≤ (2 : ℝ) ^ bucketExponent x n ∧
      (2 : ℝ) ^ bucketExponent x n ≤ 2 * (n : ℝ) ^ x := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hnonneg := mul_nonneg hx (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn')
  rw [← two_rpow_mul_logb x hnpos, bucketExponent, ← Real.rpow_natCast]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · calc
      _ ≤ (2 : ℝ) ^ (x * Real.logb 2 n + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hnonneg).le
      _ = _ := by rw [Real.rpow_add_one (by norm_num), mul_comm]

theorem liveBucket_bounds {δ : ℝ} {n : ℕ} (hδ : δ ≤ 1) (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 - δ) ≤ (liveBucket δ n : ℝ) ∧
      (liveBucket δ n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ) := by
  simpa [liveBucket] using bucketExponent_bounds (sub_nonneg.mpr hδ) hn

theorem virtualBucket_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (virtualBucket n : ℝ) ∧
      (virtualBucket n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  simpa [virtualBucket] using bucketExponent_bounds (by norm_num : 0 ≤ (1 / 4 : ℝ)) hn

/-- Rounding the number of blocks down costs at most a factor of two in
the compression estimate. -/
theorem inv_two_pow_blockCount (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 : ℝ) ^ blockCount θ n ≤ 2 * (n : ℝ) ^ (-θ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfloor := (Nat.lt_floor_add_one (θ * Real.logb 2 n)).le
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hfloor
  rw [two_rpow_mul_logb θ hn', Real.rpow_add_one (by norm_num), Real.rpow_natCast] at h
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
    (Real.rpow_pos_of_pos hn' θ), one_mul, mul_comm]
  exact h

/-- The growth of histories through all blocks fits the power slack fixed in §9.1. -/
theorem history_pow_blockCount_le {C₂ θ : ℝ} {n : ℕ} (hC : 1 ≤ C₂) (hθ : 0 ≤ θ)
    (hn : 1 ≤ n) (hexp : θ * Real.logb 2 C₂ ≤ 1 / 100) :
    C₂ ^ blockCount θ n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnonneg := mul_nonneg hθ (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn')
  rw [blockCount, ← Real.rpow_natCast]
  calc
    _ ≤ C₂ ^ (θ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le hC (Nat.floor_le hnonneg)
    _ = (2 : ℝ) ^ (Real.logb 2 C₂ * (θ * Real.logb 2 n)) := by
      rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hC)]
    _ = (n : ℝ) ^ (θ * Real.logb 2 C₂) := by
      rw [mul_left_comm, ← mul_assoc, two_rpow_mul_logb _ hnpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hexp

/-- The rational exponents of §9.1 can be chosen for every fixed per-block
growth constant from Theorem 7.1. -/
theorem exists_compression_exponents (C₂ : ℝ) (hC : 1 ≤ C₂) :
    ∃ θ δ : ℚ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < δ ∧ δ < θ / 10 ∧
      (θ : ℝ) * Real.logb 2 C₂ ≤ 1 / 100 := by
  have hlog := Real.logb_nonneg (b := 2) (by norm_num) hC
  have hpos : 0 < 1 + Real.logb 2 C₂ := by linarith
  have hb : 0 < min (1 / 100 : ℝ) ((1 / 100) / (1 + Real.logb 2 C₂)) :=
    lt_min (by norm_num) (div_pos (by norm_num) hpos)
  obtain ⟨θ, hθ, hθb⟩ := exists_rat_btwn hb
  obtain ⟨hsmall, hbudget⟩ := lt_min_iff.mp hθb
  have hθq : 0 < θ := Rat.cast_pos.mp hθ
  refine ⟨θ, θ / 20, hθq, ?_, div_pos hθq (by norm_num), ?_, ?_⟩
  · apply (Rat.cast_lt (K := ℝ)).mp
    simpa using hsmall
  · linarith
  · have hprod := (lt_div_iff₀ hpos).mp hbudget
    linarith

/-- The same fixed pair of rationals gives the required history bound at
every positive input length. -/
theorem exists_compression_budgets (C₂ : ℝ) (hC : 1 ≤ C₂) :
    ∃ θ δ : ℚ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < δ ∧ δ < θ / 10 ∧
      ∀ n : ℕ, 1 ≤ n → C₂ ^ blockCount (θ : ℝ) n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  obtain ⟨θ, δ, hθ, hθ', hδ, hδ', hlog⟩ := exists_compression_exponents C₂ hC
  exact ⟨θ, δ, hθ, hθ', hδ, hδ', fun _ hn =>
    history_pow_blockCount_le hC (Rat.cast_nonneg.mpr hθ.le) hn hlog⟩

/-- Every positive choice of the block exponent yields arbitrarily many blocks
at sufficiently large input lengths. -/
theorem tendsto_blockCount {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (blockCount θ) Filter.atTop Filter.atTop :=
  tendsto_nat_floor_atTop.comp (Filter.Tendsto.const_mul_atTop hθ
    ((Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp tendsto_natCast_atTop_atTop))

/-- An address multiplier at least the rounded lane demand per binary
logarithm supplies all lane bits required by the compressor blocks. -/
theorem laneBits_le_addressWidth {θ : ℝ} {b₀ B n : ℕ} (hθ : 0 ≤ θ) (hn : 1 ≤ n)
    (hB : ⌈(b₀ : ℝ) * θ⌉₊ ≤ B) :
    b₀ * blockCount θ n ≤ B * Nat.clog 2 n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  have hB' : (b₀ : ℝ) * θ ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hB)
  have hclog : Real.logb 2 n ≤ (Nat.clog 2 n : ℝ) := by
    rw [← Real.natCeil_logb_natCast 2 n]
    exact Nat.le_ceil _
  have hfloor : (blockCount θ n : ℝ) ≤ θ * Real.logb 2 n := Nat.floor_le (mul_nonneg hθ hlog)
  have h : (b₀ : ℝ) * (blockCount θ n : ℝ) ≤ (B : ℝ) * (Nat.clog 2 n : ℝ) := calc
    _ ≤ (b₀ : ℝ) * (θ * Real.logb 2 n) := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)
    _ = ((b₀ : ℝ) * θ) * Real.logb 2 n := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul hB' hclog hlog (Nat.cast_nonneg _)
  exact_mod_cast h

/-- Choosing the multiplier of the address width at least five ensures the
processor count dominates the fifth power used in the counter budget. -/
theorem pow_five_le_processorCount (n : ℕ) {B : ℕ} (hB : 5 ≤ B) :
    n ^ 5 ≤ 2 ^ (B * Nat.clog 2 n) := by
  calc
    n ^ 5 ≤ (2 ^ Nat.clog 2 n) ^ 5 := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two n) _
    _ = 2 ^ (5 * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hB)

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Compression
section
/-!
# Iterating the wire energy estimate

Equation (7.4) of *VP and VNP differ over every field* follows from the
energy estimate for one block and the geometric decrease in the number of
positions. The bound below gives the constant multiplying the initial
position count explicitly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open scoped BigOperators

/-- With positive wire masses of total one, the energy controls total width. -/
theorem widthSum_le_sqrtEnergy {Wire : Type*} [Fintype Wire]
    (width mass : Wire → ℝ) (hpos : ∀ e, 0 < mass e) (htotal : ∑ e, mass e = 1) :
    ∑ e, width e ≤ Real.sqrt (∑ e, width e ^ 2 / mass e) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ width (fun i _ => hpos i)
  simpa only [htotal, div_one] using h

/-- Multiplication by `4^i` makes the one-block estimates telescope. The term
from block `i` then has ratio `4/κ²` to the corresponding term from block
`i-1`. Only the estimates before the specified horizon are needed. -/
theorem scaledEnergy_le (L : ℕ → ℝ) (P c κ : ℝ) (T : ℕ)
    (hstep : ∀ i < T, L (i + 1) ≤ L i / 4 + c * (P / κ ^ i) ^ 2) :
    4 ^ T * L T ≤ L 0 + 4 * c * P ^ 2 * ∑ i ∈ Finset.range T, (4 / κ ^ 2) ^ i := by
  induction T with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hblock := mul_le_mul_of_nonneg_left (hstep t (Nat.lt_succ_self _))
      (by positivity : 0 ≤ (4 : ℝ) ^ (t + 1))
    have hpow : (κ ^ t) ^ 2 = (κ ^ 2) ^ t := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    refine hblock.trans (le_trans ?_ (add_le_add_left hprev _))
    rw [pow_succ, div_pow, div_pow, hpow]
    exact le_of_eq (by ring)

/-- Equation (7.4), with an error coefficient independent of the number
of blocks. Here `P / κ^i` is the position count at the start of block `i`. -/
theorem sqrtEnergy_le (L : ℕ → ℝ) {P c κ : ℝ} (T : ℕ)
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hκ : 2 < κ) (hinit : 0 ≤ L 0)
    (hstep : ∀ i < T, L (i + 1) ≤ L i / 4 + c * (P / κ ^ i) ^ 2) :
    Real.sqrt (L T) ≤ (Real.sqrt (L 0) + P * Real.sqrt (4 * c / (1 - 4 / κ ^ 2))) / 2 ^ T := by
  let r := 4 / κ ^ 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by
    apply (div_lt_iff₀ (by nlinarith : 0 < κ ^ 2)).mpr
    nlinarith [sq_nonneg (κ - 2)]
  have hsum : ∑ i ∈ Finset.range T, r ^ i ≤ 1 / (1 - r) := by
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hr hr')
  have hscaled := scaledEnergy_le L P c κ T hstep
  have hbound : 4 ^ T * L T ≤ L 0 + P ^ 2 * (4 * c / (1 - r)) := by
    calc
      _ ≤ L 0 + 4 * c * P ^ 2 * ∑ i ∈ Finset.range T, r ^ i := hscaled
      _ ≤ L 0 + 4 * c * P ^ 2 * (1 / (1 - r)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) _
      _ = _ := by ring
  have hs : 0 ≤ 4 * c / (1 - r) := div_nonneg (by positivity) (sub_nonneg.mpr hr'.le)
  change Real.sqrt (L T) ≤ (Real.sqrt (L 0) + P * Real.sqrt (4 * c / (1 - r))) / 2 ^ T
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, ← pow_mul, Nat.mul_comm T 2, pow_mul]
  norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  calc
    _ ≤ L 0 + P ^ 2 * (4 * c / (1 - r)) := hbound
    _ ≤ _ := by
      rw [add_sq, mul_pow, Real.sq_sqrt hinit, Real.sq_sqrt hs]
      linarith [mul_nonneg (Real.sqrt_nonneg (L 0))
        (mul_nonneg hP (Real.sqrt_nonneg (4 * c / (1 - r))))]

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CompressionBudget
section
/-!
# Communication budgets for a compressed pair of groups

Sections 12 and 13 of *VP and VNP differ over every field* compare the
compressed bit count and the number of external accesses with the budget
of a live group. All bounds below are uniform in the choice of compression
terms, with thresholds depending only on the fixed constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast; linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

/-- The live address exponent can be fixed after the polynomial preparation
exponent. The multiplicative constant and the polylogarithmic power may
still depend on the chosen address exponent. -/
theorem preparation_isLittleO_processors (A : ℕ → ℝ) (k : ℕ → ℕ) {e B : ℕ} (he : e < B) :
    (fun n : ℕ => A B * (n : ℝ) ^ e * (n.log2 + 1 : ℝ) ^ k B) =o[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (B * Nat.clog 2 n)) := by
  apply IsLittleO.of_bound
  intro ε hε
  have hsmall := eventually_absorb_polylog |A B| (k B) (show (e : ℝ) < B by exact_mod_cast he) hε
  filter_upwards [hsmall] with n h
  have hn : (n : ℝ) ^ B ≤ (2 : ℝ) ^ (B * Nat.clog 2 n) := by
    rw [Nat.mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) B
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_nonneg (by positivity : 0 ≤ (n.log2 + 1 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact (by simpa only [Real.rpow_natCast] using h : _ ≤ ε * (n : ℝ) ^ B).trans
    (mul_le_mul_of_nonneg_left hn hε.le)

/-- Equation (12.1) for every energy sequence satisfying the one-block recurrence.
`P` and `W` are the initial position count and width, and `R` is the live site count.
The eventual threshold is independent of these counts and the term choices. -/
theorem eventually_finalWidth_le {θ d c κ A B : ℝ} (hθ : 0 < θ) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hκ : 2 < κ) (hA : 0 ≤ A) (s t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R P W : ℕ) (L : ℕ → ℝ),
      (P : ℝ) ≤ A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s →
      (W : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t →
      0 ≤ L 0 → Real.sqrt (L 0) ≤ d * P * W →
      (∀ i < blockCount θ n, L (i + 1) ≤ L i / 4 + c * ((P : ℝ) / κ ^ i) ^ 2) →
      Real.sqrt (L (blockCount θ n)) ≤ (R : ℝ) * (n : ℝ) ^ (1 - θ / 2) := by
  let D := Real.sqrt (4 * c / (1 - 4 / κ ^ 2))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hterm₁ := eventually_absorb_polylog (2 * d * A * B) (s + t)
    (show 1 - θ < 1 - θ / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hterm₂ := eventually_absorb_polylog (2 * A * D) s
    (show 3 / 4 - θ < 1 - θ / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hterm₁, hterm₂, eventually_ge_atTop 1] with n h₁ h₂ hn
  intro R P W L hP hW hinit hstart hstep
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (Real.sqrt (L 0) + P * D) / 2 ^ blockCount θ n :=
      sqrtEnergy_le L _ (by positivity) hc hκ hinit hstep
    _ ≤ (d * P * W + P * D) * (2 * (n : ℝ) ^ (-θ)) := by
      rw [div_eq_mul_one_div]; gcongr; exact inv_two_pow_blockCount θ hn
    _ ≤ (d * (A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) *
          (B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t) +
          (A * R * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) * D) *
          (2 * (n : ℝ) ^ (-θ)) := by gcongr
    _ = (R : ℝ) * ((2 * d * A * B) * (n : ℝ) ^ (1 - θ) * (n.log2 + 1 : ℝ) ^ (s + t) +
          (2 * A * D) * (n : ℝ) ^ (3 / 4 - θ) * (n.log2 + 1 : ℝ) ^ s) := by
      rw [show (1 - θ) = (3 / 4 + 1 / 4) + (-θ) by ring, Real.rpow_add hnpos, Real.rpow_add hnpos,
        sub_eq_add_neg, Real.rpow_add hnpos, pow_add]
      ring
    _ ≤ (R : ℝ) * ((1/2) * (n : ℝ) ^ (1-θ/2) + (1/2) * (n : ℝ) ^ (1-θ/2)) := by gcongr
    _ = _ := by ring

/-- Proposition 13.1's external calls and probes use a vanishing fraction of
`R K`. The hypotheses separate the initial geometry, final bit count and the
per-path operation estimate from this asymptotic comparison. -/
theorem simulationCost_isLittleO {R P F work : ℕ → ℕ} {θ δ A C : ℝ} {s t : ℕ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 100) (hδ : δ < θ / 10) (hC : 0 ≤ C)
    (hP : ∀ᶠ n in atTop, (P n : ℝ) ≤ A * R n * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s)
    (hF : ∀ᶠ n in atTop, (F n : ℝ) ≤ R n * (n : ℝ) ^ (1 - θ / 2))
    (hwork : ∀ᶠ n in atTop, (work n : ℝ) ≤ C *
      (P n * (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ t + F n)) :
    (fun n => (work n : ℝ)) =o[atTop] (fun n => (R n : ℝ) * liveBucket δ n) := by
  apply IsLittleO.of_bound
  intro ε hε
  have hs := eventually_absorb_polylog (C * A) (s + t)
    (show 3 / 4 + 1 / 100 < 1 - δ by linarith) (half_pos hε)
  have hf := eventually_absorb_polylog C 0
    (show 1 - θ / 2 < 1 - δ by linarith) (half_pos hε)
  filter_upwards [hP, hF, hwork, hs, hf, eventually_ge_atTop 1] with n hpos hbits hcost hsmall hfinal hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [pow_zero, mul_one] at hfinal
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc
    _ ≤ _ := hcost
    _ ≤ C * (A * R n * (n : ℝ) ^ (3 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ s *
          (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ t + R n * (n : ℝ) ^ (1 - θ / 2)) := by gcongr
    _ = R n * ((C * A) * (n : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ (s + t) +
          C * (n : ℝ) ^ (1 - θ / 2)) := by rw [Real.rpow_add hnpos, pow_add]; ring
    _ ≤ R n * ((ε / 2) * (n : ℝ) ^ (1 - δ) + (ε / 2) * (n : ℝ) ^ (1 - δ)) := by gcongr
    _ = ε * ((R n : ℝ) * (n : ℝ) ^ (1 - δ)) := by ring
    _ ≤ _ := by gcongr; exact (liveBucket_bounds (by linarith : δ ≤ 1) hn).1

/-- Combine the wire-energy and operation estimates for an entire family of paths.
The final bit count is the sum of the actual final arc widths. Only the per-block
recurrence, initial envelopes, and accounting inequality for the simulated path
are required as input. -/
theorem pairSimulation_budget {Wire : ℕ → Type*} [∀ n, Fintype (Wire n)]
    (width : ∀ n, Wire n → ℕ) (mass : ∀ n, Wire n → ℝ)
    (hmass : ∀ᶠ n in atTop, ∀ e, 0 < mass n e) (hnorm : ∀ᶠ n in atTop, ∑ e, mass n e = 1)
    {R P W work : ℕ → ℕ} {L : ℕ → ℕ → ℝ} {θ δ d c κ A B C : ℝ} {s t k : ℕ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 100) (hδ : δ < θ / 10)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hκ : 2 < κ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hP : ∀ᶠ n in atTop, (P n : ℝ) ≤ A * R n * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s)
    (hW : ∀ᶠ n in atTop, (W n : ℝ) ≤ B * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t)
    (hinit : ∀ᶠ n in atTop, 0 ≤ L n 0 ∧ Real.sqrt (L n 0) ≤ d * P n * W n)
    (hstep : ∀ᶠ n in atTop, ∀ i < blockCount θ n,
      L n (i + 1) ≤ L n i / 4 + c * ((P n : ℝ) / κ ^ i) ^ 2)
    (hfinal : ∀ᶠ n in atTop, ∑ e, (width n e : ℝ) ^ 2 / mass n e ≤ L n (blockCount θ n))
    (hwork : ∀ᶠ n in atTop, (work n : ℝ) ≤ C *
      (P n * (n : ℝ) ^ (1 / 100 : ℝ) * (n.log2 + 1 : ℝ) ^ k + ↑(∑ e, width n e))) :
    (∀ᶠ n in atTop, (∑ e, (width n e : ℝ)) ≤ R n * (n : ℝ) ^ (1 - θ / 2)) ∧
    (fun n => (work n : ℝ)) =o[atTop] (fun n => (R n : ℝ) * liveBucket δ n) := by
  have hF : ∀ᶠ n in atTop, (∑ e, (width n e : ℝ)) ≤ R n * (n : ℝ) ^ (1 - θ / 2) := by
    filter_upwards [hP, hW, hinit, hstep, hfinal, hmass, hnorm,
      eventually_finalWidth_le (B := B) hθ hd hc hκ hA s t] with n hp hw hi hs hf hm hunit hbound
    exact (widthSum_le_sqrtEnergy (fun e => (width n e : ℝ)) (mass n) hm hunit).trans
      ((Real.sqrt_le_sqrt hf).trans (hbound (R n) (P n) (W n) (L n) hp hw hi.1 hi.2 hs))
  exact ⟨hF, simulationCost_isLittleO (F := fun n => ∑ e, width n e) hθ hθ' hδ hC hP
    (by simpa using hF) hwork⟩

/-- In a regular network with `P d` arcs of equal mass, bounding each width by `W`
bounds the initial square-root energy by `P d W`, also for an empty network. -/
theorem regularWire_sqrtEnergy_le {Wire : Type*} [Fintype Wire] (width : Wire → ℕ)
    {P d W : ℕ} (hcard : Fintype.card Wire = P * d) (hW : ∀ e, width e ≤ W) :
    Real.sqrt (∑ e, (width e : ℝ) ^ 2 / (1 / ((P : ℝ) * d))) ≤ (P : ℝ) * d * W := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _e : Wire, (W : ℝ) ^ 2 / (1 / ((P : ℝ) * d)) :=
      Finset.sum_le_sum fun e _ => by gcongr; exact_mod_cast hW e
    _ = _ := by simp [hcard, div_eq_mul_inv]; ring

/-- Field lengths and local monomial degrees satisfy the section 12 exponents
whenever the block growth bound is `C₂^T (W+1)`, with any fixed multiplier. -/
theorem eventually_fieldGrowth_le {θ C₂ A B : ℝ} (hθ : 0 ≤ θ) (hC : 1 ≤ C₂)
    (hexp : θ * Real.logb 2 C₂ ≤ 1 / 100) (hA : 0 ≤ A) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ,
      (W : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t →
      A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) ∧
      A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
  have hmain := eventually_absorb_polylog (A * (B + 1)) t
    (show (1/100 + 1/4 : ℝ) < 3/10 by norm_num) zero_lt_one
  filter_upwards [hmain, eventually_ge_atTop 1] with n hmain hn
  intro W hW
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hg : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n.log2 + 1 : ℝ) ^ t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn1 (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n.log2]))
  have hw : (W + 1 : ℝ) ≤ (B + 1) * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := by
    calc _ ≤ B * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t +
              (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := add_le_add hW hg
         _ = _ := by ring
  have hlen : A * C₂ ^ blockCount θ n * (W + 1 : ℝ) ≤ (n : ℝ) ^ (3/10 : ℝ) := calc
    _ ≤ A * (n : ℝ) ^ (1/100 : ℝ) * ((B + 1) * (n : ℝ) ^ (1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t) := by
      gcongr; exact history_pow_blockCount_le hC hθ hn hexp
    _ = A * (B + 1) * (n : ℝ) ^ (1/100 + 1/4 : ℝ) * (n.log2 + 1 : ℝ) ^ t := by
      rw [Real.rpow_add (zero_lt_one.trans_le hn1)]; ring
    _ ≤ _ := by simpa only [one_mul] using hmain
  exact ⟨hlen, hlen.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))⟩

/-- Fetching the incident bits and history descriptors at one final vertex fits
in a live bucket. The fixed number of counter updates may be included in `A`. -/
theorem eventually_burst_le {δ : ℝ} (hδ : δ ≤ 1 / 2) (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      A * ((n : ℝ) ^ (3/10 : ℝ) + (n : ℝ) ^ (1/100 : ℝ) * (n.log2 + 1 : ℝ) ^ k) ≤
        (n : ℝ) ^ (1/2 : ℝ) ∧ (n : ℝ) ^ (1/2 : ℝ) ≤ liveBucket δ n := by
  have h₁ := eventually_absorb_polylog A 0 (show (3/10 : ℝ) < 1/2 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)
  have h₂ := eventually_absorb_polylog A k (show (1/100 : ℝ) < 1/2 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n ha hb hn
  simp only [pow_zero, mul_one] at ha
  constructor
  · linarith only [ha, hb]
  · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans
      (liveBucket_bounds (by linarith) hn).1

/-- With `R ≥ n^5` the total increment from at most `P n^0.01` map occurrences
of degree at most `n^0.4` fits strictly below `R²`, the limit of a `2r`-bit counter. -/
theorem eventually_counter_lt (A : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ R P : ℕ, n ^ 5 ≤ R →
      (P : ℝ) ≤ A * R * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s →
      (P : ℝ) * (n : ℝ) ^ (1/100 : ℝ) * (n : ℝ) ^ (2/5 : ℝ) < (R : ℝ) ^ 2 := by
  have hsmall := eventually_absorb_polylog A s
    (show (3/4 + 1/100 + 2/5 : ℝ) < 4 by norm_num) zero_lt_one
  filter_upwards [hsmall, eventually_ge_atTop 2] with n hsmall hn
  intro R P hR hP
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hR' : (n : ℝ)^5 ≤ R := by exact_mod_cast hR
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans hn1
  have hpos : 0 < (R : ℝ) := (pow_pos hnpos 5).trans_le hR'
  calc
    _ ≤ (A * R * (n : ℝ) ^ (3/4 : ℝ) * (n.log2 + 1 : ℝ) ^ s) *
        (n : ℝ) ^ (1/100 : ℝ) * (n : ℝ) ^ (2/5 : ℝ) := by gcongr
    _ = (R : ℝ) * (A * (n : ℝ) ^ (3/4 + 1/100 + 2/5 : ℝ) * (n.log2 + 1 : ℝ) ^ s) := by
      rw [Real.rpow_add hnpos, Real.rpow_add hnpos]; ring
    _ ≤ (R : ℝ) * (n : ℝ) ^ (4 : ℕ) := by gcongr; simpa using hsmall
    _ < (R : ℝ) * (n : ℝ) ^ (5 : ℕ) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hn1 (by decide)) hpos
    _ ≤ _ := by rw [pow_two]; gcongr

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.OrderedParse
section
/-!
# Finite ordered parses

A parse of layer `d` has `d + 1` terminal occurrences. At a binary production, the
split records the layer of the left child, and the two state labels specify the roots
of the child parses. The root state of the entire parse is supplied by the grammar.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

universe u v

/-- Ordered binary parse with terminal variables, child states and fixed leaf count. -/
inductive OrderedParse (V : Type u) (H : Type v) : ℕ → Type (max u v) where
  | leaf (v : V) : OrderedParse V H 0
  | node {d : ℕ} (b : Fin (d + 1)) (i j : H)
      (left : OrderedParse V H b.val) (right : OrderedParse V H (d - b.val)) :
      OrderedParse V H (d + 1)

namespace OrderedParse

variable {V : Type u} {H : Type v}

/-- A parse in degree one is determined by its sole terminal. -/
def leafEquiv : OrderedParse V H 0 ≃ V where
  toFun | leaf v => v
  invFun := leaf
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Decompose a binary parse into its split, child states and ordered subtrees. -/
def nodeEquiv (d : ℕ) : OrderedParse V H (d + 1) ≃
    Σ b : Fin (d + 1), H × H × OrderedParse V H b.val × OrderedParse V H (d - b.val) where
  toFun | node b i j left right => ⟨b, i, j, left, right⟩
  invFun | ⟨b, i, j, left, right⟩ => node b i j left right
  left_inv t := by cases t; rfl
  right_inv _ := rfl

instance instFintype [Fintype V] [Fintype H] : (d : ℕ) → Fintype (OrderedParse V H d)
  | 0 => Fintype.ofEquiv _ leafEquiv.symm
  | d + 1 => by
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H b.val) := instFintype b.val
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H (d - b.val)) := instFintype (d - b.val)
    exact Fintype.ofEquiv _ (nodeEquiv d).symm
termination_by d => d
decreasing_by
  · exact b.isLt
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- Terminal word, read from left to right with multiplicity. -/
def leaves {d : ℕ} : OrderedParse V H d → List V
  | leaf v => [v]
  | node _ _ _ left right => leaves left ++ leaves right

@[simp] theorem length_leaves {d : ℕ} (t : OrderedParse V H d) :
    t.leaves.length = d + 1 := by
  induction t with
  | leaf => rfl
  | node b _ _ _ _ ih₁ ih₂ =>
    rw [leaves, List.length_append, ih₁, ih₂]
    have := b.isLt
    omega

end OrderedParse
end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseGrammar
section
/-!
# Graded parse tables for arithmetic circuits

Section 8.1 of *VP and VNP differ over every field* uses an ordered binary grammar to
record a homogeneous component of a circuit output. Here the layer index `d : Fin n`
represents degree `d.val + 1`. Each production has its own scalar, including a separate
scalar for each choice of terminal variable.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- Scalar labels on all terminals and ordered binary productions through degree `n`. -/
structure ParseGrammar (R V H : Type*) (n : ℕ) where
  /-- The scalar weight for emitting terminal variable `v` from state `h` in degree one. -/
  terminal : H → V → R
  /-- The scalar weight for a binary production at layer `d`, given its parent state, split and
  ordered child states. -/
  binary : (d : Fin n) → H → Fin d.val → H → H → R

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

/-- Layer of the left child at split `b`. Its degree is `b.val + 1`. -/
def leftDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨b.val, b.isLt.trans d.isLt⟩

/-- Layer of the right child. Its degree is the remaining `d.val - b.val`. -/
def rightDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨d.val - 1 - b.val, by have := b.isLt; have := d.isLt; omega⟩

theorem leftDegree_lt (d : Fin n) (b : Fin d.val) : (leftDegree d b).val < d.val :=
  b.isLt

theorem rightDegree_lt (d : Fin n) (b : Fin d.val) : (rightDegree d b).val < d.val := by
  change d.val - 1 - b.val < d.val
  have := b.isLt
  omega

theorem split_degrees (d : Fin n) (b : Fin d.val) :
    ((leftDegree d b).val + 1) + ((rightDegree d b).val + 1) = d.val + 1 := by
  change b.val + 1 + (d.val - 1 - b.val + 1) = d.val + 1
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

/-- Evaluate a grammar state as a formal polynomial by multiplying the two ordered
children of each binary production and summing over all productions. -/
noncomputable def eval (G : ParseGrammar R V H n) (d : Fin n) (h : H) : MvPolynomial V R :=
  if d.val = 0 then ∑ v, C (G.terminal h v) * X v
  else ∑ b, ∑ i, ∑ j,
    C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

theorem eval_terminal (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val = 0) (h : H) :
    G.eval d h = ∑ v, C (G.terminal h v) * X v := by
  rw [eval]; simp [hd]

theorem eval_binary (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val ≠ 0) (h : H) :
    G.eval d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j := by
  rw [eval]; simp [hd]

/-- The recursive evaluation agrees with every state table that satisfies the grammar
equations, simultaneously for all states and positive degrees through `n`. -/
theorem eval_eq_of_recurrence (G : ParseGrammar R V H n) (f : Fin n → H → MvPolynomial V R)
    (hterminal : ∀ d h, d.val = 0 → f d h = ∑ v, C (G.terminal h v) * X v)
    (hbinary : ∀ d h, d.val ≠ 0 → f d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * f (leftDegree d b) i * f (rightDegree d b) j)
    (d : Fin n) (h : H) : G.eval d h = f d h := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hterminal _ _ hd]
    · rw [eval_binary _ hd, hbinary _ _ hd]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih _ (leftDegree_lt d b) i, ih _ (rightDegree_lt d b) j]

/-- Every state polynomial is homogeneous in the input variables of its declared degree. -/
theorem eval_isHomogeneous (G : ParseGrammar R V H n) (d : Fin n) (h : H) :
    (G.eval d h).IsHomogeneous (d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hd]
      refine IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
      simpa using (isHomogeneous_C V (G.terminal h v)).mul (isHomogeneous_X R v)
    · rw [eval_binary _ hd]
      refine IsHomogeneous.sum _ _ _ fun b _ ↦ IsHomogeneous.sum _ _ _ fun i _ ↦
        IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      simpa [split_degrees] using
        ((isHomogeneous_C V (G.binary d h b i j)).mul (ih _ (leftDegree_lt d b) i)).mul
          (ih _ (rightDegree_lt d b) j)


variable (G : ParseGrammar R V H n)

/-- Multiply the terminal and internal scalar labels occurring in this ordered parse. -/
def weight (G : ParseGrammar R V H n) (d : Fin n) (h : H) (p : OrderedParse V H d.val) : R :=
  match d, p with
  | ⟨0, _⟩, .leaf v => G.terminal h v
  | ⟨k + 1, hk⟩, .node b i j l r =>
    G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_leaf (hn : 0 < n) (h : H) (v : V) :
    G.weight ⟨0, hn⟩ h (.leaf v) = G.terminal h v := by
  rw [weight]

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_node {k : ℕ} (hk : k + 1 < n) (h : H) (b : Fin (k + 1))
    (i j : H) (l : OrderedParse V H b.val) (r : OrderedParse V H (k - b.val)) :
    G.weight ⟨k + 1, hk⟩ h (.node b i j l r) =
      G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r := by
  rw [weight]

/-- Expansion of the state polynomial as a sum over the actual ordered parse trees.
The multiplicative terminal monomial reads the leaves in their left-to-right order. -/
theorem eval_eq_sum (d : Fin n) (h : H) :
    G.eval d h = ∑ p : OrderedParse V H d.val,
      C (G.weight d h p) * (p.leaves.map (X (R := R))).prod := by
  classical
  apply G.eval_eq_of_recurrence
    (fun d h ↦ ∑ p : OrderedParse V H d.val, C (G.weight d h p) * (p.leaves.map X).prod)
  · rintro ⟨d, hd⟩ h rfl
    rw [← (OrderedParse.leafEquiv (V := V) (H := H)).symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change C (G.weight ⟨0, hd⟩ h (.leaf v)) * (List.map X [v]).prod = _
    simp
  · rintro ⟨k, hk⟩ h hpos
    cases k with
    | zero => exact (hpos rfl).elim
    | succ k =>
      rw [← (OrderedParse.nodeEquiv (V := V) (H := H) k).symm.sum_comp]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change C (G.weight ⟨k+1, hk⟩ h (.node b i j l r)) *
        (List.map X (l.leaves ++ r.leaves)).prod = _
      simp only [weight_node, map_mul, List.map_append, List.prod_append]
      ac_rfl

/-- Evaluate the parse expansion with arbitrary terminal values and a change of scalars. -/
theorem eval₂_eq_sum {S : Type*} [CommSemiring S] (scalar : R →+* S) (input : V → S)
    (d : Fin n) (h : H) :
    eval₂Hom scalar input (G.eval d h) = ∑ p : OrderedParse V H d.val,
      scalar (G.weight d h p) * (p.leaves.map input).prod := by
  rw [G.eval_eq_sum]
  simp only [map_sum, map_mul, eval₂Hom_C, map_list_prod, List.map_map]
  simp [Function.comp_def]

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseIncidenceDefs
section
/-! # Local incidence conditions for ordered grammar parses

An event names a half-open interval of leaves by its starting offset and its length
minus one. A binary event requests precisely its two ordered child intervals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- A candidate production occurrence in an ordered parse, recording a leaf interval, the state
at its root and the production used there. -/
structure ParseEvent (V H : Type*) where
  /-- The zero-based offset of the first leaf in the occurrence. -/
  start : ℕ
  /-- The length of the occurrence's leaf interval minus one. -/
  layer : ℕ
  /-- The grammar state at the root of the occurrence. -/
  state : H
  /-- The terminal variable emitted by a leaf, or the left child's layer and the ordered pair
  of child states at a binary node. -/
  production : V ⊕ (ℕ × H × H)
  deriving DecidableEq

variable {V H : Type*}

/-- A terminal has one leaf. A binary split has two positive child lengths. -/
def ParseEvent.WellFormed (e : ParseEvent V H) : Prop :=
  match e.production with
  | .inl _ => e.layer = 0
  | .inr (b, _, _) => b < e.layer

/-- An occurrence matches a requested interval and state when its start, layer and root state
agree with all three arguments. -/
def ParseEvent.Matches (e : ParseEvent V H) (l d : ℕ) (h : H) : Prop :=
  e.start = l ∧ e.layer = d ∧ e.state = h

/-- A binary occurrence requests its two ordered child intervals and their states. A terminal
occurrence has no child requests. -/
def ParseEvent.Requests (e : ParseEvent V H) (l d : ℕ) (h : H) : Prop :=
  match e.production with
  | .inl _ => False
  | .inr (b, i, j) => (l = e.start ∧ d = b ∧ h = i) ∨
      (l = e.start + b + 1 ∧ d = e.layer - b - 1 ∧ h = j)

/-- Exactly one production at every occupied interval, with the designated root and
both children of each binary production. Every other event has an incoming request. -/
structure IsParseTable (T : Finset (ParseEvent V H)) (l d : ℕ) (h : H) : Prop where
  root : ∃ e ∈ T, e.Matches l d h
  typed : ∀ e ∈ T, e.WellFormed
  unique : ∀ e ∈ T, ∀ f ∈ T, e.start = f.start → e.layer = f.layer → e = f
  children : ∀ e ∈ T, ∀ l d h, e.Requests l d h → ∃ f ∈ T, f.Matches l d h
  parent : ∀ e ∈ T, e.Matches l d h ∨ ∃ f ∈ T, f.Requests e.start e.layer e.state

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEvents
section
/-! # Canonical interval tables of ordered parses -/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.OrderedParse

variable {V H : Type*} {d : ℕ}

/-- The occurrence at the root interval, including its production choice. -/
def rootEvent : {d : ℕ} → OrderedParse V H d → ℕ → H → ParseEvent V H
  | _, .leaf v, l, h => ⟨l, 0, h, .inl v⟩
  | _ + 1, .node (d := d) b i j _ _, l, h => ⟨l, d + 1, h, .inr (b.val, i, j)⟩

@[simp] theorem rootEvent_matches (t : OrderedParse V H d) (l : ℕ) (h : H) :
    (t.rootEvent l h).Matches l d h := by cases t <;> exact ⟨rfl, rfl, rfl⟩

open scoped Classical

/-- Include the root and concatenate the two children in their leaf intervals. -/
noncomputable def events : {d : ℕ} → OrderedParse V H d → ℕ → H → Finset (ParseEvent V H)
  | _, .leaf v, l, h => {(.leaf v : OrderedParse V H 0).rootEvent l h}
  | _, .node b i j left right, l, h =>
    insert ((.node b i j left right : OrderedParse V H _).rootEvent l h)
      (left.events l i ∪ right.events (l + b.val + 1) j)

@[simp] theorem rootEvent_mem (t : OrderedParse V H d) (l : ℕ) (h : H) :
    t.rootEvent l h ∈ t.events l h := by cases t <;> simp [events]

/-- Every occupied interval is contained in the leaf interval of its ancestor. -/
theorem event_bounds (t : OrderedParse V H d) (l : ℕ) (h : H) {e : ParseEvent V H}
    (he : e ∈ t.events l h) : l ≤ e.start ∧ e.start + e.layer ≤ l + d := by
  induction t generalizing l h with
  | leaf v =>
    simp only [events, Finset.mem_singleton] at he
    subst e
    simp [rootEvent]
  | node b i j left right ih₁ ih₂ =>
    simp only [events, Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | h₁ | h₂
    · simp [rootEvent]
    · have := ih₁ l i h₁
      have := b.isLt
      omega
    · have := ih₂ (l + b.val + 1) j h₂
      have := b.isLt
      omega

/-- The left and right subtrees have disjoint occurrences. -/
theorem disjoint_childEvents {k : ℕ} (b : Fin (k + 1)) (i j : H)
    (left : OrderedParse V H b.val) (right : OrderedParse V H (k - b.val)) (l : ℕ) :
    Disjoint (left.events l i) (right.events (l + b.val + 1) j) := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  have := left.event_bounds l i h₁
  have := right.event_bounds (l + b.val + 1) j h₂
  omega

theorem rootEvent_notMem_children {k : ℕ} (b : Fin (k + 1)) (i j : H)
    (left : OrderedParse V H b.val) (right : OrderedParse V H (k - b.val)) (l : ℕ) (h : H) :
    (.node b i j left right : OrderedParse V H _).rootEvent l h ∉
      left.events l i ∪ right.events (l + b.val + 1) j := by
  intro he
  rcases Finset.mem_union.mp he with he | he
  · have := left.event_bounds l i he
    simp only [rootEvent] at this
    have := b.isLt
    omega
  · have := right.event_bounds (l + b.val + 1) j he
    simp only [rootEvent] at this
    omega

end ParseGrammar.OrderedParse

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEventBounds
section
/-! # Finite Boolean coordinates for ordered parse occurrences

The coordinates bound the start, layer and binary split independently. This rectangular
index set includes candidate productions which may be ruled out by the local grammar
conditions. Its cardinality is polynomial in the degree cutoff and the alphabet sizes.
A Boolean word specifies a finite table by its characteristic function on these coordinates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- An occurrence fits the coordinate table if all its numerical fields are below `D`. -/
def ParseEvent.Bounded {V H : Type*} (e : ParseEvent V H) (D : ℕ) : Prop :=
  e.start < D ∧ e.layer < D ∧ match e.production with
    | .inl _ => True
    | .inr (b, _, _) => b < D

theorem ParseEvent.bounded_of_wellFormed {V H : Type*} (e : ParseEvent V H)
    (h : e.WellFormed) {D : ℕ} (hs : e.start < D) (hl : e.layer < D) : e.Bounded D := by
  refine ⟨hs, hl, ?_⟩
  cases hp : e.production with
  | inl v => trivial
  | inr s =>
    rcases s with ⟨b, i, j⟩
    have hb : b < e.layer := by simpa [ParseEvent.WellFormed, hp] using h
    exact hb.trans hl

/-- A candidate event has an interval, parent state and either a terminal or a split
together with the two ordered child states. -/
abbrev EventCode (V H : Type*) (D : ℕ) :=
  Fin D × Fin D × H × (V ⊕ (Fin D × H × H))

namespace EventCode

variable {V H : Type*} {D : ℕ}

/-- Decode a candidate event by taking the natural values of its start, layer and binary split
indices. -/
def event (c : EventCode V H D) : ParseEvent V H :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.map id (fun (b, i, j) => (b.val, i, j))⟩

theorem event_bounded (c : EventCode V H D) : c.event.Bounded D := by
  rcases c with ⟨l, d, h, v | ⟨b, i, j⟩⟩
  · exact ⟨l.isLt, d.isLt, trivial⟩
  · exact ⟨l.isLt, d.isLt, b.isLt⟩

/-- The coordinate tuple is recovered from the natural-valued event and its bounds. -/
def ofEvent (e : ParseEvent V H) (he : e.Bounded D) : EventCode V H D :=
  (⟨e.start, he.1⟩, ⟨e.layer, he.2.1⟩, e.state, match hp : e.production with
    | .inl v => .inl v
    | .inr (b, i, j) => .inr (⟨b, by simpa [hp] using he.2.2⟩, i, j))

@[simp] theorem event_ofEvent (e : ParseEvent V H) (he : e.Bounded D) :
    (ofEvent e he).event = e := by
  rcases e with ⟨l, d, h, v | ⟨b, i, j⟩⟩ <;> rfl

@[simp] theorem ofEvent_event (c : EventCode V H D) : ofEvent c.event (event_bounded c) = c := by
  rcases c with ⟨l, d, h, v | ⟨b, i, j⟩⟩ <;> rfl

/-- The bijection between event codes with indices in `Fin D` and parse events whose start,
layer and binary split are below `D`. -/
def boundedEquiv : EventCode V H D ≃ {e : ParseEvent V H // e.Bounded D} where
  toFun c := ⟨c.event, c.event_bounded⟩
  invFun e := ofEvent e.1 e.2
  left_inv := ofEvent_event
  right_inv e := Subtype.ext (event_ofEvent e.1 e.2)

theorem event_injective : Function.Injective (event (V := V) (H := H) (D := D)) :=
  fun _ _ h => boundedEquiv.injective (Subtype.ext h)

variable (V H) [Fintype V] [Fintype H] (D : ℕ)

theorem card : Fintype.card (EventCode V H D) =
    D * D * Fintype.card H * (Fintype.card V + D * Fintype.card H * Fintype.card H) := by
  simp [EventCode, Nat.mul_assoc]

/-- Enumerate the rectangular coordinate set with a single finite address. -/
noncomputable def enumerate (i : Fin (Fintype.card (EventCode V H D))) : ParseEvent V H :=
  event ((Fintype.equivFin (EventCode V H D)).symm i)

theorem enumerate_injective : Function.Injective (enumerate V H D) :=
  event_injective.comp (Fintype.equivFin _).symm.injective

theorem enumerate_bounded (i : Fin (Fintype.card (EventCode V H D))) :
    (enumerate V H D i).Bounded D := event_bounded _

theorem exists_enumerate_iff (e : ParseEvent V H) :
    (∃ i, enumerate V H D i = e) ↔ e.Bounded D := by
  constructor
  · rintro ⟨i, rfl⟩
    exact enumerate_bounded V H D i
  · intro he
    refine ⟨Fintype.equivFin _ (ofEvent e he), ?_⟩
    simp [enumerate]

/-- Table of all occurrences whose enumerated Boolean flags are set. -/
noncomputable def selected (x : Fin (Fintype.card (EventCode V H D)) → Bool) :
    Finset (ParseEvent V H) := by
  classical
  exact (Finset.univ.filter (fun i => x i = true)).image (enumerate V H D)

theorem mem_selected (x : Fin (Fintype.card (EventCode V H D)) → Bool) (e : ParseEvent V H) :
    e ∈ selected V H D x ↔ ∃ i, x i = true ∧ enumerate V H D i = e := by
  classical
  simp [selected]

@[simp] theorem enumerate_mem_selected (x : Fin (Fintype.card (EventCode V H D)) → Bool)
    (i : Fin (Fintype.card (EventCode V H D))) :
    enumerate V H D i ∈ selected V H D x ↔ x i = true := by
  rw [mem_selected]
  constructor
  · rintro ⟨j, hj, h⟩
    exact (enumerate_injective V H D h) ▸ hj
  · exact fun hi => ⟨i, hi, rfl⟩

/-- Boolean words and bounded occurrence tables are in bijection, without additional
bits for unused events or auxiliary witnesses. -/
noncomputable def selectedEquiv : (Fin (Fintype.card (EventCode V H D)) → Bool) ≃
    {T : Finset (ParseEvent V H) // ∀ e ∈ T, e.Bounded D} := by
  classical
  exact {
    toFun := fun x => ⟨selected V H D x, fun e he =>
      let ⟨i, _, hi⟩ := (mem_selected V H D x e).mp he
      hi ▸ enumerate_bounded V H D i⟩
    invFun := fun T i => decide (enumerate V H D i ∈ T.1)
    left_inv := fun x => by
      funext i
      simp
    right_inv := fun T => by
      apply Subtype.ext
      ext e
      rw [mem_selected]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simpa using hi
      · intro he
        obtain ⟨i, hi⟩ := (exists_enumerate_iff V H D e).mpr (T.2 e he)
        exact ⟨i, by simpa [hi] using he, hi⟩ }

@[simp] theorem selectedEquiv_apply (x : Fin (Fintype.card (EventCode V H D)) → Bool) :
    (selectedEquiv V H D x).1 = selected V H D x := rfl

end EventCode
end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEventValidity
section
/-! # Local incidence validity of an ordered parse tree

Each non-root occurrence is requested by its parent, and each binary occurrence
requests exactly the roots of its two ordered subtrees. Their disjoint leaf
intervals give uniqueness at every occupied interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.OrderedParse

variable {V H : Type*}

private theorem node_unique [DecidableEq V] [DecidableEq H] {r : ParseEvent V H}
    {L R : Finset (ParseEvent V H)} {l d b : ℕ} {i j : H}
    (hl : IsParseTable L l b i) (hr : IsParseTable R (l + b + 1) (d - b) j)
    (hrl : r.layer = d + 1) (hb : b ≤ d)
    (boundsL : ∀ e ∈ L, e.start + e.layer ≤ l + b ∧ e.layer ≤ b)
    (boundsR : ∀ e ∈ R, l + b + 1 ≤ e.start ∧ e.layer ≤ d - b) :
    ∀ e ∈ insert r (L ∪ R), ∀ f ∈ insert r (L ∪ R),
      e.start = f.start → e.layer = f.layer → e = f := by
  intro e he f hf hs hd
  simp only [Finset.mem_insert, Finset.mem_union] at he hf
  rcases he with rfl | he | he <;> rcases hf with rfl | hf | hf
  · rfl
  · have := (boundsL f hf).2
    omega
  · have := (boundsR f hf).2
    omega
  · have := (boundsL e he).2
    omega
  · exact hl.unique e he f hf hs hd
  · have := (boundsL e he).1
    have := (boundsR f hf).1
    omega
  · have := (boundsR e he).2
    omega
  · have := (boundsR e he).1
    have := (boundsL f hf).1
    omega
  · exact hr.unique e he f hf hs hd

private theorem table_node {V H : Type*} [DecidableEq V] [DecidableEq H]
    {L R : Finset (ParseEvent V H)} {l d b : ℕ} {h i j : H}
    (hb : b ≤ d) (hl : IsParseTable L l b i) (hr : IsParseTable R (l + b + 1) (d - b) j)
    (boundsL : ∀ e ∈ L, e.start + e.layer ≤ l + b ∧ e.layer ≤ b)
    (boundsR : ∀ e ∈ R, l + b + 1 ≤ e.start ∧ e.layer ≤ d - b) :
    IsParseTable (insert ⟨l, d + 1, h, .inr (b, i, j)⟩ (L ∪ R)) l (d + 1) h := by
  let r : ParseEvent V H := ⟨l, d + 1, h, .inr (b, i, j)⟩
  let T := insert r (L ∪ R)
  have rootMem : r ∈ T := Finset.mem_insert_self _ _
  have leftSub : L ⊆ T := fun _ he => Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
  have rightSub : R ⊆ T := fun _ he => Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
  have splitMem (e : ParseEvent V H) (he : e ∈ T) : e = r ∨ e ∈ L ∨ e ∈ R := by
    simpa only [T, Finset.mem_insert, Finset.mem_union] using he
  have req (x k : ℕ) (a : H) : r.Requests x k a ↔
      (x = l ∧ k = b ∧ a = i) ∨ (x = l + b + 1 ∧ k = d - b ∧ a = j) := by
    simp only [r, ParseEvent.Requests, show d + 1 - b - 1 = d - b by omega]
  refine ⟨⟨r, rootMem, ⟨rfl, rfl, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases splitMem e he with rfl | he | he
    · exact Nat.lt_succ_of_le hb
    · exact hl.typed e he
    · exact hr.typed e he
  · exact node_unique hl hr rfl hb boundsL boundsR
  · intro e he x k a ha
    rcases splitMem e he with rfl | he | he
    · rcases (req x k a).mp ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨f, hf, hm⟩ := hl.root
        exact ⟨f, leftSub hf, hm⟩
      · obtain ⟨f, hf, hm⟩ := hr.root
        exact ⟨f, rightSub hf, hm⟩
    · obtain ⟨f, hf, hm⟩ := hl.children e he x k a ha
      exact ⟨f, leftSub hf, hm⟩
    · obtain ⟨f, hf, hm⟩ := hr.children e he x k a ha
      exact ⟨f, rightSub hf, hm⟩
  · intro e he
    rcases splitMem e he with rfl | he | he
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · right
      rcases hl.parent e he with hm | ⟨f, hf, hm⟩
      · exact ⟨r, rootMem, (req _ _ _).mpr (Or.inl hm)⟩
      · exact ⟨f, leftSub hf, hm⟩
    · right
      rcases hr.parent e he with hm | ⟨f, hf, hm⟩
      · exact ⟨r, rootMem, (req _ _ _).mpr (Or.inr hm)⟩
      · exact ⟨f, rightSub hf, hm⟩

/-- The interval occurrences of an ordered parse satisfy all local table conditions. -/
theorem events_isParseTable {V H : Type*} {d : ℕ} (t : OrderedParse V H d) (l : ℕ) (h : H) :
    IsParseTable (t.events l h) l d h := by
  classical
  induction t generalizing l h with
  | leaf v =>
    let r := (leaf v : OrderedParse V H 0).rootEvent l h
    have mem {e : ParseEvent V H} (he : e ∈ (leaf v).events l h) : e = r := by
      simpa only [events, Finset.mem_singleton] using he
    refine ⟨⟨r, rootEvent_mem _ _ _, rootEvent_matches _ _ _⟩, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [mem he]
      rfl
    · intro e he f hf _ _
      exact (mem he).trans (mem hf).symm
    · intro e he x k a ha
      rw [mem he] at ha
      exact False.elim ha
    · intro e he
      rw [mem he]
      exact Or.inl (rootEvent_matches _ _ _)
  | node b i j left right ih₁ ih₂ =>
    apply table_node (Nat.le_of_lt_succ b.isLt) (ih₁ l i) (ih₂ (l + b.val + 1) j)
    · intro e he
      have := left.event_bounds l i he
      omega
    · intro e he
      have := right.event_bounds (l + b.val + 1) j he
      omega

end ParseGrammar.OrderedParse

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseIncidence
section
/-! # Reconstructing ordered parses from their incidence tables

Starting at a selected event, follow the two child requests to build a parse. Child
layers decrease strictly. Conversely, every selected event has a chain of parents
ending at the root. This rules out disconnected selections and makes the encoding
parsimonious.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

variable {V H : Type*}

private theorem exists_subtree {T : Finset (ParseEvent V H)}
    (htyped : ∀ e ∈ T, e.WellFormed)
    (hchildren : ∀ e ∈ T, ∀ l d h, e.Requests l d h → ∃ f ∈ T, f.Matches l d h)
    (d l : ℕ) (h : H) (hex : ∃ e ∈ T, e.Matches l d h) :
    ∃ t : OrderedParse V H d, t.events l h ⊆ T := by
  classical
  induction d using Nat.strong_induction_on generalizing l h with
  | h d ih =>
    obtain ⟨⟨l', d', h', rule⟩, he, hm⟩ := hex
    obtain ⟨rfl, rfl, rfl⟩ := hm
    have hform := htyped _ he
    rcases rule with v | ⟨b, i, j⟩
    · change d' = 0 at hform
      subst d'
      exact ⟨.leaf v, by simpa [OrderedParse.events, OrderedParse.rootEvent] using he⟩
    · change b < d' at hform
      cases d' with
      | zero => omega
      | succ k =>
        let left := hchildren _ he l' b i (Or.inl ⟨rfl, rfl, rfl⟩)
        have rlayer : k + 1 - b - 1 = k - b := by omega
        let right := hchildren _ he (l' + b + 1) (k - b) j (Or.inr ⟨rfl, rlayer.symm, rfl⟩)
        obtain ⟨t₁, ht₁⟩ := ih b hform l' i left
        obtain ⟨t₂, ht₂⟩ := ih (k - b) (by change k - b < k + 1; omega) (l' + b + 1) j right
        refine ⟨.node ⟨b, hform⟩ i j t₁ t₂, ?_⟩
        simpa [OrderedParse.events, OrderedParse.rootEvent] using
          (Finset.insert_subset_iff.mpr ⟨he, Finset.union_subset ht₁ ht₂⟩)

private theorem subtree_unique {T : Finset (ParseEvent V H)}
    (hunique : ∀ e ∈ T, ∀ f ∈ T, e.start = f.start → e.layer = f.layer → e = f)
    {d : ℕ} (t u : OrderedParse V H d) (l : ℕ) (h : H)
    (ht : t.events l h ⊆ T) (hu : u.events l h ⊆ T) : t = u := by
  classical
  induction t generalizing l h with
  | leaf v =>
    cases u with
    | leaf w =>
      have eq := hunique _ (ht (OrderedParse.rootEvent_mem _ _ _)) _
        (hu (OrderedParse.rootEvent_mem _ _ _)) rfl rfl
      have hv := congrArg ParseEvent.production eq
      simpa [OrderedParse.rootEvent] using hv
  | @node k b i j left right ih₁ ih₂ =>
    cases u with
    | node b' i' j' left' right' =>
      have eq := hunique _ (ht (OrderedParse.rootEvent_mem _ _ _)) _
        (hu (OrderedParse.rootEvent_mem _ _ _)) rfl rfl
      have hs := congrArg ParseEvent.production eq
      simp only [OrderedParse.rootEvent, Sum.inr.injEq, Prod.mk.injEq] at hs
      obtain ⟨hb, rfl, rfl⟩ := hs
      have hb' : b = b' := Fin.ext hb
      subst b'
      simp only [OrderedParse.events, Finset.insert_subset_iff, Finset.union_subset_iff] at ht hu
      rw [ih₁ left' l i ht.2.1 hu.2.1, ih₂ right' (l + b.val + 1) j ht.2.2 hu.2.2]

private theorem requested_layer_lt {e : ParseEvent V H} (hw : e.WellFormed)
    {l d : ℕ} {h : H} (hr : e.Requests l d h) : d < e.layer := by
  rcases e with ⟨l', d', h', v | ⟨b, i, j⟩⟩
  · exact hr.elim
  · change b < d' at hw
    obtain ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ := hr <;> dsimp <;> omega

/-- If two locally valid tables have the same root and one is contained in the other,
they coincide. Ascending parent links ends at the root because the table is finite. -/
private theorem eq_of_valid_subset {S T : Finset (ParseEvent V H)} {l d : ℕ} {h : H}
    (hS : IsParseTable S l d h) (hT : IsParseTable T l d h) (hst : S ⊆ T) : S = T := by
  classical
  apply Finset.Subset.antisymm hst
  intro e he
  induction e using (measure fun e : ParseEvent V H ↦ T.sup ParseEvent.layer - e.layer).wf.induction with
  | h e ih =>
    rcases hT.parent e he with hr | ⟨f, hf, hreq⟩
    · obtain ⟨g, hg, hgr⟩ := hS.root
      exact (hT.unique _ (hst hg) _ he (hgr.1.trans hr.1.symm) (hgr.2.1.trans hr.2.1.symm)) ▸ hg
    · have hlt := requested_layer_lt (hT.typed f hf) hreq
      have hmax := Finset.le_sup (f := ParseEvent.layer) hf
      have hparent : f ∈ S := ih f (by change T.sup ParseEvent.layer - f.layer < T.sup ParseEvent.layer - e.layer; omega) hf
      obtain ⟨g, hg, hgm⟩ := hS.children f hparent _ _ _ hreq
      exact (hT.unique _ (hst hg) _ he hgm.1 hgm.2.1) ▸ hg

/-- Local incidence tests give exactly one ordered parse, with one event for each
terminal or binary production occurrence. -/
theorem IsParseTable.existsUnique_parse {T : Finset (ParseEvent V H)} {l d : ℕ} {h : H}
    (hT : IsParseTable T l d h) : ∃! t : OrderedParse V H d, t.events l h = T := by
  obtain ⟨t, ht⟩ := exists_subtree hT.typed hT.children d l h hT.root
  have heq : t.events l h = T := eq_of_valid_subset (t.events_isParseTable l h) hT ht
  refine ⟨t, heq, fun u hu ↦ subtree_unique hT.unique u t l h ?_ ht⟩
  rw [hu]

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseCoefficients
section
/-!
# Extracting squarefree coefficients of parse products

In §8.1 of *VP and VNP differ over every field*, each queried monomial uses each
of its variables once. A product gate partitions those variables between its two
ordered children. For a product of linear forms this amounts to assigning each
leaf one queried variable, using every queried variable exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {σ ι κ R : Type*} [CommSemiring R]

/-- The exponent vector of the squarefree monomial supported on `s`. -/
noncomputable def squarefreeDegree (s : Finset σ) : σ →₀ ℕ :=
  ∑ j ∈ s, Finsupp.single j 1

@[simp] theorem squarefreeDegree_apply [DecidableEq σ] (s : Finset σ) (j : σ) :
    squarefreeDegree s j = if j ∈ s then 1 else 0 := by
  simp [squarefreeDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

@[simp] theorem support_squarefreeDegree (s : Finset σ) : (squarefreeDegree s).support = s := by
  classical
  ext j
  by_cases hj : j ∈ s <;> simp [Finsupp.mem_support_iff, hj]

private theorem split_squarefreeDegree [DecidableEq σ] {s : Finset σ} {a b : σ →₀ ℕ}
    (h : a + b = squarefreeDegree s) :
    a.support ⊆ s ∧ squarefreeDegree a.support = a ∧ squarefreeDegree (s \ a.support) = b := by
  have hj (j : σ) : a j + b j = if j ∈ s then 1 else 0 := by
    simpa using DFunLike.congr_fun h j
  refine ⟨?_, Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
  · intro j hj'
    have hnon := Finsupp.mem_support_iff.mp hj'
    by_contra hjs
    simpa [hjs, hnon] using hj j
  · simp only [squarefreeDegree_apply, Finsupp.mem_support_iff]
    have := hj j
    split at this <;> split <;> omega
  · simp only [squarefreeDegree_apply, Finset.mem_sdiff, Finsupp.mem_support_iff]
    have := hj j
    by_cases hjs : j ∈ s <;> simp [hjs] at this ⊢ <;> (try split_ifs) <;> omega

/-- The coefficient at a squarefree monomial of a product is a sum over subsets.
The first factor uses exactly that subset and the second factor uses its complement. -/
theorem coeff_mul_squarefree [DecidableEq σ] (p q : MvPolynomial σ R) (s : Finset σ) :
    (p * q).coeff (squarefreeDegree s) =
      ∑ t ∈ s.powerset, p.coeff (squarefreeDegree t) * q.coeff (squarefreeDegree (s \ t)) := by
  rw [coeff_mul]
  symm
  refine Finset.sum_bij (fun t _ ↦ (squarefreeDegree t, squarefreeDegree (s \ t)))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht
    apply Finset.mem_antidiagonal.mpr
    apply Finsupp.ext
    intro j
    by_cases hjt : j ∈ t
    · simp [hjt, Finset.mem_powerset.mp ht hjt]
    · simp [hjt]
  · intro t _ u _ h
    simpa using congrArg (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ x.1.support) h
  · rintro ⟨a,b⟩ h
    obtain ⟨hsub, ha, hb⟩ := split_squarefreeDegree (Finset.mem_antidiagonal.mp h)
    exact ⟨a.support, Finset.mem_powerset.mpr hsub, Prod.ext ha hb⟩

private theorem assignment_degree_eq_iff [Fintype ι] (s : Finset σ) (f : ι → σ) :
    (∑ i, Finsupp.single (f i) 1) = squarefreeDegree s ↔
      ∃ e : ι ≃ ↥s, ∀ i, (e i : σ) = f i := by
  classical
  constructor
  · intro h
    have hcount (j : σ) :
        (Finset.univ.filter (fun i ↦ f i = j)).card = if j ∈ s then 1 else 0 := by
      have hj := DFunLike.congr_fun h j
      simpa [squarefreeDegree_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] using hj
    have hmem (i : ι) : f i ∈ s := by
      by_contra hnot
      have hzero : (Finset.univ.filter (fun k ↦ f k = f i)).card = 0 := by
        simpa [hnot] using hcount (f i)
      have hempty := Finset.card_eq_zero.mp hzero
      have hi : i ∈ Finset.univ.filter (fun k ↦ f k = f i) := by simp
      simp [hempty] at hi
    have hone (j : ↥s) : ∃! i, f i = j.val := by
      have hc : (Finset.univ.filter (fun i ↦ f i = j.val)).card = 1 := by
        simpa [j.property] using hcount j.val
      simpa using Finset.card_eq_one_iff_existsUnique.mp hc
    let g (i : ι) : ↥s := ⟨f i, hmem i⟩
    have hb : Function.Bijective g := by
      constructor
      · intro a b hab
        exact (hone (g b)).unique (congrArg Subtype.val hab) rfl
      · intro j
        obtain ⟨i, hi⟩ := (hone j).exists
        exact ⟨i, Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective g hb, fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩
    simp_rw [← he]
    calc
      ∑ i, Finsupp.single ((e i).val) 1 =
          ∑ j : ↥s, Finsupp.single j.val 1 :=
        e.sum_comp (fun j ↦ Finsupp.single j.val (1 : ℕ))
      _ = squarefreeDegree s := by
        simpa only [squarefreeDegree, Finset.attach_eq_univ] using
          Finset.sum_attach s (fun j ↦ Finsupp.single j (1 : ℕ))

/-- A squarefree coefficient of a product of linear forms is the sum of the
weights of all bijections from the factors to the selected variables. -/
theorem coeff_prod_linearForms [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (s : Finset σ) (a : ι → σ → R) :
    (∏ i, ∑ j, C (a i j) * X j).coeff (squarefreeDegree s) =
      ∑ e : ι ≃ ↥s, ∏ i, a i (e i).val := by
  classical
  simp_rw [C_mul_X_eq_monomial]
  rw [Fintype.prod_sum, coeff_sum]
  simp_rw [← monomial_sum_prod, coeff_monomial]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (e : ι ≃ ↥s) _ ↦ fun i ↦ (e i).val)
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (assignment_degree_eq_iff _ _).mpr
      ⟨e, fun _ ↦ rfl⟩⟩
  · intro e _ e' _ h
    exact Equiv.ext fun i ↦ Subtype.ext (congrFun h i)
  · intro f hf
    obtain ⟨e, he⟩ := (assignment_degree_eq_iff s f).mp (Finset.mem_filter.mp hf).2
    exact ⟨e, Finset.mem_univ _, funext he⟩
  · intro _ _
    rfl

/-- Indexed form of the leaf-bijection rule in §8.1. The query is an embedding,
so every chosen variable occurs once even when a leaf could choose any variable
of the ambient polynomial ring. -/
theorem coeff_prod_linearForms_query [Fintype σ] [Fintype ι] [Fintype κ]
    [DecidableEq σ] [DecidableEq ι] [DecidableEq κ] (query : κ ↪ σ) (a : ι → σ → R) :
    (∏ i, ∑ j, C (a i j) * X j).coeff (∑ j, Finsupp.single (query j) 1) =
      ∑ e : ι ≃ κ, ∏ i, a i (query (e i)) := by
  let s := Finset.univ.map query
  have hd : squarefreeDegree s = ∑ j, Finsupp.single (query j) 1 := by
    simp [s, squarefreeDegree]
  rw [← hd, coeff_prod_linearForms]
  let u : κ ≃ ↥(Finset.univ : Finset κ) :=
    ⟨fun j ↦ ⟨j, Finset.mem_univ j⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e := u.trans (Finset.equivMap query Finset.univ)
  exact ((Equiv.equivCongr (Equiv.refl ι) e).sum_comp
    (fun f : ι ≃ ↥s ↦ ∏ i, a i (f i).val)).symm

end VPVNP
end Computability
end OAI
end
