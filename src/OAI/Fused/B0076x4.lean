-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0005x0
import Mathlib.Algebra.BigOperators.Group.List.Basic
import OAI.Fused.B0009x0
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.Fused.B0026
import OAI.Fused.B0021

-- SOURCE OAI.Computability.BorderVNP.TeamBlocks
section
/-!
# Scheduling the instructions of a team in Lemma 7.1

A processor consumes the longest initial segment fitting its own block. An instruction costs
one tick plus the length of its burst, with zero additional cost for an ordinary instruction.
The payload can include the instruction's private choices and its signed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Team

open VPVNP.RAMBuckets (cost cost_append cost_eq_zero_iff)

variable {α : Type*}

/-- Take the longest prefix whose total charge fits the available ticks. -/
def splitBlock (burst : α → ℕ) : ℕ → List α → List α × List α
  | _, [] => ([], [])
  | h, a :: xs => if 1 + burst a ≤ h then
      let rest := splitBlock burst (h - (1 + burst a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- A processor executes its prefix in full, handing off only when the next call would overflow. -/
def MaximalBlock (burst : α → ℕ) (h : ℕ) (front tail : List α) : Prop :=
  cost burst front ≤ h ∧ ∀ a xs, tail = a :: xs → h < cost burst front + (1 + burst a)

/-- Splitting a block preserves the path and meets both local handoff tests. -/
theorem splitBlock_spec (burst : α → ℕ) (h : ℕ) (xs : List α) :
    let p := splitBlock burst h xs
    p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := by
  induction xs generalizing h with
  | nil => exact ⟨rfl, Nat.zero_le _, by simp [splitBlock]⟩
  | cons a xs ih =>
    by_cases fits : 1 + burst a ≤ h
    · simp only [splitBlock, fits, ↓reduceIte, List.cons_append]
      obtain ⟨hf, hc, ht⟩ := ih (h - (1 + burst a))
      refine ⟨congrArg (List.cons a) hf, ?_, ?_⟩
      · simp only [cost]; omega
      · intro b ys hy
        have := ht b ys hy
        simp only [cost]; omega
    · simp only [splitBlock, fits, ↓reduceIte, List.nil_append]
      refine ⟨trivial, Nat.zero_le _, ?_⟩
      intro b ys e
      cases e
      simpa only [cost, Nat.zero_add] using Nat.lt_of_not_ge fits

/-- The local handoff tests force the split, including at a halt or an exact boundary. -/
theorem MaximalBlock.eq_splitBlock {burst : α → ℕ} {h : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) :
    splitBlock burst h (front ++ tail) = (front, tail) := by
  induction front generalizing h with
  | nil =>
    cases tail with
    | nil => rfl
    | cons a xs =>
      have stop := valid.2 a xs rfl
      simp only [cost, Nat.zero_add] at stop
      simp [splitBlock, Nat.not_le.mpr stop]
  | cons a front ih =>
    obtain ⟨bound, stop⟩ := valid
    simp only [cost] at bound stop
    have fits : 1 + burst a ≤ h := by omega
    have tailValid : MaximalBlock burst (h - (1 + burst a)) front tail := by
      refine ⟨by omega, ?_⟩
      intro b ys eq
      have := stop b ys eq
      omega
    simp [splitBlock, fits, ih tailValid]

/-- A nonhalting handoff leaves at most the maximum burst length unused. -/
theorem MaximalBlock.idle_le {burst : α → ℕ} {h maxBurst : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) (hne : tail ≠ [])
    (bounded : ∀ a ∈ tail, burst a ≤ maxBurst) : h - cost burst front ≤ maxBurst := by
  cases tail with
  | nil => contradiction
  | cons a xs =>
    have hs := valid.2 a xs rfl
    have hb := bounded a (List.mem_cons_self ..)
    omega

/-- Partition a path among consecutive processors, filling empty blocks after a halt. -/
def teamBlocks (burst : α → ℕ) (h : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | r + 1, xs => let p := splitBlock burst h xs
                 p.1 :: teamBlocks burst h r p.2

/-- The local stop rule holds at every processor boundary. -/
def ValidBlocks (burst : α → ℕ) (h : ℕ) : List (List α) → Prop
  | [] => True
  | front :: rest => MaximalBlock burst h front rest.flatten ∧ ValidBlocks burst h rest

@[simp] theorem teamBlocks_length (burst : α → ℕ) (h r : ℕ) (xs : List α) :
    (teamBlocks burst h r xs).length = r := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => simp [teamBlocks, ih]

/-- Every path below the effective tick capacity fits, with all private choices preserved. -/
theorem teamBlocks_spec (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    (teamBlocks burst h r xs).flatten = xs ∧ ValidBlocks burst h (teamBlocks burst h r xs) := by
  induction r generalizing xs with
  | zero =>
    have he := (cost_eq_zero_iff burst xs).mp (by simpa using cap)
    subst xs; exact ⟨rfl, trivial⟩
  | succ r ih =>
    let p := splitBlock burst h xs
    obtain ⟨hflat, hblock⟩ : p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := splitBlock_spec ..
    have htail (a) (ha : a ∈ p.2) : burst a ≤ maxBurst :=
      bounded a (hflat ▸ List.mem_append_right _ ha)
    have restCap : cost burst p.2 ≤ r * (h - maxBurst) := by
      by_cases empty : p.2 = []
      · simp [empty, cost]
      · have idle := hblock.idle_le empty htail
        have total : cost burst p.1 + cost burst p.2 = cost burst xs := by rw [← cost_append, hflat]
        rw [Nat.succ_mul] at cap
        omega
    obtain ⟨flat, valid⟩ := ih p.2 htail restCap
    change p.1 ++ (teamBlocks burst h r p.2).flatten = xs ∧
      MaximalBlock burst h p.1 (teamBlocks burst h r p.2).flatten ∧ _
    rw [flat]; exact ⟨hflat, hblock, valid⟩

/-- The boundary tests uniquely recover the partition from its full path. -/
theorem ValidBlocks.eq_teamBlocks {burst : α → ℕ} {h : ℕ} {blocks : List (List α)}
    (valid : ValidBlocks burst h blocks) : teamBlocks burst h blocks.length blocks.flatten = blocks := by
  induction blocks with
  | nil => rfl
  | cons front rest ih =>
    obtain ⟨hb, hr⟩ := valid
    simp [teamBlocks, hb.eq_splitBlock, ih hr]

/-- Existence and uniqueness of the team schedule at the tick bound of Lemma 7.1. -/
theorem existsUnique_teamBlocks (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    ∃! blocks : List (List α), blocks.length = r ∧ blocks.flatten = xs ∧ ValidBlocks burst h blocks := by
  refine ⟨teamBlocks burst h r xs, ⟨teamBlocks_length .., teamBlocks_spec burst h maxBurst r xs bounded cap⟩, ?_⟩
  rintro bs ⟨hlen, hflat, valid⟩
  simpa [hlen, hflat] using valid.eq_teamBlocks.symm

/-- Multiplying local path weights in execution order preserves the global path weight. -/
theorem prod_block_weights {M : Type*} [Monoid M] (weight : α → M)
    {blocks : List (List α)} {xs : List α} (flat : blocks.flatten = xs) :
    (blocks.map (fun block => (block.map weight).prod)).prod = (xs.map weight).prod := by
  subst xs
  induction blocks with
  | nil => rfl
  | cons front rest ih => simp [ih]

end Team

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamScales
section
/-!
# Team and processor sizes in the border diagonal

Equations (7.1) and (7.2) of *An explicit VNP family requires superpolynomial
border circuit size over every field* fix the epochs and the external communication
budget. The scale estimates here include the rounding of every processor's time block
in Lemma 7.1. Thresholds for the input length are uniform in the team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Epochs in the shortening and packing procedure. -/
noncomputable def epochs (τ : ℝ) (n : ℕ) : ℕ := VPVNP.Compression.blockCount τ n

/-- Integral bit count at a real exponent. -/
noncomputable def width (n : ℕ) (e : ℝ) : ℕ := ⌊(n : ℝ) ^ e⌋₊

/-- Equation (7.1), with pack multiplicity `K` and initial batch `⌊n^α⌋`. -/
noncomputable def teams (α τ : ℝ) (K n : ℕ) : ℕ := width n α * K ^ epochs τ n

/-- Allowed bit-network volume in (7.2). -/
noncomputable def volume (τ : ℝ) (r n : ℕ) : ℝ := r * (n : ℝ) ^ (1 + τ / 20)

/-- External communication budget in (7.2), with `ξ = τ/5`. -/
noncomputable def exterior (ξ : ℝ) (r n : ℕ) : ℕ := r * width n (1 - ξ)

/-- Width of each processor's literal. -/
noncomputable def literal (α : ℝ) (n : ℕ) : ℕ := width n (1 - α / 3)

/-- Direct physical width from each processor to its counterpart on another team. -/
noncomputable def link (ξ : ℝ) (R n : ℕ) : ℕ := width n (1 - ξ) / R

/-- One processor's time block in the proof of Lemma 7.1. -/
noncomputable def block (ξ : ℝ) (n : ℕ) : ℕ := width n (1 - ξ / 3)

/-- Logical tick limit in Lemma 7.1, rounded after multiplying by the team size. -/
noncomputable def ticks (ξ : ℝ) (r n : ℕ) : ℕ := ⌊(r : ℝ) * (n : ℝ) ^ (1 - ξ / 2)⌋₊

/-- The initial cube dimension and selector tolerance can be fixed before choosing
the host geometry or the processor length. -/
theorem exists_cube_dimension :
    ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧
      100 * (2 * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) + η) < 1 / 10 ^ 6 := by
  refine ⟨64, 1 / 10 ^ 10, by norm_num, ?_⟩
  have hpow : ((2 : ℝ) ^ (64 : ℕ)) ^ (-1 / 2 : ℝ) = ((2 : ℝ) ^ (32 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  rw [hpow]
  norm_num

/-- Rational choices of the two shortening scales in §7.1, with `β = 1/10`.
Here `G` is the combined per-epoch growth constant inside the binary logarithm. -/
theorem exists_epoch_scales (a : ℕ) (ha : 0 < a) {G : ℝ} (hG : 1 ≤ G) :
    ∃ α τ : ℚ, 0 < α ∧ α < (1 / 10) / (10 ^ 5 * a) ∧ 0 < τ ∧ τ < α / 100 ∧
      (τ : ℝ) * Real.logb 2 G < (α : ℝ) / 10 := by
  let α : ℚ := (1 / 10) / (2 * 10 ^ 5 * a)
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hα : 0 < α := by dsimp [α]; positivity
  have hαsmall : α < (1 / 10) / (10 ^ 5 * a) := by
    dsimp [α]
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith
  have hαr : 0 < (α : ℝ) := by exact_mod_cast hα
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hG
  have hden : 0 < 1 + Real.logb 2 G := by linarith
  obtain ⟨τ, hτ, hbounds⟩ := exists_rat_btwn (lt_min (show 0 < (α : ℝ) / 100 by positivity)
    (div_pos (show 0 < (α : ℝ) / 10 by positivity) hden))
  have ⟨ht, hg⟩ := lt_min_iff.mp hbounds
  refine ⟨α, τ, hα, hαsmall, Rat.cast_pos.mp hτ, ?_, ?_⟩
  · exact_mod_cast ht
  · have := (lt_div_iff₀ hden).mp hg
    linarith

/-- A bound for any multiplicative growth factor after the rounded number of epochs. -/
theorem epoch_growth_le {k τ e : ℝ} {n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (he : τ * Real.logb 2 k ≤ e) : k ^ epochs τ n ≤ (n : ℝ) ^ e := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  rw [epochs, VPVNP.Compression.blockCount, ← Real.rpow_natCast]
  calc
    _ ≤ k ^ (τ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le hk
      (Nat.floor_le (mul_nonneg hτ (Real.logb_nonneg (by norm_num) hn')))
    _ = (n : ℝ) ^ (τ * Real.logb 2 k) := by
      nth_rw 1 [← Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1)
        (zero_lt_one.trans_le hk)]
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        show Real.logb 2 k * (τ * Real.logb 2 n) = Real.logb 2 n * (τ * Real.logb 2 k) by ring,
        Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' he

/-- The number of teams is at most `n^(2α)` even with the integer roundings. -/
theorem teams_le {α τ : ℝ} {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (hα : τ * Real.logb 2 K ≤ α) :
    (teams α τ K n : ℝ) ≤ (n : ℝ) ^ (2 * α) := by
  rw [teams, width, Nat.cast_mul, Nat.cast_pow, two_mul, Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))]
  exact mul_le_mul (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
    (epoch_growth_le (by exact_mod_cast hK) hn hτ hα) (by positivity) (by positivity)

/-- Dividing the exterior budget among all other teams cannot exceed it. -/
theorem exterior_links_le (ξ : ℝ) (R n : ℕ) : (R - 1) * link ξ R n ≤ width n (1 - ξ) :=
  (Nat.mul_le_mul_right _ (Nat.sub_le R 1)).trans (Nat.mul_div_le _ _)

/-- Each exterior link retains the indicated power of the input length. -/
theorem link_lower {ξ e : ℝ} {R n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    (hRe : (R : ℝ) ≤ (n : ℝ) ^ e) :
    width n (1 - ξ - e) ≤ link ξ R n := by
  rw [link, Nat.le_div_iff_mul_le hR, width, width]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (n : ℝ) ^ (1 - ξ - e) * (n : ℝ) ^ e := mul_le_mul
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) hRe (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- Literal, optional pin field, and physical exterior fields give at most three blocks
of initialization records per processor. -/
theorem input_fields_le {α ξ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hα : ξ ≤ α)
    (R : ℕ) : 2 * literal α n + (R - 1) * link ξ R n ≤ 3 * block ξ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : ∀ {a b : ℝ}, a ≤ b → width n a ≤ width n b :=
    fun hab => Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' hab)
  have ht : literal α n ≤ block ξ n := hw (by linarith)
  have hl := (exterior_links_le ξ R n).trans (hw (show 1 - ξ ≤ 1 - ξ / 3 by linarith))
  change _ ≤ 3 * width n (1 - ξ / 3)
  change literal α n ≤ width n (1 - ξ / 3) at ht
  omega

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- The team can schedule the logical tick budget despite unused ticks at each handoff.
The length threshold is independent of `r`, including a one-processor team. -/
theorem eventually_ticks_fit {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
      ticks ξ r n < r * (block ξ n - width n (1 / 2)) := by
  have hbig : 0 < 1 - ξ / 3 := by linarith
  filter_upwards [eventually_rpow_gap (show 1 - ξ / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap (show 1 / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap hbig 4] with n htime hidle hround
  rw [Real.rpow_zero, mul_one] at hround
  have hround' := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - ξ / 3))
  have hidle' := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 / 2))
  change (width n (1 / 2) : ℝ) ≤ _ at hidle'
  change _ < (block ξ n : ℝ) + 1 at hround'
  have hpos := Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)
  have hslack : (n : ℝ) ^ (1 - ξ / 2) + width n (1 / 2) < block ξ n := by linarith
  have hle : width n (1 / 2) ≤ block ξ n := by
    exact_mod_cast (show (width n (1 / 2) : ℝ) ≤ block ξ n by linarith)
  intro r hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht := Nat.floor_le (mul_nonneg hr'.le hpos)
  change (ticks ξ r n : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (1 - ξ / 2) at ht
  have hfit := ht.trans_lt (mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr hslack) hr')
  rwa [← Nat.cast_sub hle, ← Nat.cast_mul, Nat.cast_lt] at hfit

/-- For any fixed number of literal fields, all their deliveries are eventually
smaller than the exterior budget, uniformly in the team size. -/
theorem eventually_literals_le {α ξ : ℝ} (h : ξ < α / 3) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, c * r * literal α n ≤ exterior ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1 - α / 3 < 1 - ξ by linarith) c] with n hn
  have hc : c * literal α n ≤ width n (1 - ξ) := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left
      (Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - α / 3)))
      (by positivity : 0 ≤ (c : ℝ))).trans hn
  intro r
  simpa [exterior, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left r hc

/-- With a positive pack exponent the team graph eventually contains arbitrarily
many vertices. This ensures there are intermediate teams for physical relay routing. -/
theorem eventually_many_teams {α : ℝ} (hα : 0 < α) (τ : ℝ) {K : ℕ} (hK : 0 < K) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ teams α τ K n := by
  have h := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (m : ℝ)] with n hn
  exact (Nat.le_floor hn).trans (Nat.le_mul_of_pos_right _ (pow_pos hK _))

/-- Rounded binary logarithm for address lengths and fixed powers of index overhead. -/
noncomputable def logWidth (r n : ℕ) : ℕ := ⌈Real.logb 2 (2 * (n : ℝ) * r)⌉₊

/-- Choose the exponent of the admissible team size after fixing all logarithmic costs.
The estimate includes the rounding needed to store the words. In §7.1 one uses
`γ = Δ/100` and the largest of the finitely many total degrees of these costs. -/
theorem exists_polylog_budget (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ((logWidth r n : ℝ) ^ D) ≤ (n : ℝ) ^ γ := by
  let ω : ℝ := γ / (2 * ((D : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hbudget : 2 * ω * D ≤ γ := by
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have heq : ω * (2 * ((D : ℝ) + 1)) = γ := div_mul_cancel₀ γ hden.ne'
    linarith
  have hlog := ((isLittleO_log_rpow_atTop hω).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  refine ⟨ω, hω, ?_⟩
  filter_upwards [hlog, eventually_rpow_gap (show ω < 2 * ω by linarith) 4,
    eventually_ge_atTop 1] with n hl hlarge hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnω : 1 ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' hω.le
  have hl' : Real.logb 2 n ≤ (n : ℝ) ^ ω := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le ω), mul_comm] using hl
  intro r hr hrmax
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos := zero_lt_one.trans_le hr'
  have hrl : Real.logb 2 r ≤ (n : ℝ) ^ ω :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hrpos).mpr hrmax
  have hnn : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hnn)
  change (logWidth r n : ℝ) < Real.logb 2 (2 * (n : ℝ) * r) + 1 at hlr
  rw [Real.logb_mul (by positivity) hrpos.ne', Real.logb_mul (by norm_num) hnpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlr
  have hwidth : (logWidth r n : ℝ) ≤ (n : ℝ) ^ (2 * ω) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (2 * ω)) ^ D := pow_le_pow_left₀ (by positivity) hwidth D
    _ = (n : ℝ) ^ ((2 * ω) * D) := by
      rw [Real.rpow_mul hnpos.le (2 * ω) (D : ℝ), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hbudget

/-- All fixed multiples of the per-processor sorting traffic eventually fit in
`n` physical inputs, for the *same* positive exponent `ω`. This includes both
the word size and the bitonic layer count in the fixed power `D`. -/
theorem eventually_sorting_links (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → c * block ξ n * logWidth r n ^ D ≤ n := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 6 by positivity)
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hpoly, eventually_rpow_gap (show 1 - ξ / 3 + ξ / 6 < 1 by linarith) c,
    eventually_ge_atTop 1] with n hp hgap hn
  intro r hr hrmax
  have hblock := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 3))
  have hlocal := mul_le_mul hblock (hp r hr hrmax) (by positivity) (by positivity)
  change (block ξ n : ℝ) * (logWidth r n : ℝ) ^ D ≤ _ at hlocal
  rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))] at hlocal
  rw [Real.rpow_one] at hgap
  have htotal := (mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (c : ℝ))).trans hgap
  rw [← mul_assoc] at htotal
  exact_mod_cast htotal

end TeamScales

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedPotential
section
/-! # Charged cables after repeated shortening

Proposition 7.2 divides the cost in (6.1) by the number of original copies represented by a
pack. The maximum normalized potential then halves at each epoch up to an additive term
proportional to the initial site count. The resulting bound is uniform in the batch size,
even when that size grows as a stretched exponential in the processor length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- Iterating the per-original-copy version of (6.1). -/
theorem normalized_potential_le (I : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (T : ℕ)
    (step : ∀ j < T, I (j + 1) ≤ I j / 2 + A) :
    I T ≤ I 0 / 2 ^ T + 2 * A := by
  induction T with
  | zero => simp; linarith
  | succ T ih =>
    have hj := ih (fun j h => step j (by omega))
    calc
      _ ≤ I T / 2 + A := step T (by omega)
      _ ≤ (I 0 / 2 ^ T + 2 * A) / 2 + A := by linarith
      _ = _ := by rw [pow_succ]; ring

/-- A positive gap between exponents absorbs constants even when the target power is rounded
to an integral processor width. -/
theorem eventually_le_rounded_width {a b ε : ℝ} (hab : a < b) (hb : 0 < b) (hε : 0 < ε)
    (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a ≤ ε * width n b := by
  have hgap := VPVNP.Compression.eventually_absorb_polylog A 0 hab
    (show 0 < ε / 2 by positivity)
  have hbig := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hgap, hbig] with n hn hn'
  simp only [pow_zero, mul_one] at hn
  have hf := Nat.lt_floor_add_one ((n : ℝ) ^ b)
  change _ < (width n b : ℝ) + 1 at hf
  change 2 ≤ (n : ℝ) ^ b at hn'
  exact hn.trans (by nlinarith [mul_nonneg hε.le (show 0 ≤ 2 * (width n b : ℝ) - (n : ℝ)^b by linarith)])

/-- The charged width per original copy is little-o of the exterior budget in (7.2).
The integer epoch count is rounded down and the exterior capacity is rounded down before it is
multiplied by the number of processors. `A` bounds the initial routing overhead and `B`
includes the fixed multiple of the initial site count. -/
theorem eventually_charged_width {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 2) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (A B ε : ℝ), 0 ≤ A → 0 ≤ B → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
    ∀ I : ℕ → ℝ,
      I 0 ≤ A * volume τ r n * (logWidth r n : ℝ) ^ D →
      (∀ j < epochs τ n, I (j + 1) ≤ I j / 2 + B * r * (n : ℝ) ^ (9 / 10 : ℝ)) →
      I (epochs τ n) ≤ ε * exterior (τ / 5) r n := by
  obtain ⟨ω, hω, hlog⟩ := exists_polylog_budget D (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, ?_⟩
  intro A B ε hA hB hε
  have hex : 0 < 1 - τ / 5 := by linarith
  have hpart := eventually_le_rounded_width
    (show (1 + τ / 20 + τ / 2000) + (-τ) < 1 - τ / 5 by linarith) hex
    (show 0 < ε / 2 by positivity) (2 * A)
  have hsites := eventually_le_rounded_width (show 9 / 10 < 1 - τ / 5 by linarith) hex
    (show 0 < ε / 2 by positivity) (2 * B)
  filter_upwards [hlog, hpart, hsites, eventually_ge_atTop 1] with n hl h1 h2 hn
  intro r hr hr' I hstart hstep
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcharged : I 0 / (2 : ℝ) ^ epochs τ n ≤ (r : ℝ) * (ε / 2 * width n (1 - τ / 5)) := by
    calc
      _ = I 0 * (1 / (2 : ℝ) ^ epochs τ n) := by ring
      _ ≤ (A * (r * (n : ℝ) ^ (1 + τ / 20)) * (n : ℝ) ^ (τ / 2000)) *
          (2 * (n : ℝ) ^ (-τ)) := by
        apply mul_le_mul _ (VPVNP.Compression.inv_two_pow_blockCount τ hn) (by positivity)
          (by positivity)
        exact hstart.trans (mul_le_mul_of_nonneg_left (hl r hr hr') (by unfold volume; positivity))
      _ = (r : ℝ) * ((2 * A) * (n : ℝ) ^ ((1 + τ / 20 + τ / 2000) + (-τ))) := by
        rw [Real.rpow_add hp (1 + τ / 20 + τ / 2000) (-τ), Real.rpow_add hp (1 + τ / 20) (τ / 2000)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum := (normalized_potential_le I (by positivity) (epochs τ n) hstep).trans
    (add_le_add hcharged le_rfl)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r : ℝ) by positivity)
  simp only [exterior, Nat.cast_mul]
  linarith only [hsum, h2']

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScales
section
/-!
# Numerical room for the cube balancing and packet schedule

The alphabet ceiling, the fixed packet block, and the sparse list operations
in Section 8 use the same `n` as the processor scales in Section 7. The
bounds below are eventual in `n`, uniformly for the multiplicities in the paper.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Filter

/-- The alphabet size in Section 8.1. -/
noncomputable def alphabet (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3*α)⌉₊

/-- The number of full product labels. -/
noncomputable def labelCount (α : ℝ) (a n : ℕ) : ℕ := (alphabet α n)^a

/-- Any fixed power of the product-label count fits the prescribed exponent
with a small allowance for the alphabet rounding. -/
theorem eventually_labelCount_power {α : ℝ} (hα : 0 < α) (a k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (labelCount α a n : ℝ)^k ≤ (n : ℝ)^(4*α*a*k) := by
  filter_upwards [TeamScales.eventually_rpow_gap (show 3*α < 4*α by linarith) 2,
    eventually_ge_atTop 1] with n hg hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ)^(3*α) := Real.one_le_rpow hn' (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(3*α) by positivity)
  have h : (alphabet α n : ℝ) ≤ (n:ℝ)^(4*α) := by unfold alphabet; linarith
  calc
    _ ≤ (((n:ℝ)^(4*α))^a)^k := by unfold labelCount; push_cast; gcongr
    _ = _ := by
      rw [← Real.rpow_natCast _ a, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]

/-- The explicit variance estimate fits the squared slack in Lemma 8.2,
uniformly for every larger total volume and every smaller cell incidence cap. -/
theorem eventually_balancing_slack {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (hgap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W M : ℝ), (n:ℝ)^(1-ξ)/2 ≤ W →
      0 ≤ M → M ≤ (n:ℝ)^(1/4 : ℝ) →
      let Z : ℝ := labelCount α a n
      Z^2*(4*W*M) + Z*(W*M) ≤ (W/Z^2)^2 := by
  filter_upwards [eventually_labelCount_power hα a 6, TeamScales.eventually_rpow_gap hgap 10,
    eventually_ge_atTop 1] with n hZ hg hn
  intro W M hW hM hMn Z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 1 ≤ alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn' _)
  have hone : 1 ≤ Z := by change (1 : ℝ) ≤ ((alphabet α n)^a : ℕ); exact_mod_cast one_le_pow₀ ha
  have hzp : 0 < Z := zero_lt_one.trans_le hone
  have hw0 : 0 ≤ W := (by positivity : 0 ≤ (n:ℝ)^(1-ξ)/2).trans hW
  have hcombined : 5*Z^6*M ≤ W := by
    have h1 : 10*Z^6*M ≤ (n:ℝ)^(1-ξ) := by
      apply le_trans _ hg
      calc
        _ ≤ 10*((n:ℝ)^(4*α*a*(6:ℕ)))*(n:ℝ)^(1/4 : ℝ) := by gcongr
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; congr 2; push_cast; ring
    linarith only [h1,hW]
  have h5 : Z^5 ≤ Z^6 := pow_le_pow_right₀ hone (by decide)
  have hM5 := mul_le_mul_of_nonneg_right h5 hM
  have hc : (4*Z^6*M + Z^5*M)*W ≤ W*W :=
    mul_le_mul_of_nonneg_right (by linarith only [hcombined,hM5]) hw0
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hc]

/-- The sparse work expression in Lemma 8.2 includes two descriptor factors,
ten label factors, and a `polylog(nr)` budget bounded by `n^γ`. -/
theorem eventually_balancing_work {α γ : ℝ} (hα : 0 < α) (a : ℕ) (K : ℝ)
    (hK : 0 ≤ K) (hgap : 9/10 + 2/100 + 40*α*a + γ < 95/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V H : ℝ), 0 ≤ r → 0 ≤ V → V ≤ K*r*(n:ℝ)^(9/10 : ℝ) →
      0 ≤ H → H ≤ (n:ℝ)^γ →
      V*(n:ℝ)^(2/100 : ℝ)*(labelCount α a n : ℝ)^10*H < r*(n:ℝ)^(95/100 : ℝ) ∨ r = 0 := by
  filter_upwards [eventually_labelCount_power hα a 10,
    TeamScales.eventually_rpow_gap hgap (K+1), eventually_ge_atTop 1] with n hZ hg hn
  intro r V H hr hV hVK hH hHn
  rcases hr.eq_or_lt with hr0 | hr0
  · exact Or.inr hr0.symm
  left
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let e := (9/10 + 2/100 + 40*α*a + γ : ℝ)
  calc
    _ ≤ (K*r*(n:ℝ)^(9/10 : ℝ))*(n:ℝ)^(2/100 : ℝ)*
        (n:ℝ)^(4*α*a*(10:ℕ))*(n:ℝ)^γ := by gcongr
    _ = r*(K*(n:ℝ)^e) := by
      have he : e = 9/10 + 2/100 + 4*α*a*(10:ℕ) + γ := by dsimp [e]; ring
      rw [he, Real.rpow_add hn', Real.rpow_add hn', Real.rpow_add hn']; ring
    _ < r*((K+1)*(n:ℝ)^e) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hn' _)) hr0
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hr

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdvice
section
/-!
# The parameter and advice scales at the border

Section 9 takes a batch size `r = ⌊2^(n^ρ)⌋`, a hypothesized circuit size
`m₀ = ⌊2^(n^σ)⌋`, and `M = m₀ + n + ⌈log₂(r+1)⌉`. The residue advice,
the matrix pin and the path algorithm occupy only a polynomial in `M`.
The estimates below use the exact integer roundings from the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- Stretched-exponential integer bound used for both the candidate size
and the much larger number of processors. -/
noncomputable def stretch (a : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) ^ a)⌋₊

/-- Size parameter for the chart, finite field and residue algorithm. -/
noncomputable def adviceScale (σ ρ : ℝ) (n : ℕ) : ℕ :=
  stretch σ n + n + Nat.clog 2 (stretch ρ n + 1)

private theorem eventually_rpow_le_stretch {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by
  have hs := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := ((isLittleO_rpow_exp_pos_mul_atTop (a / σ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hs).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ho] with n hn
  change ‖((n : ℝ) ^ σ) ^ (a / σ)‖ ≤ 1 / 2 * ‖Real.exp (Real.log 2 * (n : ℝ) ^ σ)‖ at hn
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show σ * (a / σ) = a by field_simp,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hn
  linarith

private theorem clog_stretch_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    ∀ᶠ n : ℕ in atTop, Nat.clog 2 (stretch ρ n + 1) ≤ stretch σ n := by
  filter_upwards [eventually_rpow_le_stretch hσ ρ, eventually_ge_atTop 1] with n hn hnpos
  have hone := Real.one_le_rpow (show 1 ≤ (n : ℝ) by exact_mod_cast hnpos) hρ
  have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) ^ σ))
  change _ < (stretch σ n : ℝ) + 1 at hf
  have hexp : (n : ℝ) ^ ρ ≤ (stretch σ n : ℝ) := by
    linarith
  have hlt : (n : ℝ) ^ ρ < (stretch σ n : ℝ) := by
    by_cases heq : (n : ℝ) ^ ρ = 1
    · have h : 2 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by linarith
      have hh : 2 ≤ stretch σ n := Nat.le_floor h
      rw [heq]
      exact_mod_cast (by omega : 1 < stretch σ n)
    · linarith
  have hb := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_natCast] at hb
  have hlo := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ρ))
  change (stretch ρ n : ℝ) ≤ _ at hlo
  have hlt' : stretch ρ n < 2 ^ stretch σ n := by exact_mod_cast hlo.trans_lt hb
  exact Nat.clog_le_of_le_pow hlt'

/-- A single threshold in `n` suffices for all sufficiently small quantities
with a *fixed* polynomial bound in `M`, including their constant factors.
The coefficients and exponents of the polynomial may depend on the chosen
shortening, field characteristic, and fixed algorithm. -/
theorem advice_polynomial_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (A d : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * adviceScale σ ρ n ^ d < stretch ρ n := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hσρ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let K : ℕ := A * 3 ^ d + 2
  filter_upwards [clog_stretch_le hσ (hσ.trans hσρ).le, eventually_rpow_le_stretch hσ 1,
    hgap.eventually_ge_atTop (d + (K : ℝ) + 1), eventually_ge_atTop 1] with n hlog hn hgap hnpos
  rw [Real.rpow_one] at hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hpos := zero_lt_one.trans_le hn'
  let x : ℝ := (n : ℝ) ^ σ
  have hx : 1 ≤ x := Real.one_le_rpow hn' hσ.le
  have hm : (adviceScale σ ρ n : ℝ) ≤ 3 * 2 ^ x := by
    have hb := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ))
    have hb' : (stretch σ n : ℝ) ≤ 2 ^ x := hb
    have hl' : (Nat.clog 2 (stretch ρ n + 1) : ℝ) ≤ stretch σ n := by exact_mod_cast hlog
    simp only [adviceScale, Nat.cast_add]
    change 2 * (n : ℝ) ≤ 2 ^ x at hn
    linarith
  have hKnat : K ≤ 2 ^ K := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hKnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hdom : x * d + K ≤ (n : ℝ) ^ ρ := by
    have hg := mul_le_mul_of_nonneg_right hgap hxpos.le
    change (_ : ℝ) * x ≤ (n : ℝ) ^ (ρ - σ) * (n : ℝ)^σ at hg
    rw [← Real.rpow_add hpos, sub_add_cancel] at hg
    have hKx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg K)
    nlinarith
  have hbig : (A : ℝ) * (adviceScale σ ρ n : ℝ) ^ d + 1 < (2 : ℝ) ^ ((n : ℝ) ^ ρ) := by
    let y : ℝ := 2 ^ (x * d)
    have hy : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
    have hpd := pow_le_pow_left₀ (Nat.cast_nonneg _) hm d
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ)^x) d, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at hpd
    have hp := mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg A)
    calc
      _ < (K : ℝ) * y := by
        change (A : ℝ) * _ ≤ (A : ℝ) * (3 ^ d * y) at hp
        simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith
      _ ≤ (2 : ℝ) ^ (K : ℝ) * y := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (2 : ℝ) ^ (x * d + K) := by rw [Real.rpow_add (by norm_num)]; dsimp [y]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdom
  exact Nat.succ_le_iff.mp (Nat.le_floor (by push_cast; linarith : ((A * adviceScale σ ρ n ^ d + 1 : ℕ) : ℝ) ≤ _))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmissibleRange
section
/-! # Intersecting processor bounds before the two stretch exponents are chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- A single processor-length threshold covers every batch in the stated range. -/
def AdmissibleRange (ω : ℝ) (p : ℕ → ℕ → Prop) :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → p n r

/-- Shrinking the batch exponent preserves all the uniform estimates. -/
theorem AdmissibleRange.shrink {p : ℕ → ℕ → Prop} {u v : ℝ}
    (h : AdmissibleRange v p) (huv : u ≤ v) : AdmissibleRange u p := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn one
  intro r hr room
  exact hn r hr (room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one : (1:ℝ) ≤ n) huv)))

theorem stretch_one (ρ : ℝ) (n : ℕ) : 1 ≤ stretch ρ n :=
  Nat.le_floor (show ((1:ℕ):ℝ) ≤ (2:ℝ)^((n:ℝ)^ρ) from
    by simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Evaluate a previously chosen length window at the actual rounded team size. -/
theorem AdmissibleRange.stretched {p : ℕ → ℕ → Prop} {ω ρ : ℝ}
    (h : AdmissibleRange ω p) (inside : ρ ≤ ω) :
    ∀ᶠ n : ℕ in atTop, p n (stretch ρ n) := by
  filter_upwards [h.shrink inside] with n hn
  exact hn _ (stretch_one ..) (Nat.floor_le (by positivity))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTailCapacity
section
/-!
# Literal capacity for the private site descriptions

In Proposition 7.2 the public directory stores one description for each initial site of each
bottom bundle. The factor counting bottom bundles occurs on both sides of the storage budget.
The positive exponent gap absorbs the fixed index overhead uniformly in the allowed team size.
The floor of the literal width and its integer halving are both included.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- The volume and index overhead per processor, before dividing by the initial batch size,
are little-o of the batch size times the number of reserved bits in one processor's literal. -/
theorem eventually_private_tail_room {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D ≤
          ε * ((width n α * (literal α n / 2) : ℕ) : ℝ) := by
  obtain ⟨ω, hω, hlog⟩ := exists_polylog_budget D (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A ε hA hε ↦ ?_⟩
  have hlit : 0 < 1 - α / 3 := by linarith
  have batch := eventually_le_rounded_width (show α / 2 < α by linarith) hα
    (show (0 : ℝ) < 1 by norm_num) 1
  have data := eventually_le_rounded_width
    (show 1 + τ / 20 + τ / 2000 - α / 2 < 1 - α / 3 by linarith) hlit
    (show 0 < ε / 4 by positivity) A
  have two := eventually_le_rounded_width hlit hlit (show (0 : ℝ) < 1 by norm_num) 2
  filter_upwards [hlog, batch, data, two, eventually_ge_atTop 1] with n hl hb hd ht hn
  simp only [one_mul] at hb
  simp only [Real.rpow_zero, mul_one, one_mul] at ht
  have ht' : 2 ≤ literal α n := by exact_mod_cast ht
  have half : (literal α n : ℝ) ≤ 4 * ((literal α n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show literal α n ≤ 4 * (literal α n / 2) by omega)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  intro r hr hrmax
  calc
    _ ≤ A * (n : ℝ) ^ (1 + τ / 20) * (n : ℝ) ^ (τ / 2000) :=
      mul_le_mul_of_nonneg_left (hl r hr hrmax) (by positivity)
    _ = (n : ℝ) ^ (α / 2) * (A * (n : ℝ) ^ (1 + τ / 20 + τ / 2000 - α / 2)) := by
      rw [mul_assoc, mul_left_comm _ A, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ (width n α : ℝ) * (ε / 4 * literal α n) :=
      mul_le_mul hb hd (by positivity) (by positivity)
    _ ≤ (width n α : ℝ) * (ε / 4 * (4 * ((literal α n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left half (by positivity)) (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring

/-- All bottom bundles' site strings fit into the reserved tails of the actual number of
teams in (7.1), using the site-data bound from the volume in (7.2). -/
theorem eventually_private_directory_fits {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r K V dB : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        ((V * dB : ℕ) : ℝ) ≤ A * volume τ r n * (logWidth r n : ℝ) ^ D →
        K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2) := by
  obtain ⟨ω, hω, room⟩ := eventually_private_tail_room hα hsmall hτ hτsmall D
  refine ⟨ω, hω, fun A hA ↦ ?_⟩
  filter_upwards [room A 1 hA (by norm_num)] with n hn
  intro r K V dB hr hrmax hsite
  have hcap := hn r hr hrmax
  simp only [one_mul] at hcap
  have hper : V * dB ≤ r * (width n α * (literal α n / 2)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D) := by
        simpa only [volume, mul_assoc, mul_left_comm] using hsite
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hcap (by positivity)
  simpa only [teams, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (K ^ epochs τ n) hper

/-- Under the computed capacity, the publicly ordered directory recovers one string per
initial site and bottom bundle from the reserved processor tails. -/
theorem deliver_packed_directory {α τ : ℝ} {n K r V dB : ℕ} {Cell : Type*}
    (cell : Fin (K ^ epochs τ n) × Fin V → Cell)
    (fits : K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2))
    (strings : Fin (K ^ epochs τ n * V) → Fin dB → Bool)
    (key : Fin (K ^ epochs τ n) × Fin V) :
    let capacity : ∑ _j : Fin (K ^ epochs τ n * V), dB ≤
        teams α τ K n * r * (literal α n / 2) := by simpa using fits
    ∃! j, privateDemand cell j = (key, cell key) ∧ ∀ bit : Fin dB,
      storeTails (fun _ ↦ dB) strings (tailAddress (fun _ ↦ dB) capacity ⟨j, bit⟩) = strings j bit :=
  private_delivery_once cell (fun _ ↦ dB) _ strings key

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedResources
section
/-! # Local storage and public traversal budgets of Proposition 7.2

A bottom bundle holds `⌊n^α⌋` copies at identical positions. The local size is allowed to grow
by `C` per epoch, but the public reconstruction traverses descriptors rather than individual
bit slots. The estimates below distinguish these two measures and keep the team size uniform.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open TeamScales Filter

private theorem epoch_le_logWidth {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) : (epochs τ n : ℝ) ≤ logWidth r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hl := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  calc
    _ ≤ τ * Real.logb 2 n := Nat.floor_le (mul_nonneg hτ hl)
    _ ≤ 1 * Real.logb 2 n := mul_le_mul_of_nonneg_right hτ' hl
    _ ≤ Real.logb 2 (2 * (n : ℝ) * r) := by
      rw [one_mul]
      apply (Real.logb_le_logb (by norm_num) (zero_lt_one.trans_le hn') (by positivity)).mpr
      nlinarith
    _ ≤ _ := Nat.le_ceil _

/-- Cost per tile and reconstruction time in Proposition 7.2 (i)–(ii). The factor `n^(1/10+Δ)`
is the scale `s/V`. All fixed constants implicit in local routing, the site count, and the growth
of retained histories can be absorbed in `A`. The same choice of `ω` works for every `A`. -/
theorem eventually_sparse_resources_below {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ γ := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget (D + 1) (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A hA => ?_⟩
  have hw := eventually_le_rounded_width
    (show α / 10 + α + (1 / 10 + τ / 20) + τ / 2000 < 1 / 5 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have hd := eventually_le_rounded_width (show α / 10 + α < 1 / 100 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have ht := VPVNP.Compression.eventually_absorb_polylog A 0
    hγ
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hw, hd, ht, hpoly, eventually_ge_atTop 2] with n hnw hnd hnt hp hn
  intro r hr hrmax
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  let L := (logWidth r n : ℝ)
  have hL : 1 ≤ L := by
    have harg : 2 ≤ (2 * (n : ℝ) * r) := by
      have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := ((Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) (by norm_num) (by positivity)).mpr harg)
      _ ≤ _ := Nat.le_ceil _
  have hD : L ^ D ≤ (n : ℝ) ^ (τ / 2000) :=
    (pow_le_pow_right₀ hL (Nat.le_succ D)).trans (hp r hr hrmax)
  have he := epoch_growth_le hC hn1 hτ.le hgrowth
  have hb : (width n α : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hpre : A * C ^ epochs τ n * width n α ≤ A * (n : ℝ) ^ (α / 10 + α) := by
    rw [Real.rpow_add hn0]
    calc
      _ ≤ A * (n : ℝ) ^ (α / 10) * (n : ℝ) ^ α := by gcongr
      _ = _ := by ring
  refine ⟨?_, hpre.trans (by simpa using hnd), ?_⟩
  · calc
      _ ≤ A * (n : ℝ) ^ (α / 10 + α) * (n : ℝ) ^ (1 / 10 + τ / 20) * (n : ℝ) ^ (τ / 2000) := by
        gcongr
      _ = A * (n : ℝ) ^ (α / 10 + α + (1 / 10 + τ / 20) + τ / 2000) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 (α / 10 + α) _]; ring
      _ ≤ _ := by simpa using hnw
  · have hR := teams_le hK hn1 hτ.le hteams
    have hT := epoch_le_logWidth hτ.le (by linarith) hn1 hr
    have hTL : (epochs τ n : ℝ) * L ^ D ≤ (n : ℝ) ^ (τ / 2000) := by
      calc
        _ ≤ L * L ^ D := mul_le_mul_of_nonneg_right hT (by dsimp [L]; positivity)
        _ = L ^ (D + 1) := (pow_succ' L D).symm
        _ ≤ _ := hp r hr hrmax
    simp only [pow_zero, mul_one] at hnt
    calc
      _ = (r : ℝ) * (A * teams α τ K n * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          ((epochs τ n : ℝ) * L ^ D)) := by dsimp [L]; ring
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          (n : ℝ) ^ (τ / 2000)) := by gcongr
      _ = (r : ℝ) * (A * (n : ℝ) ^ (2 * α + 9 / 10 + 1 / 100 + τ / 2000)) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 _ (1 / 100), Real.rpow_add hn0 _ (9 / 10)]; ring
      _ ≤ (r : ℝ) * (1 / 2 * (n : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hnt hr0.le
      _ < _ := by nlinarith [mul_pos hr0 (Real.rpow_pos_of_pos hn0 γ)]

/-- The paper's public traversal exponent for the same expanded and sparse bounds. -/
theorem eventually_sparse_resources {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ (93 / 100 : ℝ) :=
  eventually_sparse_resources_below hα' hτ hτ' hK hteams hC hgrowth D (93/100) (by linarith)

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingCapacity
section
/-!
# Capacity of a physical team link

The common broadcast, both uses of the unordered team link, and the unused
zero bits all occupy the same block. The processor width in (7.2) is rounded
down before division among teams. These estimates retain both roundings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

private theorem fit_integer {r R t H : ℕ} (hr : 1 ≤ r) (hR : 2 < R)
    (hlink : 8 * R ≤ t / R) (hhead : 4 * H ≤ r * (t / R)) :
    H + 2 * (r * t / (64 * (R - 2)) + R) ≤ r * (t / R) := by
  let k := t / R
  let q := r * t / (64 * (R - 2))
  have hround : t < (k + 1) * R :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < R)).mp (Nat.lt_succ_self k)
  have hround' : t ≤ (2 * k) * R := by
    apply hround.le.trans (Nat.mul_le_mul_right R ?_)
    change 8 * R ≤ k at hlink
    omega
  have hden : 8 * R ≤ 64 * (R - 2) := by omega
  have hq := (Nat.mul_le_mul_left q hden).trans (Nat.div_mul_le_self (r*t) (64*(R-2)))
  have hq' : (4*q) * (2*R) ≤ (r*k) * (2*R) := by
    calc
      _ = q * (8 * R) := by ring
      _ ≤ r * t := hq
      _ ≤ r * (2 * k * R) := Nat.mul_le_mul_left r hround'
      _ = _ := by ring
  have hquarter : 4 * q ≤ r*k := Nat.le_of_mul_le_mul_right hq' (by omega)
  have hk : k ≤ r*k := Nat.le_mul_of_pos_left k hr
  change 4*H ≤ r*k at hhead
  change 8*R ≤ k at hlink
  change H + 2*(q + R) ≤ r*k
  omega

/-- Under the scale inequalities of §7, every team block has room for the
broadcast and both relay directions. The threshold is independent of the
number of processors per team and the contents of the demand lists. -/
theorem eventually_fit_block {α ξ : ℝ} (hξ : 0 ≤ ξ)
    (hgap : ξ + 2 * α < 1 / 25) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R H : ℕ) (hR : 2 < R), 1 ≤ r →
      (R : ℝ) ≤ (n : ℝ) ^ (2 * α) → (H : ℝ) ≤ r * (n : ℝ) ^ (24 / 25 : ℝ) →
      ∀ width : Fin R → Fin R → ℕ, (∀ u, ∑ w, demand width u w ≤ exterior ξ r n / 64) →
      ∀ u v : Fin R, H + legLoad hR width u v + legLoad hR width v u ≤ r * link ξ R n := by
  have hb : 0 < 1 - ξ - 2 * α := by linarith
  have small := Packing.eventually_le_rounded_width
    (show 2 * α < 1 - ξ - 2 * α by linarith) hb zero_lt_one 8
  have head := Packing.eventually_le_rounded_width
    (show (24 / 25 : ℝ) < 1 - ξ - 2 * α by linarith) hb zero_lt_one 4
  filter_upwards [small, head, eventually_ge_atTop 1] with n hs hh hn
  intro r R H hR hr hteam hheader width budget u v
  have low := link_lower (ξ := ξ) hn (by omega : 0 < R) hteam
  rw [one_mul] at hs hh
  have hs' : 8 * R ≤ link ξ R n := by
    apply le_trans _ low
    exact_mod_cast (calc
      (8 : ℝ) * R ≤ 8 * (n : ℝ) ^ (2 * α) := by gcongr
      _ ≤ _ := hs)
  have hh' : 4 * H ≤ r * link ξ R n := by
    apply le_trans _ (Nat.mul_le_mul_left r low)
    exact_mod_cast (calc
      (4 : ℝ) * H ≤ 4 * (r * (n : ℝ) ^ (24 / 25 : ℝ)) := by gcongr
      _ = (r : ℝ) * (4 * (n : ℝ) ^ (24 / 25 : ℝ)) := by ring
      _ ≤ (r : ℝ) * TeamScales.width n (1 - ξ - 2 * α) := by gcongr)
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (blockLoad_le hR width (exterior ξ r n) budget u v) H).trans
    (fit_integer hr hR hs' hh')

/-- An actual injection of used bit positions into the fixed-size processor
block; the complement is the zero padding in the local validators. -/
theorem physical_allocation {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    (u v : Fin R) (H capacity : ℕ)
    (h : H + legLoad hR width u v + legLoad hR width v u ≤ capacity) :
    ∃ f : (Fin H ⊕ Hop hR width u v ⊕ Hop hR width v u) ↪ Fin capacity,
      (∀ i : Fin H, (f (.inl i)).val = i.val) ∧
      ∀ j : Hop hR width u v ⊕ Hop hR width v u, H ≤ (f (.inr j)).val := by
  let e := (Equiv.sumCongr (legEquiv hR width u v) (legEquiv hR width v u)).trans finSumFinEquiv
  have fit : H + (legLoad hR width u v + legLoad hR width v u) ≤ capacity := by
    simpa only [← Nat.add_assoc] using h
  let encode := (Equiv.sumCongr (Equiv.refl (Fin H)) e).trans finSumFinEquiv
  refine ⟨encode.toEmbedding.trans (Fin.castLEEmb fit), fun _ ↦ rfl, fun j ↦ ?_⟩
  exact Nat.le_add_right H (e j).val

end Routing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingTicks
section
/-!
# The team tick estimate after physical routing

Equation (8.3) separates public record work, individual wire work, and the
fixed-degree loops on labels and teams. This file checks the final comparison
against the team clock, uniformly in the stretched-exponential batch size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

/-- The number of labels in the product alphabet of §8.1, with its integer ceiling. -/
noncomputable def labelCount (a : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (3 * α)⌉₊ ^ a

private theorem labels_plus_teams {a R n : ℕ} {α : ℝ} (ha : 1 ≤ a) (hα : 0 ≤ α)
    (hn : 1 ≤ n) (hR : (R : ℝ) ≤ (n : ℝ) ^ (2 * α)) :
    (labelCount a α n : ℝ) + R ≤ ((2 : ℝ)^a + 1) * (n : ℝ) ^ (3 * α * a) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hbase := Real.one_le_rpow hn' (by positivity : 0 ≤ 3*α)
  have ceilbound := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (3*α) by positivity)
  have hc : (⌈(n : ℝ) ^ (3*α)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (3*α) := by linarith
  have hl : (labelCount a α n : ℝ) ≤ (2 : ℝ)^a * (n : ℝ) ^ (3*α*a) := by
    simpa only [labelCount, Nat.cast_pow, mul_pow, Real.rpow_mul (zero_le_one.trans hn'), Real.rpow_natCast]
      using (pow_le_pow_left₀ (by positivity) hc a)
  have hr := hR.trans (Real.rpow_le_rpow_of_exponent_le hn'
    (show 2 * α ≤ 3 * α * (a : ℝ) by nlinarith [mul_nonneg hα (sub_nonneg.mpr ha')]))
  linarith

/-- The fixed broadcast fits the stated `rn^0.96` envelope. The first term
accounts for the epoch history and the second for the `d′²` pair declarations.
The final linear term also permits the additional `o(r)` bits of §11. -/
theorem eventually_broadcast_bits (D : ℕ) {α : ℝ} (hα : 0 ≤ α) (hsmall : α < 1/100) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      A * (r * (n : ℝ) ^ (93/100 : ℝ) +
        (labelCount 1 α n : ℝ)^2 * (logWidth r n : ℝ)^D + r) <
        r * (n : ℝ) ^ (24/25 : ℝ) := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (by norm_num : 0 < (1/100:ℝ))
  refine ⟨ω, hω, ?_⟩
  intro A hA
  have epoch := Packing.eventually_le_rounded_width (by norm_num : (93/100:ℝ) < 24/25)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) A
  have pairs := Packing.eventually_le_rounded_width (show 6*α + 1/100 < (24/25:ℝ) by linarith)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) (A*9)
  have extra := Packing.eventually_le_rounded_width (by norm_num : (0:ℝ) < 24/25)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) A
  filter_upwards [hpoly, epoch, pairs, extra, eventually_ge_atTop 1] with n hp he hg hx hn
  intro r hr hrω
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpol := hp r hr hrω
  have hlabel := labels_plus_teams (R := 0) (a := 1) le_rfl hα hn
    (by exact_mod_cast Real.rpow_nonneg hn'.le (2*α))
  norm_num only [Nat.cast_zero, add_zero, pow_one, Nat.cast_one, mul_one] at hlabel
  have hpair : (labelCount 1 α n : ℝ)^2 ≤ 9 * (n : ℝ) ^ (6*α) := by
    have hb := pow_le_pow_left₀ (by positivity) hlabel 2
    rw [show 6*α = (3*α) * 2 by ring, Real.rpow_mul hn'.le, Real.rpow_two]
    nlinarith only [hb]
  rw [Real.rpow_zero, mul_one] at hx
  have ht := Nat.floor_le (Real.rpow_nonneg hn'.le (24/25))
  change (width n (24/25) : ℝ) ≤ _ at ht
  calc
    _ ≤ A * (r * (n : ℝ) ^ (93/100:ℝ) + 9 * (n : ℝ) ^ (6*α) * (n : ℝ) ^ (1/100:ℝ) + r) := by
      gcongr
    _ = r * (A * (n : ℝ) ^ (93/100:ℝ)) + A*9 * (n : ℝ) ^ (6*α + 1/100) + r*A := by
      rw [Real.rpow_add hn']
      ring
    _ ≤ r * (1/4 * (width n (24/25):ℝ)) + 1/4 * (width n (24/25):ℝ) +
        r * (1/4 * (width n (24/25):ℝ)) := by gcongr
    _ ≤ (3/4:ℝ) * r * (n : ℝ) ^ (24/25:ℝ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (width n (24/25))),
        mul_nonneg (zero_le_one.trans hr') (sub_nonneg.mpr ht)]
    _ < _ := by nlinarith only [mul_pos (zero_lt_one.trans_le hr') (Real.rpow_pos_of_pos hn' (24/25))]

/-- The full upper expression in (8.3) is strictly below the processor clock.
`D` is the fixed polylogarithm degree and `A` the fixed implicit constant.
The bound allows all `1 ≤ r ≤ 2^(n^ω)` with a common threshold. -/
theorem eventually_team_ticks (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (hsmall : α * (a : ℝ) < 1 / 10 ^ 6) (hξ : 0 < ξ) (hξ' : ξ < 1 / 25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) → (R : ℝ) ≤ (n : ℝ) ^ (2 * α) →
      A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (exterior ξ r n + ((labelCount a α n : ℝ) + R)^10) * (logWidth r n : ℝ)^D) <
        r * (n : ℝ) ^ (1 - ξ / 2) := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 4 by positivity)
  refine ⟨ω, hω, ?_⟩
  intro A hA
  have hbudget : 0 < 1 - ξ/2 := by linarith
  have pub := Packing.eventually_le_rounded_width
    (show (19/20 : ℝ) < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have wire := Packing.eventually_le_rounded_width
    (show 1 - ξ + ξ/4 < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have sparse := Packing.eventually_le_rounded_width
    (show (3 * α * (a : ℝ)) * 10 + ξ/4 < 1 - ξ/2 by linarith)
    hbudget (by norm_num : 0 < (1/4:ℝ)) (A * ((2 : ℝ)^a + 1)^10)
  filter_upwards [hpoly, pub, wire, sparse, eventually_ge_atTop 1] with n hp hpub hwire hsparse hn
  intro r R hr hrω hR
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpol := hp r hr hrω
  have exterior_le : (exterior ξ r n : ℝ) ≤ r * (n : ℝ) ^ (1 - ξ) := by
    rw [exterior, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.floor_le (Real.rpow_nonneg hn'.le _)
  have lab := labels_plus_teams ha hα hn hR
  have hlabels : ((labelCount a α n : ℝ) + R)^10 ≤ ((2 : ℝ)^a + 1)^10 *
      (n : ℝ) ^ (3 * α * a * 10) := by
    simpa only [mul_pow, Real.rpow_mul hn'.le (3 * α * a) (10 : ℝ), Real.rpow_ofNat] using
      (pow_le_pow_left₀ (by positivity) lab 10)
  have ht := Nat.floor_le (Real.rpow_nonneg hn'.le (1 - ξ/2))
  change (width n (1 - ξ/2) : ℝ) ≤ _ at ht
  calc
    _ ≤ A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (r * (n : ℝ) ^ (1 - ξ) + ((2 : ℝ)^a + 1)^10 * (n : ℝ) ^ (3*α*a*10)) *
        (n : ℝ) ^ (ξ / 4)) := by gcongr
    _ = r * (A * (n : ℝ) ^ (19 / 20 : ℝ)) + r * (A * (n : ℝ) ^ (1 - ξ + ξ/4)) +
        (A * ((2 : ℝ)^a + 1)^10) * (n : ℝ) ^ (3*α*a*10 + ξ/4) := by
      rw [Real.rpow_add hn' (1 - ξ) (ξ/4), Real.rpow_add hn' (3*α*a*10) (ξ/4)]
      ring
    _ ≤ r * (1/4 * (width n (1 - ξ/2) : ℝ)) + r * (1/4 * (width n (1 - ξ/2) : ℝ)) +
        1/4 * (width n (1 - ξ/2) : ℝ) := by gcongr
    _ ≤ (3/4 : ℝ) * r * (n : ℝ) ^ (1 - ξ/2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (width n (1-ξ/2))),
        mul_nonneg (zero_le_one.trans hr') (sub_nonneg.mpr ht)]
    _ < _ := by nlinarith only [mul_pos (zero_lt_one.trans_le hr') (Real.rpow_pos_of_pos hn' (1-ξ/2))]

end Routing

end BorderVNP
end Computability
end OAI
end
