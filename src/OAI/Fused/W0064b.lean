-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedSelectedEpochOffset
import OAI.Fused.W0028
import OAI.Fused.W0007
import OAI.Fused.W0040
import OAI.Fused.W0050
import OAI.Fused.B0286x10
import OAI.Computability.BorderVNP.PackedBankPublicNodes
import OAI.Fused.W0049
import OAI.Fused.W0030

-- SOURCE OAI.Computability.BorderVNP.PackedSelectedRecordRanges
section
/-! # Record capacities of the assigned public arrays before each selector

The input subdivision, every measured combining step, and final site motion
use their own factors from the selected schedule. Their product is bounded
by its single calibrated epoch factor. This supplies the selector count
range for any admissible input carrying the stated true local record bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Packing Shortening Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The local record multiplier incurred by the actual input subdivision. -/
noncomputable def subdivisionRecords :=
  1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))

/-- Common per-stage multiplier in the prepared path's calibrated epoch bound. -/
noncomputable def combiningRecords := 1+∑ i, (S.source.pattern i).record*S.fanIn

private theorem record_pos : 1 ≤ S.recordFactor := by
  unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor
  change 0 < _
  positivity

/-- Bound on localRecords in the outer boundary state, which omits the extra unit used by RecordsWithin. -/
noncomputable def boundaryBudget (base t : ℕ) := S.recordFactor^t*(1+base)-1

/-- Per-tile RecordsWithin capacity at a physical inner state. -/
noncomputable def innerCap (base t j : ℕ) := (combiningRecords S)^j*subdivisionRecords S*(1+boundaryBudget S base t)

/-- The outer budget counts the preceding local cap with the epoch factor. -/
theorem boundary_add (base t : ℕ) : 1+boundaryBudget S base t = S.recordFactor^t*(1+base) := by
  have pos : 0 < S.recordFactor^t*(1+base) := Nat.mul_pos (Nat.one_le_pow _ _ (record_pos S)) (by omega)
  unfold boundaryBudget
  omega

/-- The initial rectangle uses exactly the starting tile's assigned budget. -/
theorem boundary_zero (base : ℕ) : boundaryBudget S base 0 = base := by simp [boundaryBudget]

/-- The same outer budget supplies the terminal motion's record factor. -/
theorem boundary_next (base t : ℕ) :
    S.recordFactor*(1+boundaryBudget S base t) = 1+boundaryBudget S base (t+1) := by
  rw [boundary_add,boundary_add,pow_succ']; ring

/-- The input subdivision starts the combining recurrence on the actual prior budget. -/
theorem inner_zero (base t : ℕ) : innerCap S base t 0 = subdivisionRecords S*(1+boundaryBudget S base t) := by
  simp [innerCap]

/-- The expanded child record bound is closed under every actual prepared-stage factor. -/
theorem inner_next (base t : ℕ) (i : Fin S.rounds) :
    (S.source.pattern i).record*S.fanIn*innerCap S base t i.val ≤ innerCap S base t (i.val+1) := by
  have stage := Finset.single_le_sum (f := fun j => (S.source.pattern j).record*S.fanIn)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have cap : (S.source.pattern i).record*S.fanIn ≤ combiningRecords S :=
    stage.trans (Nat.le_add_left _ 1)
  apply (Nat.mul_le_mul_right _ cap).trans_eq
  unfold innerCap
  rw [pow_succ']; ring

/-- Even the final inner table remains within the next outer capacity with its unit included. -/
theorem inner_le_boundary (base t j : ℕ) (hj : j ≤ S.rounds) :
    innerCap S base t j ≤ 1+boundaryBudget S base (t+1) := by
  rw [←boundary_next]
  have pos : 1 ≤ combiningRecords S := by unfold combiningRecords; omega
  have cap : combiningRecords S^j * subdivisionRecords S ≤ S.recordFactor := by
    calc
      _ ≤ combiningRecords S^S.rounds * subdivisionRecords S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos hj)
      _ ≤ (1+S.finalCap)*(combiningRecords S^S.rounds*subdivisionRecords S) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by
        unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor combiningRecords subdivisionRecords
        ring
  exact Nat.mul_le_mul_right _ cap

/-- Every inner expanded record capacity fits one processor word scale once
the one-copy bundle plus all its initial private payload fits the square-root scale. -/
theorem caps_le_length {a x : ℕ} (s : EpochScales S a x) {base n : ℕ} (hn : 1 ≤ n)
    (hb : 1+base ≤ TeamScales.width n (1/2:ℝ)) :
    (∀ t ≤ epochs s.τ n, 1+boundaryBudget S base t ≤ n) ∧
    ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, innerCap S base t j ≤ n := by
  have rate := s.rate (record_pos S) (epochGrowth_bounds S x).2.2.2.1
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have hg := epoch_growth_le (by exact_mod_cast record_pos S : 1 ≤ (S.recordFactor:ℝ)) hn τ rate
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : ((1+base:ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) :=
    (by exact_mod_cast hb : ((1+base:ℕ):ℝ) ≤ (TeamScales.width n (1/2:ℝ):ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have bound (t : ℕ) (ht : t ≤ epochs s.τ n) : 1+boundaryBudget S base t ≤ n := by
    rw [boundary_add]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow]
    have power := Nat.pow_le_pow_right (record_pos S) ht
    have hpow : (S.recordFactor:ℝ)^t ≤ (n:ℝ)^((s.α:ℝ)/10) :=
      (by exact_mod_cast power : (S.recordFactor:ℝ)^t ≤ (S.recordFactor:ℝ)^epochs s.τ n).trans hg
    calc
      _ ≤ (n:ℝ)^((s.α:ℝ)/10)*(n:ℝ)^(1/2:ℝ) := mul_le_mul hpow hb' (Nat.cast_nonneg _) (by positivity)
      _ = (n:ℝ)^((s.α:ℝ)/10+1/2) := (Real.rpow_add (zero_lt_one.trans_le hn') _ _).symm
      _ ≤ (n:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.alpha_small])
      _ = n := Real.rpow_one _
  exact ⟨bound,fun t ht j hj => (inner_le_boundary S base t j hj).trans (bound (t+1) ht)⟩

/-- The geometric product tile count and the calibrated capacity bound the
actual total cable width presented to each selected kernel's comparator. -/
theorem eventually_record_words {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < T, ∀ j ≤ S.rounds,
        Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1))*innerCap S base t j ≤ (2*n*r)^2 := by
  filter_upwards [eventually_offsets S s,eventually_ge_atTop 1] with n offsets hn
  intro r hr base hb T start t ht j hj
  let d := EnrichedOuter.offset S start t
  obtain ⟨deep,vol⟩ := offsets r hr
  have old := EnrichedOuter.levels S deep ht
  let word := fun i => (S.source.pattern i).word
  have high := Adaptive.Levels.le_start word (S.high d-S.drop) S.last j
  change S.level d j ≤ S.level d 0 at high
  rw [S.start_level,old.2.2] at high
  have shallow : S.level d j ≤ start := high.trans (Nat.sub_le ..)
  have tile := PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ shallow)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1)
  have vnat : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast vol.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg r))
  have vsize : Fintype.card (Cube D → Deck (S.level d j+1)) ≤ 2*n*r :=
    tile.trans (vnat.trans (by nlinarith))
  have count := (caps_le_length S s hn hb).2 t ht j hj
  have nfit : n ≤ 2*n*r := by nlinarith [Nat.mul_le_mul_left n hr]
  exact (Nat.mul_le_mul vsize (count.trans nfit)).trans_eq (sq _).symm

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedSeedRanges
section
/-! # The true repeated seed payload supplies the calibrated selector word

The seed uses the actual finite-cover channel width, grouped verifier input
and padded private descriptor. Its expanded-record allowance propagates
through each physical named combining stage at the processor word scale.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

omit [NeZero D] in
/-- The coordinate enumeration used by the seed's wired grid chooses exactly the
same rounded starting level as the physical cube-valued program. -/
theorem initialDepth_fin (n r : ℕ) :
    CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r n = CoverScale.initialDepth (Cube D) r n := by
  simp only [CoverScale.initialDepth,CoverScale.sites,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]

/-- A one-unit shift in the expanded seed budget fits within the larger
square-root allowance of the selector recurrence. -/
theorem eventually_shifted_fifth :
    ∀ᶠ n : ℕ in atTop, ∀ base : ℕ, base ≤ width n (1/5:ℝ) → 1+base ≤ width n (1/2:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,eventually_rpow_gap (by norm_num : (1/5:ℝ)<1/2) 2] with n hn gap
  intro base hbase
  apply Nat.le_floor
  have one := Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (0:ℝ)≤1/5)
  have small : (base:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (by exact_mod_cast hbase : (base:ℝ) ≤ (width n (1/5:ℝ):ℝ)).trans (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  push_cast
  linarith

/-- All calibrated count words fit starting from the concrete one-copy
channel and immutable padded descriptor. The fixed coefficient covers the
finite-direction catalog and the source's native record counts. -/
theorem eventually_seed_record_words {a x : ℕ} (s : EpochScales S a x) (headerFactor A : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let q := Fintype.card (Cube D)
      let degree := Fintype.card (DeckGrid.Direction q)
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let H := DeckGrid.seedChannelWidth n r q depth
      let dB := DeckGrid.seedDescriptionWidth n r q depth (headerFactor*logWidth r n)
        (BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r q depth degree))
      ∀ base : ℕ, base ≤ A*width n (s.α:ℝ)*(1+H+dB) →
        1+base ≤ width n (1/2:ℝ) ∧
        ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1)) *
          innerCap S base t j ≤ (2*n*r)^2 := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α : 0<(s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have one : (s.τ:ℝ)*Real.logb 2 (1:ℕ) ≤ (s.α:ℝ)/10 := by simp; positivity
  obtain ⟨ω,hω,seed⟩ := DeckGrid.eventually_seed_sewn_caps α s.alpha_small τ s.tau_small
    (epochCopies_pos S) (C := 1) (by decide) (copies.trans (by linarith)) one q
    (Fintype.card (DeckGrid.Direction q)) headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [seed,eventually_shifted_fifth,eventually_record_words S s] with n caps room words
  intro r hr hrmax q' degree start depth H dB base hbase
  have hstart : 1 ≤ start := Nat.succ_pos _
  have level : depth+1 = CoverScale.initialDepth (Fin q) r n := by
    rw [initialDepth_fin (D := D)]
    change start-1+1=start
    omega
  have baseFit := (caps r hr hrmax depth level 0 base (Nat.zero_le _) hbase).2.2
  exact ⟨room base baseFit,words r hr base (room base baseFit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySeedWord
section
/-! # Word fits for the actual grouped bottom grid and its full birth payload -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- The actual per-tile initial record budget, including the one-copy
factor table, repeated evaluation slab and every private delivery. -/
noncomputable def initialMass (n r d copies headerFactor : ℕ) : ℕ :=
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  DeckGrid.baseMass degree cap (DeckGrid.seedChannelWidth n r axes d) copies dB

set_option maxHeartbeats 800000 in
/-- The chosen one-copy descriptor, repeated width and all tile addresses fit
before the verifier's private witness is supplied. -/
theorem eventually_initial_words {a x : ℕ} (scales : EpochScales S a x) (headerFactor : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n scales.α
      1+initialMass (D:=D) n r d copies headerFactor ≤ TeamScales.width n (1/2:ℝ) ∧
      GridHosts.tileCount axes d ≤ 2^(60*logWidth r n) ∧
      copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n) := by
  let A := DeckGrid.seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  obtain ⟨v,hv,record⟩ := eventually_seed_record_words S scales headerFactor A
  refine ⟨v,hv,?_⟩
  filter_upwards [record,eventually_offsets S scales,eventually_ge_atTop 1] with n haveBase offset hn
  intro r hr room gridDepth count
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  let H := DeckGrid.seedChannelWidth n r axes d
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have copies_pos : 1≤copies := Nat.le_floor (by simpa using Real.one_le_rpow hn' (by exact_mod_cast scales.alpha_pos.le))
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have hmass : base ≤ A*copies*(1+H+dB) := (DeckGrid.baseMass_scale n r axes d degree copies dB copies_pos).2
  have hbase := (haveBase r hr room base hmass).1
  have ufit : 2*n*r ≤ 2^(60*logWidth r n) :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (by rw [←public_logWidth]; omega))
  have vtiles : GridHosts.tileCount axes d = CoverScale.sites (Cube D) start := by
    rw [←depth_eq]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have vr := (offset r hr).2
  have nn : (n:ℝ)^(9/10:ℝ) ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ)≤1)
  have vn : CoverScale.sites (Cube D) start ≤ r*n := by exact_mod_cast vr.trans (mul_le_mul_of_nonneg_left nn (by positivity))
  have hwidth : TeamScales.width n (1/2:ℝ) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ)≤1))
  have hH : copies*H ≤ base := by
    have vH := Nat.le_mul_of_pos_left H (show 1 ≤ 2*degree+1 by omega)
    change copies*H ≤ DeckGrid.baseMass degree cap H copies dB
    unfold DeckGrid.baseMass
    exact (Nat.mul_le_mul_left copies (vH.trans (Nat.le_add_left ..))).trans (Nat.le_add_left ..)
  have nfit : n≤2*n*r := by nlinarith only [Nat.mul_le_mul_left n hr]
  exact ⟨hbase,vtiles.le.trans (vn.trans ((show r*n≤2*n*r by nlinarith only [Nat.zero_le (r*n)]).trans ufit)),
    (Nat.lt_of_le_of_lt hH (by omega : base<1+base)).trans_le (hbase.trans (hwidth.trans (nfit.trans ufit)))⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedEnrichedTotalPayload
section
/-! # Total box payload on a true selected shortening history

Expanded records charge each original or newly installed box at its physical
tile. On the calibrated cover the number of occupied tiles is at most the
bottom slot count and the propagated local cap fits within the input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Epoch Epoch.Round Cover Shortening
open scoped Classical

/-- Sum of the payload stored in all physical boxes, counted by their reduced site. -/
theorem SiteCap.sum_payload_le {D d : ℕ} {K : Type*} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ} {r : SiteRoutes p I d L}
    {fields : RecordData p.layout} {B : ℕ} (h : SiteCap r fields true B) :
    ∑ v, fields.payload v ≤ CoverScale.sites I d * B := by
  have loc (tile : I → Deck (d+1)) := h tile
  exact (payload_sum_le_tiles fields.prior fields.payload (fun v => reduceMove d (r.origin v)) B
    (fun tile => (Nat.le_add_left _ _).trans (loc tile))).trans_eq
    (congrArg (· * B) (card_eq_sites I d _))

end Packing.PhysicalEpochs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing PhysicalEpochs
open PublicCapacity Diagonal TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}
variable {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (fields : RecordData bottom.val.pack.layout)

set_option maxHeartbeats 900000 in
/-- Total physical host payload on each genuine selected history. -/
theorem historyFields_total_payload_le (B : ℕ) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤
      CoverScale.sites (Cube D) (depth S start t) * (S.recordFactor^t * B) :=
  (M.historyFields_bound bottom fields true B hbase t q).sum_payload_le

/-- The selected schedule's cover and calibrated growth give a quadratic
bound for every terminal host payload together, on the same history. -/
theorem historyFields_total_payload_at_scale {a x : ℕ} (scales : EpochScales S a x)
    {n r B : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hsite : (CoverScale.sites (Cube D) start : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (small : 1+B ≤ width n (1/2:ℝ)) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (ht : t ≤ epochs scales.τ n) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤ (r*n+1)^2 := by
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ))
      (by norm_num : (9/10:ℝ) ≤ 1)
  have hstart : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast hsite.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg _))
  have tiles : CoverScale.sites (Cube D) (depth S start t) ≤ r*n :=
    (PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ (Nat.sub_le start (S.drop*t)))).trans hstart
  have cap := (SelectedSchedule.caps_le_length S scales hn small).1 t ht
  rw [SelectedSchedule.boundary_add] at cap
  have per : S.recordFactor^t * B ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans cap
  have bound := (M.historyFields_total_payload_le bottom fields B hbase t q).trans (Nat.mul_le_mul tiles per)
  have rn : n ≤ r*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hr
  exact bound.trans ((Nat.mul_le_mul (Nat.le_add_right ..) (rn.trans (Nat.le_add_right ..))).trans_eq (sq _).symm)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicSubdivision
section
/-! # Public records on a realized wire subdivision

Each retained program appends the equalities for its nonempty input words.
Each inserted relay contributes its own equality packet. The public tile
estimate counts these records through the placement of the physical leaf.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening Epoch.Round InheritedBank
open scoped Classical
open private input_rows from OAI.Fused.W0049

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

/-- Charge the serialized public part of each installed lineage to its own site. -/
def publicProgramData {Q : Type} [Fintype Q] {widths : Q → ℕ} {layout : Network D Q widths}
    (programs : Site.Programs layout) : RecordData layout :=
  ⟨fun v => (programs v).program.publicNodes,fun v => (programs v).program.expandedLoad⟩

/-- Public charge of the new whole-word endpoint rows, in the order used by the installed program. -/
theorem original_publicNodes (v : N.Site) (s : Site) :
    (originalProgram N routes v oldID newID portID s).publicNodes =
      s.publicNodes + 1034 * (cuts N routes v oldID newID portID).length :=
  s.publicNodes_retain ..

/-- Public word fields and guard nodes of the relay's single compressed equality. -/
theorem relay_publicNodes (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).publicNodes = 1035 := by
  simp [Site.publicNodes, relaySite, Site.rows, relayRecord, CellSparse.Packet.fieldList,
    CellSparse.Packet.record, CellSparse.Packet.port, CellSparse.Directory.recordNodes, CellSparse.Record.guardMassBound]

private theorem programs_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (nextPayload : (G).Site → ℕ)
    (used : ex = true → ∀ v, nextPayload v ≤
      (subdividePrivatePrograms N routes oldID newID portID old v).program.expandedLoad) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.publicNodes
  apply localRecords_of_singletons G ex hist data pub nextPayload
  intro z
  let M := localRecords G ex hist data (fun u => u = z)
  have exchange := exchange_site_records G ex hist data pub nextPayload z
  change _ + boxCost ex (hist z) (data z) = M + boxCost ex (pub z) (nextPayload z) at exchange
  change _ ≤ 1040 * M
  cases z with
  | inl v =>
    have raw := raw_records_original N routes ex prior payload v
    change M = _ at raw
    have rows := (cuts_count N routes v oldID newID portID).trans
      ((input_rows N ex prior payload v).trans raw.symm.le)
    have cost : pub (.inl v) ≤ prior v + 1034*M :=
      (original_publicNodes N routes oldID newID portID v (old v).program).le.trans
        (Nat.add_le_add (cap v) (Nat.mul_le_mul_left _ rows))
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at exchange
      omega
    | true =>
      have size := (original_program_charges N routes v oldID newID portID (old v).program).2
      rw [(old v).size] at size
      have extra : nextPayload (.inl v) ≤ (old v).program.expandedLoad + incoming N v :=
        (used rfl (.inl v)).trans size.le
      have inc : incoming N v ≤ M := (CellAddresses.wireCapacity_le N id v prior payload).trans raw.symm.le
      have paid := work rfl v
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + nextPayload (.inl v))) at exchange
      omega
  | inr j =>
    have unit : 1 ≤ M := one_le_siteRecords G ex hist data (.inr j)
    have cost : pub (.inr j) = 1035 := relay_publicNodes N routes newID portID j
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at exchange
      omega
    | true =>
      have extra : nextPayload (.inr j) ≤ 0 := (used rfl (.inr j)).trans (relay_charges N routes newID portID j).2.le
      change _ + 1 = M + (pub (.inr j) + (1 + nextPayload (.inr j))) at exchange
      omega

/-- A regional public bound on the actual installed programs, assuming a public bound
on the earlier programs. The same estimate applies for every choice of private tables. -/
theorem publicPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (nextPayload : (G).Site → ℕ) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G false (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G false (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap false (by simp) nextPayload (by simp) test

/-- Both record modes on the actual subdivision charge the old descriptors. Expanded
records additionally charge the staged incidence suffix and the old private visits. -/
theorem bankPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap ex work _ (fun _ _ => le_rfl) test

end Packing.Inherited.Subdivision

namespace Epoch.Round.InitialSites

open Cover Crossing Shortening Packing.Inherited Packing.Inherited.Subdivision
open scoped Classical

variable {D d m n np : ℕ} {P I : Type} [Fintype P] [Fintype I] {R : Type*} [CommSemiring R]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {p : PlacedPack D P bits R I d} (s : InitialSites p L hδ)
    (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Install the actual old and relay programs at the sites of the realized physical leaf. -/
noncomputable def installedPublicPrograms (old : Site.Programs s.pack.layout) : Site.Programs p.pack.layout :=
  cast (congrArg (fun q : PlacedPack D P bits R I d => Site.Programs q.pack.layout) s.realizes.symm)
    (subdividePrivatePrograms s.pack.layout (s.routes.routes δ) oldID newID portID old)

/-- Both local record modes count the actual installed public words. Expanded mode also
accounts for the forced old incidence suffix at each retained site. -/
theorem installedBankPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ data.payload v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) ex
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  rcases s with ⟨input,r,rfl⟩
  intro tile
  have region := bankPrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload cap ex work
    (fun v => productAddress d (r.physical δ v) = tile)
  have raw := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hm tile
  change 1 + localRecords (input.layout.subdivide (r.routes δ)) ex _ _ _ ≤ _ at raw ⊢
  have scale (k : ℕ) : 1040 + 1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) region).trans
    ((scale _).le.trans (Nat.mul_le_mul_left 1040 raw))

/-- Each tile of the realized leaf satisfies the subdivision multiplier for its installed
public words, including every new endpoint tie and every relay equality. -/
theorem installedPublicPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout false data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) false
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) :=
  s.installedBankPrograms_within oldID newID portID old data cap false (by simp) M hm

/-- A cap at the input's certified route depth transfers across the exact pack and route
identifications and bounds the programs installed on the realized leaf. -/
theorem installedPublicPrograms_reindex_within {a : ℕ} {input : Pack D P bits R} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : Site.Programs input.layout) (data : RecordData input.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (M : ℕ)
    (hm : ∀ t, localRecords input.layout false data.prior data.payload
      (fun v => reduceMove a (route.origin v) = t) ≤ M) :
    let source := cast (congrArg (fun q : Pack D P bits R => Site.Programs q.layout) hp.symm) old
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID source)) false
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  exact s.installedPublicPrograms_within oldID newID portID old data cap M hm

end Epoch.Round.InitialSites

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicReplay
section
/-! # Public word bounds on the original normalized private programs

The public count at a site includes its record fields, guards and one name per
opaque box. Its private tables may be arbitrarily larger. The true program
and the numerical bank records follow the same histogram and the same two
cable orderings. The public record cap bounds the words printed in each tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse
open scoped Classical

/-- Exact public count and expanded work of a family of physical site programs. -/
abbrev Site.Programs.bankFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N := Subdivision.publicProgramData pr

/-- In descriptor mode only the public prior of each site enters the box charge. -/
theorem publicRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v)
    (test : N.Site → Prop) :
    localRecords N false pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N false data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : test v
  · simp only [hv,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,Site.Programs.bankFields,
      Subdivision.publicProgramData]
    exact Nat.add_le_add_right (hold v) 1
  · simp [hv]

/-- All public row words in a tested region fit the same descriptor-mode local record count.
The payload function can be arbitrary in this mode. -/
theorem publicWords_le_localRecords {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (programs : N.Site → Site) (prior payload : N.Site → ℕ) (hold : ∀ v, (programs v).publicNodes ≤ prior v)
    (test : N.Site → Prop) :
    testedWidth (fun v => (Packet.fieldList Packet.record (programs v).rows).length) test ≤
      localRecords N false prior payload test := by
  have box : testedWidth (fun v => (Packet.fieldList Packet.record (programs v).rows).length) test ≤
      testedWidth (fun v => boxCost false (prior v) (payload v)) test := by
    unfold testedWidth
    apply Finset.sum_le_sum
    intro v _
    by_cases h : test v
    · simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false]
      exact ((programs v).packetRows_le_publicNodes.trans (hold v)).trans (Nat.le_add_right ..)
    · simp [h]
  unfold localRecords
  omega

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round CellSparse
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- Every selected private program's public fields fit its own computed prior allowance. -/
theorem privatePrograms_public_le (hold : ∀ j v, (old j v).program.publicNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.publicNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_public_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm)
    (fun u => hold u.1 u.2) (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts
      oldID (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h

/-- Expanded work and visits fit the separate payload allowance. No private factor
body is added to the public allowance in this estimate. -/
theorem privatePrograms_expanded_le (hold : ∀ j v, (old j v).program.expandedLoad ≤ (data j).payload v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.expandedLoad ≤ (s.bankRecordData e q data).payload v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (previous u).staticNodes) (fun u => (data u.1).payload u.2)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨le_rfl,hold u.1 u.2⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.2

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [Field K] [NeZero D] in
set_option maxHeartbeats 1800000 in
private theorem nested_bankRelation (R : Site → ℕ → ℕ → Prop) (n : ℕ) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, R (pr i v).program ((data i).prior v) ((data i).payload v)) :
    ∀ v, let fields := parallelLeafData view n flat data
         let programs := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
         R (programs v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro v fields programs
    exact base 0 v
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
      (fun x => pr (copyIndex k n (j,x))) (fun x => base _) v

/-- Actual retained and freshly installed public words are dominated pointwise by the
public-only prior field on the original selected normalized histogram. -/
theorem replayPrivatePrograms_public_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.publicNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.publicNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_public_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The separate expanded field bounds the very same selected private programs. -/
theorem replayPrivatePrograms_expanded_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.expandedLoad ≤ (data i).payload v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.expandedLoad ≤ fields.payload v := by
  let R := fun (_ : ℕ) (s : Site) (_ p : ℕ) => s.expandedLoad ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_expanded_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The full routed descriptor cap on the flattened true site programs, including their
published guards and cable-end records, is suitable as the input to the next epoch. -/
theorem flatPrivatePrograms_publicRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) false T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N false current.bankFields.prior current.bankFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.publicNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_public_le store rows number rounds le_rfl flat data pr base q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := publicRecords_le N current flatFields fit test
  have history := F.replayBankRecords_bound store C cert false T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields false (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end
