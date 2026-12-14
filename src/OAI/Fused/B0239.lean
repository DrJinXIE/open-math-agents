-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0222
import Mathlib.Tactic.IntervalCases
import OAI.Fused.B0104
import Mathlib.Data.Nat.Size
import OAI.Fused.B0208
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log

-- SOURCE OAI.Computability.BorderVNP.RoutingISATableBounds
section
/-! # Address and width bounds of the physical scheduling arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

variable {l : TableLayout} {w : ℕ}

/-- Row-major addresses below a pair of in-range team indices fit in the square table. -/
theorem pairKey_bound {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    u*l.teams+v < l.teams^2 := by
  calc
    u*l.teams+v < (u+1)*l.teams := by rw [Nat.add_mul]; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hu

/-- A row-major triple address lies below the cubic table length. -/
theorem tripleKey_bound {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    (u*l.teams+v)*l.teams+j < l.teams^3 := by
  calc
    _ < (u*l.teams+v+1)*l.teams := by rw [Nat.add_mul (u*l.teams+v) 1 l.teams, one_mul]; omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (pairKey_bound hu hv)

/-- Unordered pair addresses occupy the declared square table. -/
theorem TableLayout.pairKey_lt {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.pairKey u v < l.teams^2 := pairKey_bound ((min_le_left ..).trans_lt hu) (max_lt hu hv)

/-- Every interval member represents an actual word address. -/
theorem TableLayout.Allocated.address {a : TableArray} {i : ℕ} (al : l.Allocated w) (hi : l.contains a i) :
    i < 2^w := hi.2.trans_le (al.fits a)

/-- The record count itself fits, since each actual record occupies seven words. -/
theorem TableLayout.Allocated.countFits (al : l.Allocated w) : l.count < 2^w := by
  have h : l.records+7*l.count ≤ 2^w := al.fits .records
  have : 0 < 2^w := by positivity
  omega

/-- The one-word squared loop bound covers the team count. -/
theorem TableLayout.Allocated.teamsFit (al : l.Allocated w) : l.teams < 2^w :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt al.square

/-- Every proper prefix of the oriented leg table is bounded by its terminal total. -/
theorem TableLayout.legPrefix_mono (l : TableLayout) (row : ℕ → TableRow) (u v : ℕ)
    {j k : ℕ} (h : j ≤ k) : l.legPrefix row u v j ≤ l.legPrefix row u v k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- Cumulative pair width is monotone as more transmission records are scanned. -/
theorem TableLayout.pairWidth_mono (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    {i j : ℕ} (h : i ≤ j) : l.pairWidth row i key ≤ l.pairWidth row j key :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- A nonlocal record's whole interval fits in the unordered-pair table entry
at the end of the scheduling pass. -/
theorem TableLayout.ordinal_add_width_le (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.ordinal row i + (row i).width ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hi
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

/-- Distinct nonlocal intervals on the same unordered pair occupy disjoint ordinal ranges. -/
theorem TableLayout.ordinal_order (l : TableLayout) (row : ℕ → TableRow) {i j : ℕ}
    (hij : i < j) (hi : (row i).first ≠ (row i).second) (hj : (row j).first ≠ (row j).second)
    (he : l.pairKey (row i).first (row i).second = l.pairKey (row j).first (row j).second) :
    l.ordinal row i + (row i).width ≤ l.ordinal row j := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hij
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hi, hj, ← he] using h

private theorem stride_le (period start width : ℕ) : Routing.strideCount period start width ≤ width := by
  unfold Routing.strideCount
  split
  · omega
  · have h := Nat.div_le_self (width-1-start) period
    omega

private theorem length_le (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) :
    l.partnerLength row u v j ≤ l.pairWidth row l.count (l.pairKey u j) := by
  unfold TableLayout.partnerLength
  split
  · rw [Routing.scheduledLength_formula]
    split
    · exact stride_le ..
    · omega
  · omega

private theorem key_injective {u : ℕ} (hu : u < l.teams) {j k : ℕ} (hj : j < l.teams)
    (hk : k < l.teams) (h : l.pairKey u j = l.pairKey u k) : j = k := by
  have hq := congrArg (· / l.teams) h
  have hr := congrArg (· % l.teams) h
  have pos : 0 < l.teams := by omega
  change (min u j*l.teams+max u j)/l.teams = (min u k*l.teams+max u k)/l.teams at hq
  change (min u j*l.teams+max u j)%l.teams = (min u k*l.teams+max u k)%l.teams at hr
  rw [Nat.mul_comm (min u j), Nat.mul_comm (min u k)] at hq
  simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt (max_lt hu hj),
    Nat.div_eq_of_lt (max_lt hu hk), Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (max_lt hu hj),
    Nat.mod_eq_of_lt (max_lt hu hk)] at hr
  omega

/-- An oriented leg never carries more bits than the sum of all transmission widths.
For a fixed endpoint, a record can contribute to at most one partner's length. -/
theorem TableLayout.legPrefix_le_sum (l : TableLayout) (row : ℕ → TableRow) {u : ℕ}
    (hu : u < l.teams) (v : ℕ) :
    l.legPrefix row u v l.teams ≤ ∑ j ∈ range l.count, (row j).width := by
  apply (Finset.sum_le_sum fun j (_ : j ∈ range l.teams) => length_le l row u v j).trans
  simp only [TableLayout.pairWidth]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : ∃ j ∈ range l.teams, (row i).first ≠ (row i).second ∧
      l.pairKey (row i).first (row i).second = l.pairKey u j
  · obtain ⟨j,hj,hq⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [hq]
    · intro k hk hkj
      split
      next h => exact (hkj (key_injective hu (Finset.mem_range.mp hk) (Finset.mem_range.mp hj) (h.2.symm.trans hq.2))).elim
      next => rfl
  · have hz : ∀ j ∈ range l.teams, ¬ ((row i).first ≠ (row i).second ∧
        l.pairKey (row i).first (row i).second = l.pairKey u j) := fun j hj hcond => h ⟨j,hj,hcond⟩
    rw [Finset.sum_eq_zero fun j hj => ite_eq_right (hz j hj)]
    exact Nat.zero_le _

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableSetup
section
/-! # Loading and validating the fixed scheduling frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Fixed-state evaluation of a public field read through scratch registers 62 and 63. -/
theorem readFrame_fixedEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- A public field read fits whenever its frame address fits. -/
theorem readFrame_fixedSafe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

set_option maxHeartbeats 1000000 in
/-- The setup fragment reads all configuration registers from the actual allocated frame,
rejecting small team counts. Under the layout assumptions it returns with memory intact. -/
theorem run_tableSetup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (al : l.Allocated w) (hf : (pub 0).val = l.frame)
    (hmem : l.frameFields (readings m)) :
    BoundedRun pub macros tableSetup s m tableSetup.slots
      (fun z => l.ready z ∧ z.mem = readings m) := by
  obtain ⟨ht,hr,hc,hw,ho,hu,hd⟩ := hmem
  have hR := al.teamCount
  have hs : l.teams*l.teams < 2^w := by simpa only [pow_two] using al.square
  have ha : l.frame+21 ≤ 2^w := al.fits .frame
  have wn : w ≠ 0 := by rintro rfl; simp at ha
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 20) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed tableSetup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 12 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [tableSetup, Code.block, readFrame_fixedEval, requireLt,
          Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, hf', ht,hr,hc,hw,ho,hu,hd,
          hR, TableLayout.regValue]
    · simp (config := { decide := true }) [tableSetup, Code.block, readFrame_fixedEval, requireLt,
        Code.fixedEval, Code.evalNat, NatState.ofWords, hf', ht, hR]
  · simp (config := { decide := true }) [tableSetup, Code.block, requireLt, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, readFrame_fixedEval, NatState.ofWords,
      hf', ht,hR,hs, fs _ _ _ (by decide : (1 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 20), fs _ _ _ (by decide : (13 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (16 : Word 8).val ≤ 20), fs _ _ _ (by decide : (17 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (18 : Word 8).val ≤ 20), fs _ _ _ (by decide : (20 : Word 8).val ≤ 20)]
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableAddressImage
section
/-! # The scheduler's word image gives the abstract routing address tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The unordered pair-width array as the matrix required by the round-robin layout. -/
def TableLayout.widthMatrix (l : TableLayout) (row : ℕ → TableRow) (u v : Fin l.teams) : ℕ :=
  l.pairWidth row l.count (u.val*l.teams+v.val)

/-- The word-level partner length equals the public schedule's list length. -/
theorem TableLayout.partnerLength_eq (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.partnerLength row u v j = Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j) := by
  simp only [TableLayout.partnerLength, u.isLt, v.isLt, j.isLt, and_self, dite_true]
  by_cases h : u = j
  · subst j
    simp [Routing.scheduledLength]
  · rw [Routing.demand, ite_eq_right h]
    rfl

/-- Every word of the cubic prefix array equals its corresponding abstract base offset. -/
theorem TableLayout.legPrefix_eq_baseOffset (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.legPrefix row u v j = Routing.baseOffset (l.widthMatrix row) u v j := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => l.partnerLength_eq row u v (Fin.castLE j.isLt.le i)

/-- The square array of used lengths agrees with the oriented load computed from actual
cyclic relay assignment. -/
theorem TableLayout.legPrefix_eq_legLoad (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (u v : Fin l.teams) : l.legPrefix row u v l.teams = Routing.legLoad hR (l.widthMatrix row) u v := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => (l.partnerLength_eq row u v j).trans (Routing.scheduledLength_eq ..)

/-- The four constructed arrays and the complement of their allocated workspace. -/
structure TableLayout.Image (l : TableLayout) (row : ℕ → TableRow) (before after : ℕ → ℕ) : Prop where
  /-- The square width table includes the unused lower triangle. -/
  widths : ∀ k < l.teams^2, after (l.widths+k) = l.pairWidth row l.count k
  /-- Record ordinals agree with the prefix before that record. -/
  ordinals : ∀ i < l.count, after (l.ordinals+i) = l.ordinal row i
  /-- Every oriented partner prefix is present. -/
  offsets : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
    after (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All oriented totals are present. -/
  totals : ∀ u < l.teams, ∀ v < l.teams,
    after (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- No memory outside the four output arrays was written. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x →
    ¬ l.contains .offsets x → ¬ l.contains .used x → after x = before x

/-- The constructed physical arrays satisfy the frame-addressed `AddressTables`
predicate consumed by the endpoint and relay code. -/
theorem TableLayout.Image.addressTables {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before after : ℕ → ℕ} (image : l.Image row before after) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    AddressTables al.teamCount (l.widthMatrix row) pub after := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub after i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  obtain ⟨ht,_,_,_,ho,hu,_⟩ := loaded
  refine ⟨(frame 1 (by decide)).trans ht, fun u v j => ?_, fun u v => ?_⟩
  · rw [frame 17 (by decide), ho, image.offsets _ u.isLt _ v.isLt _ j.isLt]
    exact l.legPrefix_eq_baseOffset row u v j
  · rw [frame 18 (by decide), hu, image.totals _ u.isLt _ v.isLt]
    exact l.legPrefix_eq_legLoad row al.teamCount u v

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableIntervalImage
section
/-! # The accumulating unordered width and ordinal arrays

One store saves the old pair width at the record's ordinal slot. A nonlocal record
then updates its single pair-width entry. This recurrence proves the exact prefix
image and preserves all addresses outside the two writable arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory update for one complete interval in the record pass. -/
def TableLayout.storeRecord (l : TableLayout) (r : TableRow) (i : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let k := l.widths+l.pairKey r.first r.second
  if r.first = r.second then Function.update mem (l.ordinals+i) 0
  else Function.update (Function.update mem (l.ordinals+i) (mem k)) k (mem k+r.width)

/-- The full width table, completed ordinal prefix, and preserved external contents
after processing exactly the first `i` descriptors. -/
structure TableLayout.IntervalImage (l : TableLayout) (row : ℕ → TableRow)
    (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The square table records every unordered pair's cumulative width. -/
  widths : ∀ k < l.teams^2, mem (l.widths+k) = l.pairWidth row i k
  /-- Every processed interval has the starting ordinal of that interval. -/
  ordinals : ∀ j < i, mem (l.ordinals+j) = l.ordinal row j
  /-- Other arrays and unallocated addresses retain their initial contents. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x → mem x = before x

/-- A transmission's accessed fields lie in the actual allocated record array. -/
theorem TableLayout.contains_record {l : TableLayout} {i q : ℕ} (hi : i < l.count) (hq : q < 7) :
    l.contains .records (7*i+l.records+q) := by
  change l.records ≤ _ ∧ _ < l.records+7*l.count
  omega

/-- Neither of the two output stores can alter a source descriptor. -/
theorem TableLayout.IntervalImage.recordsMatch {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (initial : l.recordsMatch row before) : l.recordsMatch row mem := by
  intro j hj
  have hold (q : ℕ) (hq : q < 7) : mem (7*j+l.records+q) = before (7*j+l.records+q) :=
    h.outside _ (al.separate .records .widths _ (by decide) (l.contains_record hj hq))
      (al.separate .records .ordinals _ (by decide) (l.contains_record hj hq))
  have e := initial j hj
  dsimp only
  rw [← Nat.add_zero (7*j+l.records), hold 0 (by decide), Nat.add_zero, hold 1 (by decide),
    hold 2 (by decide), hold 3 (by decide)]
  exact e

/-- The prefix invariant is preserved by the exact ordinal and width stores. -/
theorem TableLayout.IntervalImage.store {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (fit : l.RowsFit w row) (hi : i < l.count) :
    l.IntervalImage row before (i+1) (l.storeRecord (row i) i mem) := by
  have hk : (l.pairKey (row i).first (row i).second) < l.teams^2 := l.pairKey_lt (fit.labels i hi).2.1 (fit.labels i hi).2.2
  have ha : l.contains .widths (l.widths+(l.pairKey (row i).first (row i).second)) := l.contains_offset (a := .widths) hk
  have ho : l.contains .ordinals (l.ordinals+i) := l.contains_offset (a := .ordinals) hi
  have disjoint (k j : ℕ) (kfit : k < l.teams^2) (jfit : j < l.count) : l.widths+k ≠ l.ordinals+j :=
    fun e => al.separate .widths .ordinals _ (by decide) (l.contains_offset (a := .widths) kfit)
      (e ▸ l.contains_offset (a := .ordinals) jfit)
  constructor
  · intro k kfit
    have hd := disjoint k i kfit hi
    rw [TableLayout.pairWidth, Finset.sum_range_succ]
    by_cases eq : (row i).first = (row i).second
    · simp only [TableLayout.storeRecord, eq, ite_true, Function.update_of_ne hd,
        ne_eq, not_true_eq_false, false_and, ite_false, Nat.add_zero]
      exact h.widths k kfit
    · by_cases he : (l.pairKey (row i).first (row i).second) = k
      · subst k
        simpa [TableLayout.storeRecord, eq, TableLayout.pairWidth] using congrArg (· + (row i).width) (h.widths (l.pairKey (row i).first (row i).second) hk)
      · have hn : l.widths+k ≠ l.widths+(l.pairKey (row i).first (row i).second) := by omega
        simp only [TableLayout.storeRecord, eq, ite_false, Function.update_of_ne hn, Function.update_of_ne hd,
          he, and_false, Nat.add_zero]
        exact h.widths k kfit
  · intro j hj
    have hji : j ≤ i := by omega
    have hd := (disjoint (l.pairKey (row i).first (row i).second) j hk (by omega)).symm
    by_cases e : j = i
    · subst j
      by_cases eq : (row i).first = (row i).second
      · simp only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_true, Function.update_self]
      · simpa only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_false, Function.update_of_ne hd,
          Function.update_self] using h.widths (l.pairKey (row i).first (row i).second) hk
    · have hn : l.ordinals+j ≠ l.ordinals+i := by omega
      by_cases eq : (row i).first = (row i).second <;>
        simpa [TableLayout.storeRecord, eq, Function.update_of_ne hd, Function.update_of_ne hn]
          using h.ordinals j (by omega)
  · intro x hn ho'
    have ha' : x ≠ l.widths+(l.pairKey (row i).first (row i).second) := fun e => hn (e ▸ ha)
    have ho'' : x ≠ l.ordinals+i := fun e => ho' (e ▸ ho)
    by_cases eq : (row i).first = (row i).second <;>
      simpa [TableLayout.storeRecord, eq, Function.update_of_ne ha', Function.update_of_ne ho'']
        using h.outside x hn ho'

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetMemory
section
/-! # Partial memory images for the nested offset-table scan

Two row-major cursors count the completed triple offsets and pair totals.
Stores never change addresses outside these two arrays. The width table is
therefore readable throughout the nested pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The computed triple and pair prefixes, together with frame preservation. -/
structure OffsetMemory (l : TableLayout) (row : ℕ → TableRow) (old mem : ℕ → ℕ)
    (off used : ℕ) : Prop where
  /-- All earlier partner offsets have been written. -/
  front : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams, (u*l.teams+v)*l.teams+j < off →
    mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All earlier oriented leg totals have been written. -/
  total : ∀ u < l.teams, ∀ v < l.teams, u*l.teams+v < used →
    mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- Every address outside the two output arrays retains its original word. -/
  other : ∀ i, ¬ l.contains .offsets i → ¬ l.contains .used i → mem i = old i

variable {l : TableLayout} {row : ℕ → TableRow} {old mem : ℕ → ℕ} {off used w : ℕ}

theorem OffsetMemory.empty : OffsetMemory l row old old 0 0 := by
  constructor <;> intros <;> omega

private theorem unpack {R u v i j : ℕ} (hv : v < R) (hj : j < R)
    (h : u*R+v=i*R+j) : u=i ∧ v=j := by
  have hR : 0 < R := by omega
  have hq := congrArg (· / R) h
  have hr := congrArg (· % R) h
  change (u*R+v)/R=(i*R+j)/R at hq
  change (u*R+v)%R=(i*R+j)%R at hr
  simp only [Nat.mul_comm u R, Nat.mul_comm i R, Nat.mul_add_div hR, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hj, Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hj] at hr
  exact ⟨hq,hr⟩

theorem offset_contains {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    l.contains .offsets (tripleIndex l.offsets l.teams u v j) := by
  simpa only [TableLayout.base, TableLayout.length, tripleIndex, Nat.add_comm l.offsets] using
    l.contains_offset (a := .offsets) (tripleKey_bound hu hv hj)

theorem used_contains {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.contains .used (pairIndex l.used l.teams u v) := by
  simpa only [TableLayout.base, TableLayout.length, pairIndex, Nat.add_comm l.used] using
    l.contains_offset (a := .used) (pairKey_bound hu hv)

/-- The width array is disjoint from both outputs throughout the pass. -/
theorem OffsetMemory.width {i : ℕ} (h : OffsetMemory l row old mem off used)
    (ha : l.Allocated w) (hi : i < l.teams^2) : mem (l.widths+i) = old (l.widths+i) := by
  have hmem : l.contains .widths (l.widths+i) := l.contains_offset hi
  exact h.other _ (ha.separate _ _ _ (by decide) hmem) (ha.separate _ _ _ (by decide) hmem)

/-- Storing the next partner prefix advances exactly the triple cursor. -/
theorem OffsetMemory.store_front {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (hj : j < l.teams) (ha : l.Allocated w)
    (h : OffsetMemory l row old mem ((u*l.teams+v)*l.teams+j) used) :
    OffsetMemory l row old
      (Function.update mem (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))
      ((u*l.teams+v)*l.teams+j+1) used := by
  have here := offset_contains hu hv hj
  constructor
  · intro a ha' b hb c hc hlt
    by_cases he : (a*l.teams+b)*l.teams+c = (u*l.teams+v)*l.teams+j
    · obtain ⟨hp,rfl⟩ := unpack hc hj he
      obtain ⟨rfl,rfl⟩ := unpack hb hv hp
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold tripleIndex; omega)]
      exact h.front a ha' b hb c hc (by omega)
  · intro a ha' b hb hp
    have hn := ha.separate _ _ _ (show TableArray.offsets ≠ .used by decide) here
    have hne : pairIndex l.used l.teams a b ≠ tripleIndex l.offsets l.teams u v j :=
      fun he => hn (he ▸ used_contains ha' hb)
    rw [Function.update_of_ne hne]
    exact h.total a ha' b hb hp
  · intro i h₁ h₂
    have hne : i ≠ tripleIndex l.offsets l.teams u v j := fun he => h₁ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

/-- Storing the terminal oriented leg total advances exactly the pair cursor. -/
theorem OffsetMemory.store_total {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (ha : l.Allocated w) (h : OffsetMemory l row old mem off (u*l.teams+v)) :
    OffsetMemory l row old
      (Function.update mem (pairIndex l.used l.teams u v) (l.legPrefix row u v l.teams))
      off (u*l.teams+v+1) := by
  have here := used_contains hu hv
  constructor
  · intro a ha' b hb c hc hp
    have hn := ha.separate _ _ _ (show TableArray.used ≠ .offsets by decide) here
    have hne : tripleIndex l.offsets l.teams a b c ≠ pairIndex l.used l.teams u v :=
      fun he => hn (he ▸ offset_contains ha' hb hc)
    rw [Function.update_of_ne hne]
    exact h.front a ha' b hb c hc hp
  · intro a ha' b hb hlt
    by_cases he : a*l.teams+b=u*l.teams+v
    · obtain ⟨rfl,rfl⟩ := unpack hb hv he
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold pairIndex; omega)]
      exact h.total a ha' b hb (by omega)
  · intro i h₁ h₂
    have hne : i ≠ pairIndex l.used l.teams u v := fun he => h₂ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduledLength
section
/-! # Reading the scheduled partner length with unsigned word instructions

The two conditional decrements count the omitted endpoints below the relay.
The quotient counts the residue positions of that relay among the pair's
transmissions. The division branch runs only when its numerator is nonnegative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A syntactic check that a named register is not written by a read-only fragment. -/
def Code.leaves (j : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (j ≠ d)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.leaves j && b.leaves j
  | _ => true

/-- Natural evaluation preserves every syntactically untouched register. -/
theorem Code.evalNat_leaves (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (j : Reg) (h : c.leaves j = true) : c.evalNat pub mem s j = s j := by
  induction c generalizing s with
  | seq a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ih₂ _ hb).trans (ih₁ _ ha)
  | ifLt x y a b ih₁ ih₂ | ifEq x y a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.evalNat]
    split
    · exact ih₁ _ ha
    · exact ih₂ _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- The word-level rank obtained by the two conditional decrements. -/
private def rankWord (a b v : ℕ) : ℕ :=
  let z := if a < v then v-1 else v
  if b < v then z-1 else z

private theorem rankWord_eq {a b v : ℕ} (hab : a < b) :
    rankWord a b v = Routing.unskip a (Routing.unskip b v) := by
  simp only [rankWord, Routing.unskip]
  split_ifs <;> omega

private def quotientWord : Code := .block [
  .binary .sub 28 18 1, .binary .sub 28 28 29, .binary .div 28 28 5, .binary .add 28 28 1]

private def rankTail : Code := .block [
  .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
  .ifLt 27 22 (.binary .sub 29 29 1) .nop, .ifLt 29 18 quotientWord .nop]

private theorem rankTail_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a b v W period : ℕ) (hab : a < b) (hper : 0 < period) (hW : W < 2^w)
    (h1 : s 1 = 1) (h5 : s 5 = period) (h18 : s 18 = W) (h22 : s 22 = v)
    (h26 : s 26 = a) (h27 : s 27 = b) (h28 : s 28 = 0) :
    rankTail.safeReadOnly w pub mem s ∧
      rankTail.evalNat pub mem s 28 = Routing.strideCount period (rankWord a b v) W := by
  have bound (k : ℕ) (hk : k < W) : (W-1-k)/period+1 < 2^w := by
    have := Nat.div_le_self (W-1-k) period
    omega
  by_cases h₁ : a < v <;> by_cases h₂ : b < v <;> by_cases h₃ : rankWord a b v < W
  all_goals
    simp only [rankWord,h₁,h₂,↓reduceIte] at h₃
    simp (config := {decide := true}) [rankTail, quotientWord, Code.block, Code.evalNat,
      Code.safeReadOnly, addressOp, addressOpFits, Routing.strideCount, rankWord,
      h1,h5,h18,h22,h26,h27,h28,h₁,h₂,h₃,not_le_of_gt,hper, bound] <;> omega

private def sortedLength : Code := .block [
  orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19, rankTail]

private theorem sorted_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (R base u v j W : ℕ) (hR : 2 < R) (hu : u ≠ j)
    (haddr : min u j*R+max u j+base < 2^w) (hW : W < 2^w)
    (hread : mem (min u j*R+max u j+base) = W)
    (h1 : s 1 = 1) (h3 : s 3 = R) (h5 : s 5 = R-2) (h8 : s 8 = base)
    (h21 : s 21 = u) (h22 : s 22 = v) (h23 : s 23 = j) (h28 : s 28 = 0) :
    sortedLength.safeReadOnly w pub mem s ∧ sortedLength.evalNat pub mem s 28 =
      Routing.strideCount (R-2) (rankWord (min u j) (max u j) v) W := by
  let a := min u j
  let b := max u j
  let o := (orderPair 21 23 26 27).evalNat pub mem s
  let p := (pairAddress 19 26 27 3 8).evalNat pub mem o
  let t := Function.update p (18 : Reg) (mem (p 19))
  have ho : o = Function.update (Function.update s 26 a) 27 b := by
    rcases lt_or_gt_of_ne hu with hij | hji
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hij,
        min_eq_left hij.le,max_eq_right hij.le]
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hji.not_gt,
        min_eq_right hji.le,max_eq_left hji.le]
  have hp : p = Function.update o 19 (a*R+b+base) := by
    simp (config := {decide := true}) [p,pairAddress,Code.block,Code.evalNat,addressOp,ho,h3,h8]
  have ht : t = Function.update p 18 W := by
    simp [t,hp,a,b,hread]
  have hab : a < b := by dsimp [a,b]; omega
  have tail := rankTail_spec pub mem t a b v W (R-2) hab (by omega) hW
    (by simp (config := {decide := true}) [ht,hp,ho,h1])
    (by simp (config := {decide := true}) [ht,hp,ho,h5])
    (by simp [ht])
    (by simp (config := {decide := true}) [ht,hp,ho,h22])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho,h28])
  constructor
  · change (orderPair 21 23 26 27).safeReadOnly w pub mem s ∧
      (pairAddress 19 26 27 3 8).safeReadOnly w pub mem o ∧ True ∧ rankTail.safeReadOnly w pub mem t
    refine ⟨?_,?_, trivial,tail.1⟩
    · simp [orderPair,Code.block,Code.safeReadOnly]
    · simp (config := {decide := true}) [pairAddress, Code.block, Code.safeReadOnly, Code.evalNat,
        addressOpFits,addressOp,ho,h3,h8,a,b]
      omega
  · exact tail.2

/-- The scheduled length fragment is safe and reads exactly the partner's scheduled length. -/
theorem scheduledLengthWord_spec {w : ℕ} {l : TableLayout} (row : ℕ → TableRow)
    (pub : Arg → ℕ) (s : NatState) (al : l.Allocated w) (fit : l.RowsFit w row)
    (hr : l.ready s) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : s.reg 21 = u) (h22 : s.reg 22 = v) (h23 : s.reg 23 = j)
    (hw : ∀ i < l.teams^2, s.mem (l.widths+i) = l.pairWidth row l.count i) :
    scheduledLengthWord.safeReadOnly w pub s.mem s.reg ∧
      scheduledLengthWord.evalNat pub s.mem s.reg 28 = l.partnerLength row u v j := by
  let t := Function.update s.reg (28 : Reg) (s.reg 0)
  have h0 : s.reg 0 = 0 := hr 0 (by decide)
  have regs (i : Reg) (hi : i ≠ 28) : t i = s.reg i := Function.update_of_ne hi ..
  have h21' := (regs 21 (by decide)).trans h21
  have h22' := (regs 22 (by decide)).trans h22
  have h23' := (regs 23 (by decide)).trans h23
  have h28' : t 28 = 0 := (Function.update_self ..).trans h0
  have he : l.partnerLength row u v j =
      if u ≠ j ∧ v ≠ u ∧ v ≠ j then
        Routing.strideCount (l.teams-2) (Routing.unskip (min u j) (Routing.unskip (max u j) v))
          (l.pairWidth row l.count (l.pairKey u j)) else 0 := by
    simp only [TableLayout.partnerLength, hu,hv,hj,true_and,↓reduceDIte,Routing.scheduledLength_formula,
      ne_eq, Fin.mk.injEq, Fin.coe_min, Fin.coe_max]
  let guard := Code.ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop sortedLength))
  change (True ∧ guard.safeReadOnly w pub s.mem t) ∧ guard.evalNat pub s.mem t 28 = _
  rw [he]
  by_cases h₁ : u = v
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h₁,h28']
  by_cases h₂ : u = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h28']
  by_cases h₃ : v = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h₃,h28']
  have hread := hw _ (l.pairKey_lt hu hj)
  have Wfit := (l.pairWidth_le_sum row (i := l.count) le_rfl (l.pairKey u j)).trans_lt fit.widths
  have addr := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hu hj))
  have hs := sorted_spec pub s.mem t l.teams l.widths u v j _ al.teamCount h₂
    (by simpa [TableLayout.base,TableLayout.pairKey,Nat.add_comm l.widths] using addr) Wfit
    (by simpa [TableLayout.pairKey,Nat.add_comm l.widths] using hread)
    ((regs 1 (by decide)).trans (hr 1 (by decide))) ((regs 3 (by decide)).trans (hr 3 (by decide)))
    ((regs 5 (by decide)).trans (hr 5 (by decide))) ((regs 8 (by decide)).trans (hr 8 (by decide)))
    h21' h22' h23' h28'
  rw [ite_eq_left (show u ≠ j ∧ v ≠ u ∧ v ≠ j from ⟨h₂,Ne.symm h₁,h₃⟩)]
  simpa only [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₁,h₂,h₃,↓reduceIte,
    true_and, rankWord_eq (show min u j < max u j by omega)] using hs

/-- Actual native scheduled-length execution, preserving the physical memory and every
register outside the instruction fragment's scratch destinations. -/
theorem scheduledLengthWord_run {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j)
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    ∃ es t, Runs pub macros scheduledLengthWord s m es t m ∧ traceCost es ≤ scheduledLengthWord.slots ∧
      l.ready (.ofWords t m) ∧ readings t 28 = l.partnerLength row u v j ∧
      ∀ i : Reg, scheduledLengthWord.leaves i = true → readings t i = readings s i := by
  obtain ⟨safe, eval⟩ := scheduledLengthWord_spec row (readings pub) (.ofWords s m) al fit hr
    hu hv hj h21 h22 h23 hw
  obtain ⟨es,t,r,cost,he⟩ := scheduledLengthWord.runReadOnly (w := w) pub macros m s safe
  refine ⟨es,t,r,cost,?_,(congrFun he 28).trans eval,fun i hi => (congrFun he i).trans
    (scheduledLengthWord.evalNat_leaves _ _ _ i hi)⟩
  intro i hi
  exact (congrFun he i).trans ((scheduledLengthWord.evalNat_protected _ _ _
    (lo := 13) (by decide) i (by omega)).trans (hr i hi))

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementPass
section
/-! # Native placement of private descriptions after supplied cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

/-- Geometry and public dimensions read at the start of the placement pass. -/
structure Layout where
  /-- Start of the public frame. -/
  frame : ℕ
  /-- The two-word placement table for original sites. -/
  raw : ℕ
  /-- Number of original sites. -/
  entries : ℕ
  /-- Padded description width. -/
  desc : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Number of physical cables. -/
  cables : ℕ
  /-- Base of the two incidence words per cable. -/
  incidence : ℕ
  /-- Reserved address capacity for the checked report tail following supplied words. -/
  gap : ℕ

/-- Supplied counts follow the two incidence entries of each physical cable. -/
def Layout.supplied (l : Layout) := l.incidence+2*l.cables

/-- Zero-initialized running counts immediately follow the supplied counts. -/
def Layout.scratch (l : Layout) := l.supplied+l.cells

/-- Original cell destination in the first word of a placement record. -/
def Layout.owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) := before (l.raw+2*i)

/-- Total private description width in earlier records assigned to cell `c`. -/
def prefixCounts (owner : ℕ → ℕ) (desc i c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if owner j = c then desc else 0

/-- Read public configuration, calculate the two count-array pointers, and clear the row index. -/
def setup : Code := .block [
  .constant 1 1, .constant 2 2, readFrame 3 62 63 64, readFrame 4 62 63 66,
  readFrame 5 62 63 69, readFrame 6 62 63 87, readFrame 7 62 63 11,
  readFrame 8 62 63 7, .binary .mul 8 2 8, .binary .add 6 6 8,
  .binary .add 7 6 7, readFrame 9 62 63 92, .constant 8 8, .binary .add 9 9 8,
  .load 9 9, .constant 10 0]

/-- Read the original cell, write its new private slot, and add one description
width to that cell's running count. -/
def step : Code := .block [
  .binary .mul 11 2 10, .binary .add 11 3 11, .load 12 11, .binary .add 11 11 1,
  .binary .add 13 6 12, .load 14 13, .binary .add 15 7 12, .load 16 15,
  .binary .add 17 14 9, .binary .add 17 17 16, .store 11 17, .binary .add 16 16 5, .store 15 16,
  .binary .add 10 10 1]

/-- The pass traverses the original sites exactly once. -/
def program : Code := .seq setup (.whileLt 10 4 step)

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellBanks
section
/-! # Assigning physical receiving banks to the chosen cell owners

The label digit in the declared coordinate selects the greedy group owner.
The native loop writes both this team number and the address of the cell's
fixed-stride scratch bank to the two-word table in frame position 72.
Only the addresses of the banks are constructed. Unused space in the
reserved stride is never traversed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

/-- Layout of cell labels, team assignments and destination bank directory. -/
structure Layout where
  /-- Primary scratch frame. -/
  frame : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Coordinate alphabet size. -/
  groups : ℕ
  /-- Base of the cell label codes. -/
  labels : ℕ
  /-- Base of the greedy owner word for each group. -/
  owners : ℕ
  /-- Output table of pairs of words. -/
  dest : ℕ
  /-- Base of the receiving bank arena. -/
  bankStart : ℕ
  /-- Fixed address stride between two consecutive cell banks. -/
  stride : ℕ
  /-- Base of the powers of the coordinate alphabet. -/
  powers : ℕ
  /-- Cube control block holding the chosen coordinate. -/
  header : ℕ
  /-- Shared address controls for the cell bank and task directories. -/
  controls : ℕ
  /-- Publicly declared coordinate index. -/
  axis : ℕ
  /-- The positional factor used to decode this coordinate. -/
  place : ℕ

/-- The actual values and pointers read from the previously constructed memory. -/
def Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+11)=l.cells ∧ mem (l.frame+74)=l.groups ∧ mem (l.frame+48)=l.labels ∧
  mem (l.frame+77)=l.owners ∧ mem (l.frame+72)=l.dest ∧ mem (l.frame+62)=l.powers ∧
  mem (l.frame+63)=l.header ∧ mem (l.frame+92)=l.controls ∧ mem (l.header+5)=l.axis ∧
  mem (l.powers+l.axis)=l.place ∧ mem (l.controls+9)=l.bankStart ∧ mem (l.controls+10)=l.stride

/-- Numeric bounds ensure every addressed word and every intermediate product fits. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Nonempty group alphabet. -/
  positive : 0 < l.groups
  /-- Nonzero place value. -/
  divisor : 0 < l.place
  /-- All fixed frame offsets and immediate constants fit. -/
  frameRoom : l.frame+93 < 2^w
  /-- The declared coordinate word is accessible. -/
  headerRoom : l.header+5 < 2^w
  /-- Its precomputed positional divisor is accessible. -/
  powerRoom : l.powers+l.axis < 2^w
  /-- Both bank controls are accessible. -/
  controlRoom : l.controls+10 < 2^w
  /-- All labels are accessible. -/
  labelRoom : l.labels+l.cells ≤ 2^w
  /-- All group owners are accessible. -/
  ownerRoom : l.owners+l.groups ≤ 2^w
  /-- The table has two words per cell and its end counter fits. -/
  tableRoom : l.dest+2*l.cells < 2^w
  /-- The entire physical cell-bank allocation fits. -/
  bankRoom : l.bankStart+l.cells*l.stride < 2^w
  /-- Writes cannot affect labels still to be processed. -/
  labelsOff : l.labels+l.cells ≤ l.dest ∨ l.dest+2*l.cells ≤ l.labels
  /-- Writes cannot affect the owner lookups. -/
  ownersOff : l.owners+l.groups ≤ l.dest ∨ l.dest+2*l.cells ≤ l.owners

/-- The group owning one cell, read as a base-alphabet digit of its actual label. -/
def Layout.group (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := (mem (l.labels+c)/l.place)%l.groups

/-- The owner's team word for one cell. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := mem (l.owners+l.group mem c)

/-- Address of this cell's first supplied input word. -/
def Layout.bank (l : Layout) (c : ℕ) : ℕ := l.bankStart+c*l.stride

/-- Load all static and dynamically produced words before any directory writes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 11,readFrame 4 62 63 74,readFrame 5 62 63 48,
  readFrame 6 62 63 77,readFrame 7 62 63 72,readFrame 17 62 63 92,
  .constant 18 9,.binary .add 17 17 18,.load 8 17,
  .binary .add 17 17 1,.load 9 17,
  readFrame 17 62 63 63,.constant 18 5,.binary .add 17 17 18,.load 18 17,
  readFrame 17 62 63 62,.binary .add 17 17 18,.load 10 17,
  requireLt 0 4,requireLt 0 10,.copy 11 0]

/-- Compute one group digit, fetch its true owner, and emit the two destination
words before advancing the cell cursor. -/
def step : Code := .block [
  .binary .add 13 5 11,.load 12 13,.binary .div 12 12 10,.binary .mod 12 12 4,
  .binary .add 13 6 12,.load 14 13,.binary .mul 15 11 2,.binary .add 15 7 15,
  .store 15 14,.binary .add 15 15 1,.binary .mul 16 11 9,.binary .add 16 8 16,
  .store 15 16,.binary .add 11 11 1]

/-- Complete native construction of the two-word cell receiving directory. -/
def install : Code := .seq setup (.whileLt 11 3 step)

/-- Exact output memory on the completed prefix, including all outside words. -/
def Layout.written (l : Layout) (orig : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => orig
  | i+1 => Function.update (Function.update (l.written orig i) (l.dest+2*i) (l.owner orig i))
      (l.dest+2*i+1) (l.bank i)

/-- Reads outside the output prefix still see the original word. -/
theorem Layout.written_outside (l : Layout) (orig : ℕ → ℕ) (i a : ℕ)
    (off : a < l.dest ∨ l.dest+2*i ≤ a) : l.written orig i a = orig a := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [written, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih (by omega)

/-- Both physical words of every processed cell have the prescribed values. -/
theorem Layout.written_at (l : Layout) (orig : ℕ → ℕ) {i c : ℕ} (h : c < i) :
    l.written orig i (l.dest+2*c) = l.owner orig c ∧
      l.written orig i (l.dest+2*c+1) = l.bank c := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : c=i
    · subst c
      simp only [written, Function.update_self, Function.update_of_ne (by omega : l.dest+2*i ≠ l.dest+2*i+1)]
      exact ⟨trivial,trivial⟩
    · have hi : c < i := by omega
      simpa only [written, Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i)] using ih hi

/-- Registers retained throughout the counted scan. -/
def Layout.Ready (l : Layout) (z : NatState) (i : ℕ) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=l.cells ∧ z.reg 4=l.groups ∧
  z.reg 5=l.labels ∧ z.reg 6=l.owners ∧ z.reg 7=l.dest ∧ z.reg 8=l.bankStart ∧
  z.reg 9=l.stride ∧ z.reg 10=l.place ∧ z.reg 11=i

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableClear
section
/-! # Clearing the upper and lower triangles of the pair-width table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Overwrite the first `n` words of the given interval with zero. -/
def zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a < base+n then 0 else mem a

/-- One native zero store extends the cleared prefix by precisely one word. -/
theorem extend_zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

/-- The entire square pair-width array is zeroed by native word stores. Every
other shared-memory address, including all record and frame words, is preserved. -/
theorem run_clearPairWidths {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (al : l.Allocated w) (s : Bank w) (m : Memory w)
    (ready : l.ready (.ofWords s m)) :
    BoundedRun pub macros clearPairWidths s m (4*l.teams^2+2)
      (fun z => l.ready z ∧ z.mem = zeroPrefix l.widths (l.teams^2) (readings m)) := by
  let b := Code.block [.binary .add 14 8 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 4 = l.teams^2 :=
    ⟨h.2.1, (h.1 4 (by decide)).trans (pow_two _).symm⟩
  have step (i : ℕ) (hi : i < l.teams^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h8 : z.reg 8 = l.widths := h.1 8 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := al.address (l.contains_offset (a := .widths) hi)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi al.square
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h8,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨TableLayout.ready_fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h8,h13,h0]
      rw [show z.mem = _ from h.2.2, extend_zeroPrefix]
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 b) (t := (l.teams^2-0)*(3+1)+1) (Q := P (l.teams^2))
    (fun u mu hu => run_counted_loop pub macros 13 4 b (l.teams^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨TableLayout.ready_fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.teams^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAConstants
section
/-! # Installing a fixed finite table through ordinary word instructions

Fixed gadget tables may be larger than the instruction set's immediate
literals. Each entry is constructed one binary digit at a time and stored
at its consecutive allocated address. The code depends only on the fixed
finite table. Its instruction count is independent of the processor input,
team count and runtime word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

open VPVNP VPVNP.BurstRAM

/-- Digits for a natural number, using its own minimal binary width. -/
def digits (x : ℕ) : List Bool := BurstRAM.wordBits (⟨x,Nat.lt_size_self x⟩ : Word x.size)

/-- Build one fixed value in register 58; register 57 holds one. -/
def literal : List Bool → Code
  | [] => .constant 58 0
  | b::bs => .seq (literal bs) (.seq (.binary .add 58 58 58)
      (if b then .binary .add 58 58 57 else .nop))

/-- Emit the indicated word, then advance the memory cursor. -/
def emitWord (x : ℕ) : Code :=
  .seq (literal (digits x)) (.seq (.store 56 58) (.binary .add 56 56 57))

/-- Statically linked word construction and consecutive stores. -/
def emitWords : List ℕ → Code
  | [] => .nop
  | x::xs => .seq (emitWord x) (emitWords xs)

/-- Set the output cursor from the real frame and install the table. -/
def atField (field : Word 8) (xs : List ℕ) : Code :=
  .block [readFrame 56 62 63 field,.constant 57 1,emitWords xs]

/-- The digits used to synthesize an entry decode to the prescribed natural. -/
theorem digits_value (x : ℕ) : TapeWord.value (digits x) = x := TapeWord.value_wordBits _

private theorem literal_eval (bits : List Bool) (pub : Arg → ℕ) (z : NatState) (one : z.reg 57 = 1) :
    (literal bits).fixedEval pub z =
      ⟨Function.update z.reg 58 (TapeWord.value bits),z.mem⟩ := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp (config := {decide:=true}) [literal, Code.fixedEval, Code.evalNat,
      ih, addressOp, TapeWord.value, one, Nat.two_mul, Nat.add_comm]

private theorem literal_safe (bits : List Bool) (w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 57=1) (room : TapeWord.value bits < 2^w) :
    (literal bits).fixedSafe w pub z := by
  induction bits with
  | nil => exact Nat.two_pow_pos w
  | cons b bs ih =>
    have tail : TapeWord.value bs < 2^w := by cases b <;> simp [TapeWord.value] at room <;> omega
    have head := ih tail
    cases b <;> simp (config := {decide:=true}) [literal,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOpFits,addressOp,literal_eval bs pub z one,one,head] <;>
      simp [TapeWord.value] at room <;> omega

/-- Synthesizing a representable natural with register 57 set to one safely writes
that natural to register 58 and preserves the rest of the state. -/
theorem literal_word_effect (x w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 57 = 1) (room : x < 2^w) :
    (literal (digits x)).fixedSafe w pub z ∧
      (literal (digits x)).fixedEval pub z = ⟨Function.update z.reg 58 x, z.mem⟩ := by
  rw [← digits_value x] at room
  refine ⟨literal_safe _ w pub z one room, ?_⟩
  simpa only [digits_value] using literal_eval (digits x) pub z one

/-- The full resulting memory after storing all the prescribed values. -/
def image : ℕ → List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | _, [], m => m
  | p, a::as, m => image (p+1) as (Function.update m p a)

/-- The installed natural at every index is the prescribed finite-table word. -/
theorem image_at (p : ℕ) (xs : List ℕ) (m : ℕ → ℕ) (i : Fin xs.length) :
    image p xs m (p+i.val) = xs[i.val] := by
  have off (ys : List ℕ) (q a : ℕ) (h : a < q) (m' : ℕ → ℕ) : image q ys m' a = m' a := by
    induction ys generalizing q m' with
    | nil => rfl
    | cons y ys ih => rw [image,ih _ (by omega) _,Function.update_of_ne (by omega)]
  induction xs generalizing p m with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [image,off as (p+1) p (by omega)]
    · simpa [image,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (p+1) (Function.update m p a) j

/-- Outside the actual table, installing it preserves the old word. -/
theorem image_outside (p : ℕ) (xs : List ℕ) (m : ℕ → ℕ) (a : ℕ)
    (h : a < p ∨ p+xs.length ≤ a) : image p xs m a = m a := by
  induction xs generalizing p m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [image, ih _ _ (by omega), Function.update_of_ne (by omega)]

private theorem emitWords_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (xs : List ℕ) (p : ℕ) (s : Bank w) (m : Memory w)
    (cursor : readings s 56 = p) (one : readings s 57 = 1)
    (room : p+xs.length < 2^w) (values : ∀ x ∈ xs, x < 2^w) :
    BoundedRun pub mac (emitWords xs) s m (emitWords xs).slots
      (fun z ↦ z.mem = image p xs (readings m)) := by
  induction xs generalizing p s m with
  | nil => exact ⟨_,s,m,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | cons x xs ih =>
    have vx := values x (by simp)
    have succ : p+1 < 2^w := by simp at room; omega
    let z := NatState.ofWords s m
    have r56 : z.reg 56 = p := cursor
    have r57 : z.reg 57 = 1 := one
    have orig : z.mem = readings m := rfl
    have lit := literal_safe (digits x) w (readings pub) z one (by rwa [digits_value])
    have val := literal_eval (digits x) (readings pub) z one
    have safe : (emitWord x).fixedSafe w (readings pub) z := by
      simp (config := {decide:=true}) [emitWord,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        addressOpFits,lit,val,r57,r56,succ]
    apply ((emitWord x).runFixed pub mac s m safe).seq
    intro t mt h
    change NatState.ofWords t mt = (emitWord x).fixedEval (readings pub) z at h
    have result : readings t 56 = p+1 ∧ readings t 57 = 1 ∧ readings mt = Function.update (readings m) p x := by
      change (NatState.ofWords t mt).reg 56 = _ ∧ (NatState.ofWords t mt).reg 57 = _ ∧
        (NatState.ofWords t mt).mem = _
      rw [h]
      simp (config := {decide:=true}) [emitWord, Code.fixedEval, Code.evalNat,val,r56,r57,orig,addressOp,digits_value]
    obtain ⟨next,kept,updated⟩ := result
    have tail := ih (p+1) t mt next kept (by simp at room; omega) (fun y hy ↦ values y (by simp [hy]))
    exact tail.mono le_rfl (fun st hs ↦ by simpa only [image,←updated] using hs)

/-- On a real addressed destination and representable table entries, the
emitted finite program constructs the exact table within its fixed slot count. -/
theorem atField_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (field : Word 8) (xs : List ℕ) (p : ℕ)
    (hf : readings pub 0+field.val < 2^w) (hp : readings m (readings pub 0+field.val) = p)
    (hw : 1 < 2^w) (room : p+xs.length < 2^w) (values : ∀ x ∈ xs, x < 2^w) :
    BoundedRun pub mac (atField field xs) s m (atField field xs).slots
      (fun z ↦ z.mem = image p xs (readings m)) := by
  apply ((readFrame 56 62 63 field).runFixed pub mac s m (readFrame_fixedSafe _ _ _ _ _ hf)).seq
  intro t mt h
  have cur : readings t 56=p ∧ readings mt = readings m := by
    change (NatState.ofWords t mt).reg 56=p ∧ (NatState.ofWords t mt).mem=_
    rw [h,readFrame_fixedEval]
    simp [NatState.ofWords,hp]
  let u := Function.update t 57 (Fin.ofNat (2^w) 1)
  have init : Runs pub mac (.constant 57 1) t mt [tick w] u mt := Runs.localStep mt rfl rfl
  have one : readings u 57=1 := by simp [readings,u,Nat.mod_eq_of_lt hw]
  have start : readings u 56=p := by simpa (config := {decide:=true}) [readings,u] using cur.1
  obtain ⟨fs,v,mv,tail,cost,out⟩ := emitWords_run pub mac xs p u mt start one room values
  refine ⟨_,v,mv,init.seq tail,?_,by simpa only [cur.2] using out⟩
  change 1 + traceCost fs ≤ 1 + (emitWords xs).slots
  omega

end RoutingISA.Constants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubePowers
section
/-! # Installing the positional divisors for cube labels

For an alphabet of size d and a coordinates the fixed loop writes d^j in
position j of the table named by frame 62. The last multiplication also
fits because the full label count is d^a.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubePowers

open VPVNP.BurstRAM

/-- Read the public dimension, alphabet and destination; start at the zeroth power. -/
def setup : Code := .block [readFrame 30 62 63 59,readFrame 31 62 63 60,readFrame 32 62 63 62,
  .constant 33 0,.constant 34 1,.constant 35 1]

/-- Write one power and advance both the number and its position. -/
def step : Code := .block [.binary .add 36 32 33,.store 36 34,
  .binary .mul 34 34 30,.binary .add 33 33 35]

/-- Initialize every divisor used for decoding label coordinates. -/
def install : Code := .seq setup (.whileLt 33 31 step)

/-- The exact table after the first k consecutive powers have been stored. -/
def image (d base k : ℕ) (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a-base < k then d^(a-base) else m a

private theorem image_succ (d base i : ℕ) (m : ℕ → ℕ) :
    Function.update (image d base i m) (base+i) (d^i) = image d base (i+1) m := by
  funext a
  by_cases e : a=base+i
  · subst a; simp [image]
  · rw [Function.update_of_ne e]
    unfold image
    split_ifs <;> first | rfl | omega

/-- On a real fitted primary frame the fixed program writes the entire base-d
power table, retains the outside words, and uses at most 16+5a ticks. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d a base : ℕ)
    (hd : readings m (readings pub 0+59)=d) (ha : readings m (readings pub 0+60)=a)
    (hb : readings m (readings pub 0+62)=base) (dpos : 1 ≤ d)
    (fr : readings pub 0+62 < 2^w) (room : base+a < 2^w) (count : d^a < 2^w) :
    BoundedRun pub mac install s m (16+5*a) (fun z ↦ z.mem=image d base a (readings m)) := by
  let I (i : ℕ) (z : NatState) :=
    z.reg 30=d ∧ z.reg 31=a ∧ z.reg 32=base ∧ z.reg 33=i ∧ z.reg 34=d^i ∧ z.reg 35=1 ∧
      z.mem=image d base i (readings m)
  have hw : 1 < 2^w := by omega
  have fs (k : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 62) :
      (readFrame k 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by omega)
  have start : BoundedRun pub mac setup s m setup.slots (I 0) := by
    apply (setup.runFixed pub mac s m ?_).mono le_rfl
    · rintro z rfl
      simp (config := {decide:=true}) [I,setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
        NatState.ofWords,hd,ha,hb]
      funext addr; simp [image]
    · simp (disch := decide) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,fs,hw]
  have body (i : ℕ) (hi : i<a) (t : Bank w) (mt : Memory w) (inv : I i (.ofWords t mt)) :
      BoundedRun pub mac step t mt step.slots (I (i+1)) := by
    let z := NatState.ofWords t mt
    change I i z at inv
    obtain ⟨r30,r31,r32,r33,r34,r35,mem⟩ := inv
    have powFit : d^i*d < 2^w := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ dpos hi).trans_lt count
    apply (step.runFixed pub mac t mt ?_).mono le_rfl
    · rintro z' rfl
      change I (i+1) (step.fixedEval _ z)
      simp (config := {decide:=true}) [I,step,Code.block,Code.fixedEval,Code.evalNat,addressOp,r30,
        r31,r32,r33,r34,r35,mem,pow_succ,image_succ]
    · change step.fixedSafe w _ z
      simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,r30,r32,r33,r34,r35,powFit]
      omega
  have run := start.seq (fun t mt init ↦ run_counted_loop pub mac 33 31 step a step.slots I
    (fun _ _ hz ↦ ⟨hz.2.2.2.1,hz.2.1⟩) body 0 (Nat.zero_le _) t mt init)
  exact run.mono (by change 15+((a-0)*5+1) ≤ _; omega) fun _ h ↦ h.2.2.2.2.2.2

end RoutingISA.CubePowers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallModel
section
/-! # Static header for the dense cube declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

/-- The scalar values supplied by the primary routing frame. -/
structure Inputs where
  /-- Address of the first secondary word. -/
  header : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of directions. -/
  a : ℕ
  /-- Number of packet blocks. -/
  blocks : ℕ
  /-- Length of the geometry profile preceding the declaration. -/
  profile : ℕ
  /-- Largest legal declaration. -/
  cap : ℕ

/-- Primary-frame words read before any secondary store. -/
structure Inputs.Loaded (l : Inputs) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Alphabet size. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  a : frameField pub mem 60 = l.a
  /-- Packet block count. -/
  blocks : frameField pub mem 109 = l.blocks
  /-- Geometry profile length. -/
  profile : frameField pub mem 110 = l.profile
  /-- Declaration cap. -/
  cap : frameField pub mem 111 = l.cap

/-- Number of words in one dense array, including the zero lower triangle. -/
def Inputs.entries (l : Inputs) : ℕ := l.d*l.d*l.a

/-- First packet-bank address after both dense arrays and the directional totals. -/
def Inputs.packetBase (l : Inputs) : ℕ := l.header+13+2*l.entries+l.a

/-- Number of selector bits per complete packet row. -/
def Inputs.volume (l : Inputs) (n bits : ℕ) : ℕ := 2*l.blocks*(l.d.choose 2)^n*bits

/-- Static contents of the secondary header. Field five is the initial coordinate. -/
def Inputs.value (l : Inputs) (n bits : ℕ) : ℕ → ℕ
  | 0 => l.header+13
  | 1 => l.header+13+l.entries
  | 2 => l.entries
  | 3 => l.header+13+2*l.entries
  | 4 => l.a
  | 5 => 0
  | 6 => l.volume n bits
  | 7 => l.blocks
  | 8 => l.packetBase
  | 9 => l.profile
  | 10 => Nat.clog 2 l.a
  | 11 => Nat.clog 2 (l.cap+1)
  | 12 => l.cap
  | _ => 0

/-- Static installation replaces exactly the thirteen secondary words. -/
def Inputs.image (l : Inputs) (n bits : ℕ) (old : ℕ → ℕ) (addr : ℕ) : ℕ :=
  if l.header ≤ addr ∧ addr < l.header+13 then l.value n bits (addr-l.header) else old addr

/-- Word bounds for the concrete installation instructions, including intermediate products. -/
structure Inputs.Fits (l : Inputs) (w n bits frame : ℕ) : Prop where
  /-- Last primary-frame read. -/
  primary : frame+111 < 2^w
  /-- First packet-bank address, stored as a word. -/
  bank : l.packetBase < 2^w
  /-- Symbol-pair square used to compute the unordered-pair count. -/
  square : l.d*l.d < 2^w
  /-- All partial oriented packet counts fit, including the zero-digit prefix. -/
  packets : 2*l.blocks*max 1 ((l.d.choose 2)^n) < 2^w
  /-- Complete row length in selector bits. -/
  volume : l.volume n bits < 2^w
  /-- Exclusive bound for the row decoder. -/
  cap : l.cap+1 < 2^w

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallSetup
section
/-! # Loading frame scalars and calculating the dense cube bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM

/-- Load every primary input before modifying shared memory. Registers 21–33 hold the
thirteen output fields, in address order. The widths and volume are filled later. -/
def setup : Code := .block [readFrame 20 62 63 63, readFrame 34 62 63 59,
  readFrame 25 62 63 60, readFrame 28 62 63 109, readFrame 30 62 63 110,
  readFrame 33 62 63 111, .constant 1 1, .constant 26 0, .constant 37 2,
  .binary .mul 35 34 34, .binary .mul 23 35 25, .constant 21 13,
  .binary .add 21 20 21, .binary .add 22 21 23, .binary .add 24 22 23,
  .binary .add 29 24 25, .binary .sub 36 35 34, .binary .div 36 36 37,
  .binary .mul 40 37 28, .constant 27 0, .copy 45 25]

/-- Register contents for the entries which survive both size computations. -/
structure Static (l : Inputs) (r : Reg → ℕ) : Prop where
  /-- Cursor increment. -/
  one : r 1 = 1
  /-- Initial output cursor. -/
  header : r 20 = l.header
  /-- Computed rows. -/
  actual : r 21 = l.header+13
  /-- Declared rows. -/
  claimed : r 22 = l.header+13+l.entries
  /-- Length of each row array. -/
  entries : r 23 = l.entries
  /-- Start of the directional totals. -/
  totals : r 24 = l.header+13+2*l.entries
  /-- Direction count. -/
  a : r 25 = l.a
  /-- Initial coordinate value. -/
  chosen : r 26 = 0
  /-- Number of blocks. -/
  blocks : r 28 = l.blocks
  /-- Packet-bank base. -/
  bank : r 29 = l.packetBase
  /-- Geometry prefix. -/
  profile : r 30 = l.profile
  /-- Declaration cap. -/
  cap : r 33 = l.cap

/-- Scratch registers are outside the static output fields. -/
theorem Static.congr {l : Inputs} {r s : Reg → ℕ} (hs : Static l r)
    (keep : ∀ j : Reg, j.val ≤ 33 → j ≠ 27 → j ≠ 31 → j ≠ 32 → s j = r j) : Static l s := by
  rcases hs with ⟨h1,h20,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
  constructor <;> first | exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans (by assumption)

set_option maxHeartbeats 1800000 in
/-- The physical reads return the bank layout and initialize both accumulators. -/
theorem setup_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac setup s m setup.slots (fun z => Static l z.reg ∧ z.reg 40 = 2*l.blocks ∧
      z.reg 36 = l.d.choose 2 ∧ z.reg 27 = 0 ∧ z.reg 45 = l.a ∧ z.mem = readings m) := by
  rcases loaded with ⟨hh,hd,ha,hb,hp,hc⟩
  simp only [frameField] at hh hd ha hb hp hc
  have sz : l.d ≤ l.d*l.d := Nat.le_mul_self l.d
  have sub : l.d*l.d-l.d = l.d*(l.d-1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have pair : 2*l.blocks < 2^w := (show 2*l.blocks ≤ 2*l.blocks*max 1 ((l.d.choose 2)^n) by
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..))).trans_lt fit.packets
  have hbank := fit.bank
  simp only [Inputs.packetBase,Inputs.entries] at hbank
  have ff (dst : Reg) (f : Word 8) (st : NatState) (bound : f.val ≤ 111) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st :=
    readFrame_fixedSafe _ _ _ _ _ (lt_of_le_of_lt (Nat.add_le_add_left bound _) fit.primary)
  have square := fit.square
  apply (Code.runFixed setup pub mac s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · constructor <;> simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,
        Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,
        Inputs.entries,Inputs.packetBase,two_mul,Nat.add_assoc]
    all_goals simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,sub,Nat.choose_two_right]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,hh,hd,ha,hb,hp,hc,
      ff _ _ _ (by decide : (63 : Word 8).val ≤ 111),ff _ _ _ (by decide : (59 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (60 : Word 8).val ≤ 111),ff _ _ _ (by decide : (109 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (110 : Word 8).val ≤ 111),ff _ _ _ (by decide : (111 : Word 8).val ≤ 111),
      square,sz,pair]
    have hw : w ≠ 0 := by rintro rfl; simp at hbank
    omega

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallVolume
section
/-! # Computing the oriented selector volume with fixed native arithmetic -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A fixed number of accumulator instructions. The second source is unchanged. -/
def repeatOp (op : BinaryOp) (x y : Reg) : ℕ → Code
  | 0 => .nop
  | k+1 => .seq (repeatOp op x y k) (.binary op x x y)

/-- Each repeated arithmetic instruction is deterministic. -/
theorem repeatOp_deterministic (op : BinaryOp) (x y : Reg) (k : ℕ) :
    (repeatOp op x y k).deterministic = true := by
  induction k <;> simp [repeatOp,Code.deterministic, *]

private theorem repeat_effect (w : ℕ) (pub : Arg → ℕ) (z : NatState) (op : BinaryOp) (x y : Reg)
    (sep : y ≠ x) (f : ℕ → ℕ) (start : f 0 = z.reg x) (step : ∀ i, f (i+1) = addressOp op (f i) (z.reg y))
    (k : ℕ) (fits : ∀ i < k, addressOpFits w op (f i) (z.reg y)) :
    (repeatOp op x y k).fixedSafe w pub z ∧
    (repeatOp op x y k).fixedEval pub z = ⟨Function.update z.reg x (f k), z.mem⟩ := by
  induction k with
  | zero => simp [repeatOp,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,start]
  | succ k ih =>
    obtain ⟨safe,out⟩ := ih (fun i hi => fits i (by omega))
    simp only [repeatOp,Code.fixedSafe,Code.fixedEval,out,safe,true_and,Code.safeReadOnly,
      Code.evalNat,Function.update_self,Function.update_of_ne sep,Function.update_idem,← step]
    exact ⟨fits k (by omega),trivial⟩

/-- The fixed unrolling realizes the accumulator recurrence with exactly its final
natural value, preserving every other register and all of memory. -/
theorem repeatOp_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (op : BinaryOp) (x y : Reg) (sep : y ≠ x) (k : ℕ)
    (f : ℕ → ℕ) (start : f 0 = readings s x)
    (step : ∀ i, f (i+1) = addressOp op (f i) (readings s y))
    (fits : ∀ i < k, addressOpFits w op (f i) (readings s y)) :
    BoundedRun pub mac (repeatOp op x y k) s m (k+1) (fun z =>
      z.reg = Function.update (readings s) x (f k) ∧ z.mem = readings m) := by
  obtain ⟨safe,out⟩ := repeat_effect w (readings pub) (.ofWords s m) op x y sep f start step k fits
  have slots (i : ℕ) : (repeatOp op x y i).slots = i+1 := by
    induction i with
    | zero => rfl
    | succ j ih => simp [repeatOp,Code.slots,ih]
  apply (Code.runFixed _ pub mac s m safe).mono (slots k).le
  rintro _ rfl
  rw [out]
  exact ⟨rfl,rfl⟩

/-- Power by the alphabet-pair radix followed by fixed selector-width scaling. -/
def volumeCode (n bits : ℕ) : Code := .seq (repeatOp .mul 40 36 n) (repeatOp .add 27 40 bits)

private theorem pow_le_max {i n : ℕ} (x : ℕ) (hi : i ≤ n) : x^i ≤ max 1 (x^n) := by
  by_cases hx : 0 < x
  · exact (pow_le_pow_right' hx hi).trans (le_max_right ..)
  · obtain rfl : x = 0 := by omega
    cases i <;> simp

/-- The fixed program returns the selector volume without a large immediate operand. -/
theorem volumeCode_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (p40 : readings s 40 = 2*l.blocks) (p36 : readings s 36 = l.d.choose 2) (p27 : readings s 27 = 0) :
    BoundedRun pub mac (volumeCode n bits) s m ((n+1)+(bits+1)) (fun z =>
      z.reg 27 = l.volume n bits ∧ (∀ j : Reg, j ≠ 27 → j ≠ 40 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let f (k : ℕ) := 2*l.blocks*(l.d.choose 2)^k
  have recur (i : ℕ) : f (i+1) = addressOp .mul (f i) (readings s 36) := by
    simp [f,p36,addressOp,pow_succ,Nat.mul_assoc]
  have prefixFit (i : ℕ) (hi : i < n) : addressOpFits w .mul (f i) (readings s 36) := by
    change addressOp .mul (f i) (readings s 36) < _
    rw [← recur]
    exact (Nat.mul_le_mul_left _ (pow_le_max _ hi)).trans_lt fit.packets
  have first := repeatOp_run pub mac s m .mul 40 36 (by decide) n f (by simp [f,p40]) recur prefixFit
  apply first.seq
  rintro t mt ⟨regs,mem⟩
  have t40 : readings t 40 = f n := by rw [show readings t = _ from regs,Function.update_self]
  have t27 : readings t 27 = 0 := by rw [show readings t = _ from regs,Function.update_of_ne (by decide : (27:Reg) ≠ 40),p27]
  let g (k : ℕ) := f n * k
  have recg (i : ℕ) : g (i+1) = addressOp .add (g i) (readings t 40) := by
    simp [g,t40,addressOp,Nat.mul_succ]
  have bound (i : ℕ) (hi : i < bits) : addressOpFits w .add (g i) (readings t 40) := by
    change addressOp .add (g i) (readings t 40) < _
    rw [← recg]
    exact (Nat.mul_le_mul_left _ hi).trans_lt fit.volume
  apply (repeatOp_run pub mac t mt .add 27 40 (by decide) bits g (by simp [g,t27]) recg bound).mono le_rfl
  rintro z ⟨rz,mz⟩
  refine ⟨by rw [rz,Function.update_self]; rfl,?_,mz.trans mem⟩
  intro j j27 j40
  rw [rz,Function.update_of_ne j27,show readings t = _ from regs,Function.update_of_ne j40]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv
section
/-! # The physical ordinal table partitions each unordered demand list

Every bit of every nonlocal descriptor has exactly one position in its pair. Conversely,
every position below the stored pair width comes from one descriptor and one local bit.
Empty and co-located intervals contribute no positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A bit of a nonlocal descriptor for the specified unordered team pair. -/
abbrev TableLayout.RecordBit (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :=
  {x : Fin l.count × ℕ // (row x.1).first ≠ (row x.1).second ∧
    l.pairKey (row x.1).first (row x.1).second = key ∧ x.2 < (row x.1).width}

private theorem covers_prefix (l : TableLayout) (row : ℕ → TableRow) (key n q : ℕ)
    (hq : q < l.pairWidth row n key) :
    ∃ i < n, (row i).first ≠ (row i).second ∧ l.pairKey (row i).first (row i).second = key ∧
      l.ordinal row i ≤ q ∧ q < l.ordinal row i+(row i).width := by
  induction n with
  | zero => simp [TableLayout.pairWidth] at hq
  | succ n ih =>
    by_cases hprev : q < l.pairWidth row n key
    · obtain ⟨i,hi,hr⟩ := ih hprev
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hr⟩
    · have he : l.pairWidth row (n+1) key = l.pairWidth row n key +
          if (row n).first ≠ (row n).second ∧ l.pairKey (row n).first (row n).second = key then (row n).width else 0 :=
        Finset.sum_range_succ ..
      rw [he] at hq
      split at hq
      next h =>
        have ho : l.ordinal row n = l.pairWidth row n key := by simp [TableLayout.ordinal, h.1, h.2]
        exact ⟨n,Nat.lt_succ_self n,h.1,h.2,ho ▸ Nat.le_of_not_gt hprev,ho ▸ hq⟩
      next => omega

/-- Add the prefix before a descriptor to its local bit number. -/
def TableLayout.recordBitOrdinal (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    (b : l.RecordBit row key) : Fin (l.pairWidth row l.count key) :=
  ⟨l.ordinal row b.val.1+b.val.2, (Nat.add_lt_add_left b.property.2.2 _).trans_le
    ((l.ordinal_add_width_le row b.val.1.isLt b.property.1).trans_eq
      (congrArg (l.pairWidth row l.count) b.property.2.1))⟩

/-- The half-open intervals from distinct records of the same unordered pair are disjoint. -/
theorem TableLayout.recordBitOrdinal_injective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Injective (l.recordBitOrdinal row key) := by
  rintro ⟨⟨i,a⟩,hi⟩ ⟨⟨j,b⟩,hj⟩ eq
  have val := congrArg Fin.val eq
  change l.ordinal row i+a = l.ordinal row j+b at val
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hsep := l.ordinal_order row h hi.1 hj.1 (hi.2.1.trans hj.2.1.symm)
      have ha : a < (row i).width := hi.2.2
      omega
    · exact h
    · have hsep := l.ordinal_order row h hj.1 hi.1 (hj.2.1.trans hi.2.1.symm)
      have hb : b < (row j).width := hj.2.2
      omega
  subst j
  exact Subtype.ext (Prod.ext rfl (Nat.add_left_cancel val))

/-- Every bit of a physically transmitted demand list belongs to an actual descriptor. -/
theorem TableLayout.recordBitOrdinal_surjective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Surjective (l.recordBitOrdinal row key) := by
  intro q
  obtain ⟨i,hi,hne,hk,hle,hlt⟩ := covers_prefix l row key l.count q.val q.isLt
  refine ⟨⟨(⟨i,hi⟩,q.val-l.ordinal row i),hne,hk,by change q.val-l.ordinal row i < (row i).width; omega⟩,
    Fin.ext ?_⟩
  change l.ordinal row i + (q.val-l.ordinal row i) = q.val
  omega

/-- The exact bijection from nonlocal interval bits to the finite ordinal used for
round-robin relay assignment. Its forward map is the native prefix-plus-local-bit address. -/
noncomputable def TableLayout.recordBitsEquiv (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    l.RecordBit row key ≃ Fin (l.pairWidth row l.count key) :=
  Equiv.ofBijective (l.recordBitOrdinal row key) ⟨l.recordBitOrdinal_injective row key, l.recordBitOrdinal_surjective row key⟩

/-- In the final native table, reading a record's starting ordinal and adding its bit
offset gives the forward value of the descriptor bijection. -/
theorem TableLayout.Image.ordinal_read {l : TableLayout} {row : ℕ → TableRow} {before after : ℕ → ℕ}
    (image : l.Image row before after) (key : ℕ) (b : l.RecordBit row key) :
    after (l.ordinals+b.val.1)+b.val.2 = (l.recordBitsEquiv row key b).val :=
  congrArg (· + b.val.2) (image.ordinals _ b.val.1.isLt)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableIntervalKernel
section
/-! # The seven-word transmission scan on the physical instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem width_increment_fits {w i : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    (fit : l.RowsFit w row) (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.pairWidth row i (l.pairKey (row i).first (row i).second) + (row i).width < 2^w := by
  have h := (l.pairWidth_le_sum row (i := i+1) hi (l.pairKey (row i).first (row i).second)).trans_lt fit.widths
  simpa [TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

set_option maxHeartbeats 2000000 in
/-- The actual record kernel saves the previous pair width in the ordinal array and
increments the indicated pair. All arithmetic is certified from the allocated intervals
and the global width bound, including the carry check on a nonlocal interval. -/
theorem run_tabulateInterval {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before) (i : ℕ) (hi : i < l.count)
    (s : Bank w) (m : Memory w) (hreg : l.ready (.ofWords s m)) (h13 : (s 13).val = i)
    (image : l.IntervalImage row before i (readings m)) :
    BoundedRun pub macros tabulateInterval s m tabulateInterval.slots (fun z =>
      l.ready z ∧ z.reg 13 = i+1 ∧ z.mem = l.storeRecord (row i) i (readings m)) := by
  let z := NatState.ofWords s m
  have h0 : z.reg 0 = 0 := hreg 0 (by decide)
  have h1 : z.reg 1 = 1 := hreg 1 (by decide)
  have h2 : z.reg 2 = 2 := hreg 2 (by decide)
  have h3 : z.reg 3 = l.teams := hreg 3 (by decide)
  have h6 : z.reg 6 = l.records := hreg 6 (by decide)
  have h8 : z.reg 8 = l.widths := hreg 8 (by decide)
  have h11 : z.reg 11 = l.ordinals := hreg 11 (by decide)
  have h12 : z.reg 12 = 7 := hreg 12 (by decide)
  have h13' : z.reg 13 = i := h13
  have hm := image.recordsMatch al initial i hi
  dsimp only at hm
  obtain ⟨hk,hx,hy,hw⟩ := hm
  change z.mem (7*i+l.records) = (row i).kind at hk
  change z.mem (7*i+l.records+1) = (row i).first at hx
  change z.mem (7*i+l.records+2) = (row i).second at hy
  change z.mem (7*i+l.records+3) = (row i).width at hw
  have hmul : i*7 = 7*i := Nat.mul_comm _ _
  have hr2 : 7*i+l.records+1+1 = 7*i+l.records+2 := by omega
  have hr3 : 7*i+l.records+2+1 = 7*i+l.records+3 := by omega
  obtain ⟨hkind,hfirst,hsecond⟩ := fit.labels i hi
  have headroom := al.address (l.contains_record (q := 3) hi (by decide))
  have ordinalroom := al.address (l.contains_offset (a := .ordinals) hi)
  change l.ordinals+i < 2^w at ordinalroom
  have incroom : i+1 < 2^w := Nat.lt_of_le_of_lt hi al.countFits
  have pairroom := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hfirst hsecond))
  let key := l.pairKey (row i).first (row i).second
  have widthroom (hn : (row i).first ≠ (row i).second) : z.mem (l.widths+key)+(row i).width < 2^w := by
    rw [show z.mem (l.widths+key) = _ from image.widths key (l.pairKey_lt hfirst hsecond)]
    exact width_increment_fits fit hi hn
  have calcIndex : (min (row i).first (row i).second)*l.teams+max (row i).first (row i).second+l.widths =
      l.widths+key := Nat.add_comm _ _
  have safe : tabulateInterval.fixedSafe w (readings pub) z := by
    by_cases eq : (row i).first = (row i).second
    · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedSafe,
        Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
        h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,eq]
      omega
    · have hwfit := widthroom eq
      by_cases ord : (row i).first < (row i).second
      · have hidx := calcIndex
        simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
      · have hidx := calcIndex
        simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
  apply (tabulateInterval.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨TableLayout.ready_fixed hreg (c := tabulateInterval) (by decide) _, ?_⟩
  change (tabulateInterval.fixedEval (readings pub) z).reg 13 = i+1 ∧
    (tabulateInterval.fixedEval (readings pub) z).mem = l.storeRecord (row i) i z.mem
  by_cases eq : (row i).first = (row i).second
  · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedEval,
      Code.evalNat, addressOp, h0,h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,
      eq, TableLayout.storeRecord]
  · by_cases ord : (row i).first < (row i).second
    · have hidx := calcIndex
      simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]
    · have hidx := calcIndex
      simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]

end RoutingISA

end BorderVNP
end Computability
end OAI
end
