-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0222
import OAI.Fused.B0221
import OAI.Fused.B0223
import OAI.Fused.B0208
import OAI.Fused.B0076x4
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import OAI.Fused.B0032

-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingScan
section
/-! # Native zero checks on the unused suffix of a physical block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Inspect one physical word, reject a nonzero value, and advance the position. -/
def zeroScanBody : Code := .block [
  .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
  .binary .add 10 10 1]

/-- Inspect the interval from register 10 up to the bound in register 7. -/
def zeroScan : Code := .whileLt 10 7 zeroScanBody

/-- Literal memory address of one physical position of the specified partner. -/
def zeroScanAddr (pub : Arg → ℕ) (mem : ℕ → ℕ) (partner pos : ℕ) : ℕ :=
  physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
    (frameField pub mem 3) (frameField pub mem 4) partner pos

/-- Bounds needed for unsigned address computation throughout the scanned interval. -/
structure ZeroScanRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (partner start limit : ℕ) : Prop where
  /-- Address of the last frame word used by physical addressing. -/
  frame : pub 0 + 4 < 2 ^ w
  /-- Positive number of teams. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive width of the exterior field. -/
  linkPos : 0 < frameField pub mem 4
  /-- The scanned partner is distinct from the scanning team. -/
  distinct : partner ≠ frameField pub mem 0
  /-- The complete processor input stride fits. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2 ^ w
  /-- Each addressed input word lies within the word address space. -/
  address (j : ℕ) : start ≤ j → j < limit → zeroScanAddr pub mem partner j < 2 ^ w

private def protectedRegs {w : ℕ} (s t : Bank w) : Prop :=
  ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

/-- The scan returns at the limit and preserves every low register except the
cursor and the register receiving the loaded bit. -/
def ZeroScanResult {w : ℕ} (s t : Bank w) : Prop :=
  (t 10).val = (s 7).val ∧ ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterFirst {a b : Code} {s m fs t mt} (first : Runs pub macros a s m fs t mt)
    (hd : a.deterministic = true) {es u mu} (all : Runs pub macros (.seq a b) s m es u mu) :
    ∃ gs, Runs pub macros b t mt gs u mu := by
  cases all with
  | atom h _ _ => cases h
  | seq left right =>
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic hd left
    exact ⟨_,right⟩

private theorem requireEq_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  cases r with
  | atom h _ _ => cases h
  | ifEq h =>
    by_contra hn
    simp only [hn, ite_false] at h
    cases h with | atom h _ _ => cases h

private theorem zeroStep (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (start limit : ℕ) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (lo : start ≤ (s 10).val) (hi : (s 10).val < limit) (fit : limit < 2 ^ w)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val start limit) :
    let addr := zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val
    ∃ t, (t 10).val = (s 10).val + 1 ∧ protectedRegs s t ∧
      ((m addr).val = 0 → ∃ es, Runs pub macros zeroScanBody s m es t m ∧
        traceCost es ≤ zeroScanBody.slots) ∧
      ∀ es u mu, Runs pub macros zeroScanBody s m es u mu →
        u = t ∧ mu = m ∧ (m addr).val = 0 := by
  dsimp only
  let a := Function.update s (30 : Reg) (s 11)
  let b := Function.update a (31 : Reg) (a 10)
  have ca : Runs pub macros (.copy 30 11) s m [tick w] a m := .localStep m rfl rfl
  have cb : Runs pub macros (.copy 31 10) a m [tick w] b m := .localStep m rfl rfl
  have left : (b 30).val = (s 11).val := by simp (config := { decide := true }) [a,b]
  have right : (b 31).val = (s 10).val := by simp (config := { decide := true }) [a,b]
  have safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    refine physicalAddress_safe _ _ _ room.frame room.teamsPos room.linkPos ?_ room.stride ?_
    · simpa only [readings, left] using room.distinct
    · simpa only [readings, left, right, zeroScanAddr] using room.address _ lo hi
  obtain ⟨es,u,ru,cu,au,pu,_⟩ := physicalAddress_run pub macros m b safe
  rw [left,right] at au
  change (u 48).val = zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val at au
  have low (i : Reg) (h : i.val < 30) : u i = s i := by
    rw [pu _ h]
    have h₃₀ : i ≠ 30 := by rintro rfl; exact (by decide : ¬ (30 : Reg).val < 30) h
    have h₃₁ : i ≠ 31 := by rintro rfl; exact (by decide : ¬ (31 : Reg).val < 30) h
    simp [b,a,h₃₀,h₃₁]
  let l := Function.update u (12 : Reg) (m (u 48).val)
  have rl := Runs.load pub macros 12 48 u m
  have lowL (i : Reg) (h : i.val < 30) (h' : i ≠ 12) : l i = s i := by
    simpa only [l, Function.update_of_ne h'] using low i h
  have l₀ := lowL 0 (by decide) (by decide)
  have l₁ := lowL 1 (by decide) (by decide)
  have l₁₀ := lowL 10 (by decide) (by decide)
  let inc : Code := .binary .add 10 10 1
  have safeInc : inc.safeReadOnly w (readings pub) (readings m) (readings l) := by
    change (l 10).val + (l 1).val < 2 ^ w
    rw [l₁₀,l₁,h₁]
    omega
  obtain ⟨ts,t,rt,ct,ht⟩ := inc.runReadOnly pub macros m l safeInc
  have check : l 12 = l 0 ↔ (m (zeroScanAddr (readings pub) (readings m)
      (s 11).val (s 10).val)).val = 0 := by
    rw [l₀, ← Fin.val_inj, h₀, show l 12 = m (u 48).val by simp [l], au]
  have toc : (t 10).val = (s 10).val + 1 := by
    simpa [inc, Code.evalNat, readings, addressOp, l₁₀, l₁, h₁] using congrFun ht 10
  have kept : protectedRegs s t := by
    intro i hi h₁₀ h₁₂
    apply Fin.ext
    simpa only [inc, Code.evalNat, Function.update_of_ne h₁₀, readings, lowL i hi h₁₂]
      using congrFun ht i
  have execute (zero : (m (zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val)).val = 0) :
      ∃ gs, Runs pub macros zeroScanBody s m gs t m ∧ traceCost gs ≤ zeroScanBody.slots := by
    have nop : Runs pub macros .nop l m [tick w] l m := .localStep m rfl rfl
    have cmp : Runs pub macros (requireEq 12 0) l m [tick w,tick w] l m :=
      .ifEq (by simpa only [check.mpr zero, ite_true] using nop)
    refine ⟨_, ca.seq (cb.seq (ru.seq (rl.seq (cmp.seq rt)))), ?_⟩
    simp only [zeroScanBody, Code.block, Code.slots, requireEq] at *
    simp only [traceCost, VPVNP.RAMBuckets.cost_append, VPVNP.RAMBuckets.cost, tick,
      TeamTranscript.Action.extra] at *
    change traceCost es ≤ physicalAddress.slots at cu
    change traceCost ts ≤ 1 at ct
    change 1 + (1 + (traceCost es + (1 + (2 + traceCost ts)))) ≤ 1 + (1 + (physicalAddress.slots + (1 + ((1+1+1)+1))))
    omega
  refine ⟨t,toc,kept,execute,?_⟩
  intro fs z mz r
  obtain ⟨_,r₁⟩ := afterFirst ca rfl r
  obtain ⟨_,r₂⟩ := afterFirst cb rfl r₁
  obtain ⟨_,r₃⟩ := afterFirst ru (by decide) r₂
  obtain ⟨_,r₄⟩ := afterFirst rl rfl r₃
  have he : l 12 = l 0 := by
    cases r₄ with
    | atom ha _ _ => cases ha
    | seq first _ => exact requireEq_return first
  obtain ⟨gs,rg,_⟩ := execute (check.mp he)
  exact ⟨(r.unique_of_deterministic (by decide) rg).2.1,
    (r.unique_of_deterministic (by decide) rg).2.2, check.mp he⟩

private def zeroRange {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) : Prop :=
  ∀ j, (s 10).val ≤ j → j < (s 7).val →
    (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0

private theorem scanPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val) :
    (zeroRange pub m s → ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t) ∧
    ∀ es t mt, Runs pub macros zeroScan s m es t mt →
      mt = m ∧ ZeroScanResult s t ∧ zeroRange pub m s := by
  by_cases guard : (s 10).val < (s 7).val
  · obtain ⟨u,cursor,keep,forward,backward⟩ :=
      zeroStep pub macros m s (s 10).val (s 7).val h₀ h₁ le_rfl guard (s 7).isLt room
    have boundReg := keep 7 (by decide) (by decide) (by decide)
    have partner := keep 11 (by decide) (by decide) (by decide)
    have nextBound : (u 10).val ≤ (u 7).val := by rw [cursor,boundReg]; exact guard
    have nextRoom : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [partner,boundReg]
      exact {room with address := fun j hj hk => room.address j (by omega) hk}
    have z := congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))
    have o := congrArg Fin.val (keep 1 (by decide) (by decide) (by decide))
    obtain ⟨nextYes,nextSound⟩ := scanPaths pub macros m u (z.trans h₀) (o.trans h₁) nextBound nextRoom
    have post (t : Bank w) (res : ZeroScanResult u t) : ZeroScanResult s t :=
      ⟨res.1.trans (congrArg Fin.val boundReg),
        fun i hi h₁₀ h₁₂ => (res.2 i hi h₁₀ h₁₂).trans (keep i hi h₁₀ h₁₂)⟩
    constructor
    · intro allZero
      obtain ⟨es,re,ce⟩ := forward (allZero _ le_rfl guard)
      have tailZero : zeroRange pub m u := by
        intro j hj hk
        rw [partner]
        rw [boundReg] at hk
        exact allZero j (by omega) hk
      obtain ⟨fs,t,rf,cf,ht⟩ := nextYes tailZero
      refine ⟨_,t,Runs.whileStep guard re rf,?_,post t ht⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      rw [boundReg,cursor] at cf
      have len : (s 7).val - (s 10).val = ((s 7).val - ((s 10).val + 1)) + 1 := by omega
      rw [len, Nat.add_mul, one_mul]
      omega
    · intro es t mt r
      cases r with
      | atom h _ _ => cases h
      | whileDone hg => exact (hg guard).elim
      | whileStep _ first tail =>
        obtain ⟨rfl,rfl,zero⟩ := backward _ _ _ first
        obtain ⟨mem,res,rem⟩ := nextSound _ _ _ tail
        refine ⟨mem,post _ res,?_⟩
        intro j hj hk
        rcases eq_or_lt_of_le hj with h | h
        · simpa only [← h] using zero
        · have hz := rem j (by omega) (boundReg.symm ▸ hk)
          simpa only [partner] using hz
  · have same : (s 10).val = (s 7).val := by omega
    have ret : Runs pub macros zeroScan s m [tick w] s m := Runs.whileDone guard
    have cost : traceCost [tick w] ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 := by
      rw [same,Nat.sub_self,zero_mul,zero_add]
      exact le_rfl
    have result : ZeroScanResult s s := ⟨same,fun _ _ _ _ => rfl⟩
    constructor
    · exact fun _ => ⟨_,s,ret,cost,result⟩
    · intro es t mt r
      obtain ⟨_,rfl,rfl⟩ := ret.unique_of_deterministic (by decide) r
      exact ⟨rfl,result,fun j hj hk => by omega⟩
termination_by (s 7).val - (s 10).val
decreasing_by rw [boundReg,cursor]; omega

/-- If every position in the unused interval is zero, the scan returns after
one guard tick and at most one body plus a guard tick per physical position. -/
theorem zeroScan_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    (zero : ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0) :
    ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t :=
  (scanPaths pub macros m s h₀ h₁ bounds room).1 zero

/-- Every normal return of the actual signed assembly certifies zero at all
positions in the scanned interval and returns with the original memory. -/
theorem zeroScan_sound (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    {es t mt} (run : Runs pub macros zeroScan s m es t mt) :
    mt = m ∧ ZeroScanResult s t ∧ ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0 :=
  (scanPaths pub macros m s h₀ h₁ bounds room).2 es t mt run

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingCommon
section
/-! # Memory conditions for incident padding and unit-branch scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Registers held across the scan of incident partner blocks. -/
def partnerInv {w : ℕ} (f : BroadcastFrame) (base : ℕ) (s : Bank w) : Prop :=
  f.Stable (readings s) ∧ (s 19).val = base

/-- First padding position, computed from both oriented loads at the actual table base. -/
def BroadcastFrame.paddingFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (base i : ℕ) : ℕ :=
  f.header + mem (pairIndex base f.teams f.team i) + mem (pairIndex base f.teams i f.team)

/-- All physical words in the suffix of the designated partner block are zero. -/
def BroadcastFrame.ZeroFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (start i : ℕ) : Prop :=
  ∀ j, start ≤ j → j < f.capacity → mem (f.addr i j) = 0

/-- Preserving the header and table-base registers preserves the invariant. -/
theorem partnerInv_of_preserves {w : ℕ} {f : BroadcastFrame} {base : ℕ} {s t : Bank w}
    (h : partnerInv f base s) (pres : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 ∨ i = 19 →
      (t i).val = (s i).val) : partnerInv f base t := by
  rcases h with ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩,h19⟩
  exact ⟨⟨(pres 0 (by decide)).trans h0, (pres 1 (by decide)).trans h1,
    (pres 2 (by decide)).trans h2,(pres 3 (by decide)).trans h3,
    (pres 4 (by decide)).trans h4,(pres 5 (by decide)).trans h5,
    (pres 6 (by decide)).trans h6,(pres 7 (by decide)).trans h7,
    (pres 8 (by decide)).trans h8,(pres 9 (by decide)).trans h9,
    (pres 14 (by decide)).trans h14⟩,(pres 19 (by decide)).trans h19⟩

/-- Changing the partner register preserves the loaded header and table data. -/
theorem partnerRegs {w : ℕ} (f : BroadcastFrame) (base : ℕ) :
    PartnerRegs f.teams f.team (partnerInv (w := w) f base) where
  values s h := ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩
  counter s h v := partnerInv_of_preserves h fun i hi => by
    have hn : i ≠ 11 := by rintro rfl; rcases hi with hi | hi | hi <;> norm_num at hi
    rw [Function.update_of_ne hn]

/-- A scan uses the same input addresses as the initialized broadcast frame. -/
theorem scanAddr_eq {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (i j : ℕ) : zeroScanAddr pub mem i j = f.addr i j := by
  rcases image with ⟨h0,h1,_,h3,h4,_,_⟩
  simp only [zeroScanAddr,BroadcastFrame.addr,h0,h1,h3,h4]

/-- The fitted allocation bounds all scratch operands and physical input addresses
throughout one suffix scan, for every incident partner. -/
theorem scanRoom {w : ℕ} {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (fit : f.Fits w (pub 0)) {i : ℕ}
    (hi : i < f.teams) (hne : i ≠ f.team) (start : ℕ) :
    ZeroScanRoom w pub mem i start f.capacity := by
  have img := image
  rcases img with ⟨h0,h1,_,h3,h4,_,_⟩
  have hpow : pub 0+4 < 2^w := by have := fit.frame; have := fit.out; omega
  have hstride : f.stride ≤ f.processors*f.stride := Nat.le_mul_of_pos_left _ fit.procs
  constructor
  · exact hpow
  · rw [h1]; have := fit.three; omega
  · rw [h4]; exact fit.width
  · rw [h0]; exact hne
  · rw [h3,h1,h4]
    change f.stride < _
    have := fit.input
    omega
  · intro j _ hj
    rw [scanAddr_eq image]
    exact (f.addr_lt_input fit hi hne hj).trans_le (fit.input.trans (by omega))

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingPartner
section
/-! # Checking the padding on one physical incident block

The non-self branch uses the two leg-total addresses in the initialized frame.
After both reads it scans the remaining interval through the native memory-load opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The literal non-self branch of the partner loop in `checkPadding`. -/
def paddingPartner : Code := .block (paddingStartSteps ++ [zeroScan])

private theorem paddingPartner_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} : Runs pub macros paddingPartner s m es t mt ↔
      Runs pub macros (.seq paddingStartBlock zeroScan) s m es t mt :=
  Runs.block_append_iff (a := paddingStartSteps) (b := [zeroScan])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private theorem scan_keeps {w : ℕ} {s t : Bank w} {f : BroadcastFrame} {base : ℕ}
    (inv : partnerInv f base s) (result : ZeroScanResult s t) :
    partnerInv f base t ∧ t 11 = s 11 := by
  refine ⟨partnerInv_of_preserves inv fun j hj => congrArg Fin.val (result.2 j ?_ ?_ ?_),
    result.2 11 (by decide) (by decide) (by decide)⟩
  · rcases hj with low | rfl | rfl
    · omega
    · decide
    · decide
  all_goals rintro rfl; revert hj; decide

/-- A normal native return of the padding branch is equivalent to all words in
the unoccupied suffix being zero. The time bound charges every probe and loop test. -/
theorem paddingPartner_check {w : ℕ} (f : BroadcastFrame) (base : ℕ)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (pairs : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (space : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    PartnerCheck pub macros m f.teams f.team
      (paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1) paddingPartner
      (partnerInv f base) (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  let ok := fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i
  let cost := paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
  have both (i : ℕ) (hi : i < f.teams) (hn : i ≠ f.team) (s : Bank w)
      (inv : partnerInv f base s) (partner : (s 11).val = i) :
      (ok i → ∃ es t, Runs pub macros paddingPartner s m es t m ∧ traceCost es ≤ cost ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros paddingPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ ok i) := by
    have fields := inv
    obtain ⟨⟨_,_,team,teams,_,_,head,cap,_,_,_⟩,baseReg⟩ := fields
    have tableBase : readings s 19 = base := baseReg
    have partner' : readings s 11 = i := partner
    have offset : paddingOffset (readings m) (readings s) = f.paddingFrom (readings m) base i := by
      simp only [paddingOffset, BroadcastFrame.paddingFrom, head, tableBase, teams, team, partner']
    obtain ⟨forward,reverse⟩ := pairs i hi hn
    have safe := paddingStart_safe (readings pub) (readings m) (readings s)
      (by simpa only [tableBase,teams,team,partner'] using forward)
      (by simpa only [tableBase,teams,team,partner'] using reverse)
      (by simpa only [offset,cap] using space i hi hn) (s 7).isLt
    obtain ⟨fs,u,first,cost₁,value⟩ := paddingStartBlock.runReadOnly pub macros m s safe
    have preserve (j : Reg) (h₁ : j ≠ 10) (h₂ : j ≠ 13) (h₃ : j ≠ 16)
        (h₄ : j ≠ 17) (h₅ : j ≠ 18) : u j = s j :=
      Fin.ext ((congrFun value j).trans (paddingStart_preserves _ _ _ j h₁ h₂ h₃ h₄ h₅))
    have mid : partnerInv f base u := by
      apply partnerInv_of_preserves inv
      intro j hj
      apply congrArg Fin.val (preserve j ?_ ?_ ?_ ?_ ?_)
      all_goals rintro rfl; revert hj; decide
    have p₁₁ := preserve 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    have u₁₁ : (u 11).val = i := p₁₁ ▸ partner
    have u₇ : (u 7).val = f.capacity :=
      (congrArg Fin.val (preserve 7 (by decide) (by decide) (by decide) (by decide) (by decide))).trans cap
    have u₁₀ : (u 10).val = f.paddingFrom (readings m) base i :=
      (congrFun value 10).trans ((paddingStart_cursor _ _ _).trans offset)
    have bounds : (u 10).val ≤ (u 7).val := by simpa only [u₁₀,u₇] using space i hi hn
    have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [u₁₁,u₇]
      exact scanRoom image fit hi hn _
    have zeros : ok i ↔ ∀ j, (u 10).val ≤ j → j < (u 7).val →
        (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0 := by
      simp only [ok, BroadcastFrame.ZeroFrom, readings, u₁₁, u₁₀, u₇, scanAddr_eq image]
    constructor
    · intro good
      obtain ⟨gs,t,second,cost₂,result⟩ := zeroScan_run pub macros m u mid.1.1 mid.1.2.1
        bounds room (zeros.mp good)
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      refine ⟨_,t,paddingPartner_iff.mpr (first.seq second),?_,post,p₁₁'.trans p₁₁⟩
      rw [u₇] at cost₂
      have bound := Nat.mul_le_mul_right (zeroScanBody.slots + 1) (Nat.sub_le f.capacity (u 10).val)
      change traceCost (fs ++ gs) ≤ paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
      rw [traceCost, VPVNP.RAMBuckets.cost_append]
      change traceCost fs + traceCost gs ≤ _
      omega
    · intro es t mt run
      obtain ⟨v,mv,_,_,_,init,tail⟩ := Runs.seq_iff.mp (paddingPartner_iff.mp run)
      obtain ⟨_,hu,hm⟩ := first.unique_of_deterministic (by decide) init
      rw [← hu, ← hm] at tail
      obtain ⟨memory,result,good⟩ := zeroScan_sound pub macros m u mid.1.1 mid.1.2.1 bounds room tail
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      exact ⟨memory,post,p₁₁'.trans p₁₁,zeros.mpr good⟩
  exact ⟨fun i hi hn s inv h => (both i hi hn s inv h).1,
    fun i hi hn s inv h => (both i hi hn s inv h).2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingTicks
section
/-! # Linear time for all incident zero scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Guard and setup ticks for the outer loop and one complete physical scan per partner. -/
def BroadcastFrame.linkCheckTicks (f : BroadcastFrame) (setup extra : ℕ) : ℕ :=
  setup + f.teams * (extra + f.capacity * (zeroScanBody.slots + 1) + 5) + 1

/-- All partner scans together take time linear in the local physical input
length and the number of teams. The estimate charges even the skipped self block. -/
theorem BroadcastFrame.linkCheckTicks_le (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (setup extra : ℕ) :
    f.linkCheckTicks setup extra ≤ (setup + extra + 2 * (zeroScanBody.slots + 1) + 6) *
      (f.processors * f.stride + f.teams + 1) := by
  let input := f.processors * f.stride
  let length := input + f.teams + 1
  let tickCost := zeroScanBody.slots + 1
  have partners : f.teams ≤ 2 * (f.teams - 1) := by have := fit.three; omega
  have exterior : (f.teams - 1) * f.link ≤ f.stride := Nat.le_add_left ..
  have capacity : f.teams * f.capacity ≤ 2 * input := by
    calc
      _ ≤ (2 * (f.teams - 1)) * f.capacity := Nat.mul_le_mul_right _ partners
      _ = 2 * (f.processors * ((f.teams - 1) * f.link)) := by unfold capacity; ring
      _ ≤ 2 * input := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ exterior)
  have one : setup + 1 ≤ (setup + 1) * length :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have perTeam : (extra + 5) * f.teams ≤ (extra + 5) * length :=
    Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  have scan : (f.teams * f.capacity) * tickCost ≤ (2 * tickCost) * length := by
    calc
      _ ≤ (2 * input) * tickCost := Nat.mul_le_mul_right _ capacity
      _ = (2 * tickCost) * input := by ring
      _ ≤ (2 * tickCost) * length := Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  calc
    f.linkCheckTicks setup extra =
        (setup + 1) + (extra + 5) * f.teams + (f.teams * f.capacity) * tickCost := by
      unfold linkCheckTicks
      dsimp only [tickCost]
      ring
    _ ≤ (setup + 1) * length + (extra + 5) * length + (2 * tickCost) * length :=
      Nat.add_le_add (Nat.add_le_add one perTeam) scan
    _ = _ := by change _ = (setup + extra + 2 * tickCost + 6) * length; ring

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAUnitPartner
section
/-! # Checking a complete zero block on the unit branch

The cursor is copied from the persistent zero register, so the scan includes
the first physical position as well as the entire remaining block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Initialize the position to zero and scan every physical word of this partner. -/
def unitPartner : Code := .seq (.copy 10 0) zeroScan

/-- The unit-branch check returns precisely on all-zero incident blocks, preserves
the setup registers and costs at most one cursor copy and one complete scan. -/
theorem unitPartner_check {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (base : ℕ)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (1 + f.capacity * (zeroScanBody.slots + 1) + 1)
      unitPartner (partnerInv f base) (f.ZeroFrom (readings m) 0) := by
  suffices paths : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w,
      partnerInv f base s → (s 11).val = i →
      (f.ZeroFrom (readings m) 0 i → ∃ es t, Runs pub macros unitPartner s m es t m ∧
        traceCost es ≤ 1 + f.capacity * (zeroScanBody.slots + 1) + 1 ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros unitPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ f.ZeroFrom (readings m) 0 i) from
    ⟨fun i hi hd s hs h11 => (paths i hi hd s hs h11).1,
     fun i hi hd s hs h11 => (paths i hi hd s hs h11).2⟩
  intro i hi hd s hs h11
  let u := Function.update s (10 : Reg) (s 0)
  have copy : Runs pub macros (.copy 10 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have inv : partnerInv f base u := partnerInv_of_preserves hs fun k hk => by
    have hne : k ≠ 10 := by
      rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    simp only [u, Function.update_of_ne hne]
  have start : (u 10).val = 0 := by simpa only [u, Function.update_self, readings] using hs.1.1
  have limit : (u 7).val = f.capacity := inv.1.2.2.2.2.2.2.2.1
  have partner : u 11 = s 11 := Function.update_of_ne (by decide) ..
  have index : (u 11).val = i := (congrArg Fin.val partner).trans h11
  have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
    rw [index, start, limit]
    exact scanRoom image fit hi hd 0
  have bounds : (u 10).val ≤ (u 7).val := start ▸ Nat.zero_le _
  have good : (∀ j, (u 10).val ≤ j → j < (u 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0) ↔
      f.ZeroFrom (readings m) 0 i := by
    simp only [start, limit, index, scanAddr_eq image, BroadcastFrame.ZeroFrom, readings]
  have post {t : Bank w} (hr : ZeroScanResult u t) : partnerInv f base t ∧ t 11 = s 11 := by
    refine ⟨partnerInv_of_preserves inv fun k hk => congrArg Fin.val (hr.2 k ?_ ?_ ?_),
      (hr.2 11 (by decide) (by decide) (by decide)).trans partner⟩
    · rcases hk with hk | rfl | rfl
      · omega
      · decide
      · decide
    · rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    · rintro rfl
      exact (by decide : ¬ ((12 : Reg).val ≤ 9 ∨ (12 : Reg) = 14 ∨ (12 : Reg) = 19)) hk
  constructor
  · intro hz
    obtain ⟨es, t, run, cost, res⟩ :=
      zeroScan_run pub macros m u inv.1.1 inv.1.2.1 bounds room (good.mpr hz)
    refine ⟨_, t, copy.seq run, ?_, post res⟩
    change 1 + traceCost es ≤ _
    rw [start, limit, Nat.sub_zero] at cost
    omega
  · intro es t mt run
    obtain ⟨v, mv, _, _, _, init, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, hv, hm⟩ := init.unique_of_deterministic rfl copy
    subst v
    subst mv
    obtain ⟨mem, res, hz⟩ := zeroScan_sound pub macros m u inv.1.1 inv.1.2.1 bounds room tail
    exact ⟨mem, (post res).1, (post res).2, good.mp hz⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingProof
section
/-! # Execution of the physical unit-link and padding checks

The complete physical input of each incident block is checked on the unit branch. On the
evaluation branch the loop starts after the prefix and both oriented scheduled leg loads.
Every returning execution reads zero at each required address, leaves memory unchanged, and
fits the native tick allowance. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Native completeness and soundness of a read-only physical link check. -/
structure NativeLinkCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (budget : ℕ) (condition : Prop) : Prop where
  /-- A valid physical image returns with unchanged memory within the tick bound. -/
  complete : condition → ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ budget
  /-- Every returning trace validates the image and preserves memory. -/
  sound : ∀ {es t mt}, Runs pub macros c s m es t mt → mt = m ∧ condition

/-- At the assembled program's actual accepting continuation, a physical check
accepts precisely the images satisfying the declared condition. -/
theorem NativeLinkCheck.execute_iff {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (fallThrough : c.withoutAccept = true) :
    (∃ bits es, TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) ↔ condition := by
  constructor
  · rintro ⟨bits,es,he⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs fallThrough).mp he
    exact (h.sound hr).2
  · intro hc
    obtain ⟨es,t,r,_⟩ := h.complete hc
    exact ⟨_,es,r.execute⟩

/-- All returning traces of the deterministic physical check obey the computed time bound. -/
theorem NativeLinkCheck.cost {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (det : c.deterministic = true) {es t mt} (run : Runs pub macros c s m es t mt) :
    traceCost es ≤ budget := by
  obtain ⟨fs,u,r,hr⟩ := h.complete (h.sound run).2
  rw [(run.unique_of_deterministic det r).1]
  exact hr

private theorem checkAll {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
    (f : BroadcastFrame) (start : List Code) (hne : start ≠ []) (s : Bank w) (base extra : ℕ)
    (c : Code) (ok : ℕ → Prop) (det : (Code.block start).deterministic = true)
    (setup : ∃ es t, Runs pub macros (.block start) s m es t m ∧
      traceCost es ≤ (Code.block start).slots ∧ partnerInv f base t ∧ (t 11).val = 0)
    (check : PartnerCheck pub macros m f.teams f.team (extra+f.capacity*(zeroScanBody.slots+1)+1)
      c (partnerInv f base) ok) :
    NativeLinkCheck pub macros (.block (start ++ [partnerLoop c])) s m
      (f.linkCheckTicks (Code.block start).slots extra) (∀ i < f.teams, i ≠ f.team → ok i) := by
  obtain ⟨hs,t,init,hc,hinv,hzero⟩ := setup
  have split {es z mz} :
      Runs pub macros (.block (start ++ [partnerLoop c])) s m es z mz ↔
      Runs pub macros (.seq (.block start) (partnerLoop c)) s m es z mz :=
    Runs.block_append_iff hne (by simp)
  constructor
  · intro good
    obtain ⟨fs,z,rl,hl,_,_⟩ := partnerLoop_complete (partnerRegs f base) check good t hinv
      (by rw [hzero]; exact Nat.zero_le _)
    rw [hzero, Nat.sub_zero] at hl
    refine ⟨_,z,split.mpr (init.seq rl),?_⟩
    rw [show traceCost (hs ++ fs) = traceCost hs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    unfold BroadcastFrame.linkCheckTicks
    change traceCost fs ≤ f.teams * (extra + f.capacity * (zeroScanBody.slots+1) + 5) + 1 at hl
    omega
  · intro es z mz r
    obtain ⟨v,mv,gs,fs,_,head,tail⟩ := Runs.seq_iff.mp (split.mp r)
    obtain ⟨_,ht,hm⟩ := head.unique_of_deterministic det init
    subst v
    subst mv
    obtain ⟨hm,_,_,ha⟩ := partnerLoop_sound (partnerRegs f base) check hinv hzero tail
    exact ⟨hm,ha⟩

private theorem initCounter {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (m : Memory w) (base : ℕ) (s : Bank w) (h : partnerInv f base s) :
    ∃ t, Runs pub macros (.copy 11 0) s m [tick w] t m ∧ partnerInv f base t ∧ (t 11).val = 0 := by
  refine ⟨_,Runs.localStep m rfl rfl,(partnerRegs f base).counter s h (s 0),?_⟩
  simp only [Function.update_self]
  exact h.1.1

/-- On the unit branch, the exact instruction fragment checks every word in every incident
block, with a common time bound linear in the physical exterior and number of partners. -/
theorem unitLinks_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) :
    NativeLinkCheck pub macros unitLinks s m (f.linkCheckTicks (headerSetup.slots+1) 1)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  let base := (t 19).val
  obtain ⟨z,rc,hv,h0⟩ := initCounter (pub := pub) (macros := macros) f m base t ⟨st,rfl⟩
  apply checkAll f [headerSetup,.copy 11 0] (by decide) s base 1 unitPartner
    (f.ZeroFrom (readings m) 0) (by decide) _ (unitPartner_check f pub macros m base image fit)
  refine ⟨_,z,init.seq rc,?_,hv,h0⟩
  rw [show traceCost (es ++ [tick w]) = traceCost es + 1 from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add_right hi 1

/-- At the evaluation branch's padding pass, register 19 contains the base of the two-way
load table, as read from field 18. All low header registers survive that read. -/
private theorem loadPaddingBase (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hs : f.Stable (readings s)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros (readFrame 19 62 63 18) s m es t m ∧
      traceCost es ≤ (readFrame 19 62 63 18).slots ∧
      partnerInv f (frameField (readings pub) (readings m) 18) t := by
  have haddr : readings pub 0+18 < 2^w := by
    change (pub 0).val+18 < _
    have := fit.frame
    have := fit.out
    omega
  have safe : (readFrame 19 62 63 18).safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
    omega
  obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
  rw [readFrameFixed] at he
  refine ⟨es,t,r,hc,?_,?_⟩
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩
    simp (config := {decide := true}) [BroadcastFrame.Stable,he,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14]
  · change readings t 19 = _
    simp [he]

/-- The physical padding checker accepts exactly the zero suffixes after the common
header and the two actual table loads at every incident partner. -/
theorem checkPadding_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (base : ℕ) (field : frameField (readings pub) (readings m) 18 = base)
    (room : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (widths : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  obtain ⟨fs,v,read,hr,hv⟩ := loadPaddingBase f pub macros t m st fit
  rw [field] at hv
  obtain ⟨z,rc,hz,h0⟩ := initCounter (pub := pub) (macros := macros) f m base v hv
  have h := checkAll f [headerSetup, readFrame 19 62 63 18, .copy 11 0] (by decide) s base
    paddingStartBlock.slots paddingPartner
    (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) (by decide) ?_
    (paddingPartner_check f base pub macros m image fit room widths)
  · exact h
  · refine ⟨_,z,init.seq (read.seq rc),?_,hz,h0⟩
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ headerSetup.slots + ((readFrame 19 62 63 18).slots+1)
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
section
/-! # The zero suffix after both scheduled legs

The native suffix starts after the oriented leg loads of the round-robin allocation. Equation
(7.2) bounds the total length of all scans using just the exterior budget of the current team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Sum of the common header and the two round-robin leg lengths in this physical block. -/
def BroadcastFrame.usedPrefix (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (width : Fin f.teams → Fin f.teams → ℕ) (v : Fin f.teams) : ℕ :=
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  f.header + Routing.legLoad fit.three width u v + Routing.legLoad fit.three width v u

private theorem pairIndex_lt {u v R base w : ℕ} (hu : u < R) (hv : v < R)
    (fit : base+R^2 ≤ 2^w) : pairIndex base R u v < 2^w := by
  have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  unfold pairIndex
  rw [pow_two] at fit
  omega

/-- The table-driven padding start is the ordinary load formula when the prefix table
contains the round-robin schedule of the public transmission list. -/
theorem BroadcastFrame.paddingFrom_eq_usedPrefix {w b : ℕ} (f : BroadcastFrame) (fit : f.Fits w b)
    {width : Fin f.teams → Fin f.teams → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (tab : AddressTables fit.three width pub mem) (v : Fin f.teams) :
    f.paddingFrom mem (frameField pub mem 18) v = f.usedPrefix fit width v := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  exact congrArg₂ (· + ·) (congrArg (f.header + ·) (tab.total u v)) (tab.total v u)

/-- Correctness of the actual padding instructions on the mathematical routing table:
every position after the header and both oriented legs is zero. -/
theorem checkPadding_schedule {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (width : Fin f.teams → Fin f.teams → ℕ)
    (tables : AddressTables fit.three width (readings pub) (readings m))
    (pairRoom : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w)
    (allocated : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) := by
  let base := frameField (readings pub) (readings m) 18
  have spec (v : Fin f.teams) : f.paddingFrom (readings m) base v = f.usedPrefix fit width v :=
    f.paddingFrom_eq_usedPrefix fit tables v
  have h := checkPadding_check f pub macros s m image fit base rfl
    (fun _ hi _ => ⟨pairIndex_lt fit.own hi pairRoom,pairIndex_lt hi fit.own pairRoom⟩)
    (fun i hi hne => (spec ⟨i,hi⟩).le.trans (allocated ⟨i,hi⟩ hne))
  constructor
  · intro valid
    exact h.complete fun i hi hne => (spec ⟨i,hi⟩).symm ▸ valid ⟨i,hi⟩ hne
  · intro es t mt run
    obtain ⟨hm,ho⟩ := h.sound run
    exact ⟨hm,fun v hne => spec v ▸ ho v v.isLt hne⟩

/-- With the actual rounded per-partner field width, the number of scan ticks is linear in
the exterior budget of (7.2) and the team count, independently of literal or pin lengths. -/
theorem BroadcastFrame.linkCheckTicks_le_exterior (f : BroadcastFrame) (ξ : ℝ) (n setup extra : ℕ)
    (hlink : f.link = TeamScales.link ξ f.teams n) :
    f.linkCheckTicks setup extra ≤ (setup+extra+(zeroScanBody.slots+1)+6) *
      (TeamScales.exterior ξ f.processors n + f.teams+1) := by
  let X := TeamScales.exterior ξ f.processors n
  let nbits := TeamScales.width n (1-ξ)
  let total := X+f.teams+1
  let perBit := zeroScanBody.slots+1
  have hcap : f.teams*f.capacity ≤ X := by
    change f.teams*(f.link*f.processors) ≤ f.processors*nbits
    have h := Nat.div_mul_le_self nbits f.teams
    change f.link = nbits/f.teams at hlink
    rw [hlink]
    calc
      _ = f.processors * (nbits/f.teams*f.teams) := by ring
      _ ≤ f.processors * nbits := Nat.mul_le_mul_left _ h
  have hsetup := Nat.le_mul_of_pos_right (setup+1) (Nat.zero_lt_succ (X+f.teams))
  have hteam : (extra+5)*f.teams ≤ (extra+5)*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  have hbits : perBit*(f.teams*f.capacity) ≤ perBit*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  calc
    f.linkCheckTicks setup extra = (setup+1) + (extra+5)*f.teams + perBit*(f.teams*f.capacity) := by
      simp only [BroadcastFrame.linkCheckTicks,perBit]
      ring
    _ ≤ (setup+1)*total + (extra+5)*total + perBit*total :=
      Nat.add_le_add (Nat.add_le_add hsetup hteam) hbits
    _ = _ := by change _ = (setup+extra+perBit+6)*total; ring

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionLegRoom
section
/-! # Word-space bounds for the physical transmission legs

The offset and total tables give the exact rank in each oriented leg. Both
orientations, after the common header, fit in the physical link block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem rowMajor_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) :
    a*n+b < m*n := by
  calc
    a*n+b < (a+1)*n := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ ha

/-- A routed hop on an incident physical link fits the triple and pair tables,
the assigned two-direction block, and the initialized processor address space.
The caller can be either the endpoint or its relay. -/
theorem hopLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w) {u v : Fin f.teams}
    (caller : f.team = u.val ∨ f.team = v.val) (distinct : u ≠ v)
    (block : f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (bit : Routing.Hop fit.three width u v) :
    LegRoom w pub mem u v bit.1 (bit.2.val / (f.teams-2)) := by
  obtain ⟨h0, h1, _, h3, h4, h5, _⟩ := im
  have hbase : pub 0 + 18 < 2^w := by have := fit.frame; have := fit.out; omega
  have hinput := fit.input
  have hstride : f.stride < 2^w :=
    (Nat.le_mul_of_pos_left _ fit.procs).trans_lt (by omega : f.processors*f.stride < 2^w)
  have hlink : f.link ≤ f.stride :=
    (Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)).trans
      (Nat.le_add_left ..)
  have hcap : f.capacity < 2^w := by
    rw [BroadcastFrame.capacity, Nat.mul_comm]
    exact (Nat.mul_le_mul_left f.processors hlink).trans_lt (by omega)
  have hteam : u.val ≠ v.val := fun e => distinct (Fin.ext e)
  let partner := if f.team = u.val then v.val else u.val
  have hp : partner < f.teams := by unfold partner; split <;> exact Fin.isLt _
  have hd : partner ≠ f.team := by
    unfold partner
    rcases caller with h | h <;> simp [h, hteam, Ne.symm hteam]
  let pos := legPosition pub mem u v bit.1 (bit.2.val / (f.teams-2))
  have hpos : pos < f.capacity := by
    dsimp only [pos]
    rw [tab.legPosition_eq, h5]
    have hr := (Routing.legEquiv fit.three width u v bit).isLt
    split <;> omega
  have ht : (u.val*f.teams+v.val)*f.teams+bit.1.val < f.teams^3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      rowMajor_lt (rowMajor_lt u.isLt v.isLt) bit.1.isLt
  have hpidx : v.val*f.teams+u.val < f.teams^2 := by
    simpa only [pow_two] using rowMajor_lt v.isLt u.isLt
  refine ⟨hbase, by rw [h1]; have := fit.three; omega, h4 ▸ fit.width, ?_, ?_, ?_, ?_,
    hpos.trans hcap, ?_⟩
  · simpa only [h0] using hd
  · simpa only [h1, h3, h4, BroadcastFrame.stride] using hstride
  · simp only [tripleIndex, h1]
    omega
  · intro _
    simp only [pairIndex, h1]
    omega
  · have ha := f.addr_lt_input fit hp hd hpos
    simpa only [routedAddress, h0, h1, h3, h4, BroadcastFrame.addr, partner, pos] using
      ha.trans_le (hinput.trans (by omega : pub 0 ≤ 2^w))

/-- The endpoint's actual cyclic relay and floor quotient select an in-range
hop for every ordinal of its demand. -/
theorem endpointLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity)
    (peer : Fin f.teams) (hd : f.team ≠ peer.val) (j : ℕ)
    (hj : j < Routing.demand width ⟨f.team,fit.own⟩ peer) :
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  have ends : u ≠ peer := fun e => hd (congrArg Fin.val e)
  let v := Routing.relay fit.three ends j
  have relay_ne : v ≠ u := (Routing.relay_ne_endpoints fit.three ends j).1
  have bit : j ∈ Routing.pairBits fit.three u peer v (Routing.demand width u peer) := by
    simpa only [Routing.pairBits, dite_eq_left ends, Finset.mem_filter, Finset.mem_range, v, and_true] using hj
  let hop : Routing.Hop fit.three width u v := ⟨peer,⟨j,bit⟩⟩
  have room := hopLegRoom f im fit tab tripleFit pairFit (Or.inl rfl) relay_ne.symm
    (capacity v (fun e => relay_ne (Fin.ext e))) hop
  rw [im.1, im.2.1, endpointRelay_eq fit.three ends]
  exact room

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallWidth
section
/-! # Native binary widths for the cube declaration header

The width of a field with `n` choices is the number of bits in `n - 1`.
The loop counts successive unsigned divisions by two, including when the
original input occupies the entire word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderInstall

open VPVNP.BurstRAM

private def widthSetup : Code := .block [
  .constant 46 0, .constant 47 0, .constant 48 1, .constant 49 2,
  .ifLt 47 45 (.binary .sub 45 45 48) .nop]

private def widthStep : Code := .seq (.binary .div 45 45 49) (.binary .add 46 46 48)

/-- Read the field cardinality from register 45 and return its ceiling binary
logarithm in register 46. Registers 47 through 49 hold zero, one and two. -/
def width : Code := .seq widthSetup (.whileLt 47 45 widthStep)

/-- The width calculation executes only ordinary deterministic instructions. -/
theorem width_deterministic : width.deterministic = true := by decide

private theorem atom_length {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt) (atomic : c.isAtom = true) :
    es.length = 1 := by
  cases run <;> first | rfl | cases atomic

private theorem setup_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthSetup s m es t mt) : traceCost es = 6 := by
  rw [run.deterministic_cost (by decide)]
  simp only [widthSetup, Code.block, Runs.seq_iff] at run
  rcases run with ⟨_, _, _, _, rfl, r₁, _, _, _, _, rfl, r₂, _, _, _, _, rfl, r₃,
    _, _, _, fs, rfl, r₄, guard⟩
  have tail : fs.length = 2 := by
    cases guard with
    | atom h _ _ => cases h
    | ifLt branch =>
      split at branch <;> simp [atom_length branch rfl]
  simp [atom_length r₁ rfl, atom_length r₂ rfl, atom_length r₃ rfl, atom_length r₄ rfl, tail]

private theorem step_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthStep s m es t mt) : traceCost es = 2 := by
  rw [run.deterministic_cost (by decide)]
  obtain ⟨_, _, _, _, rfl, halve, inc⟩ := Runs.seq_iff.mp run
  simp [atom_length halve rfl, atom_length inc rfl]

private theorem half_clog {n : ℕ} (hn : 0 < n) :
    Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n + 1)]
  congr 2
  omega

private theorem width_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n k : ℕ) (s : Bank w) (m : Memory w)
    (hn : readings s 45 = n) (hk : readings s 46 = k)
    (hz : readings s 47 = 0) (ho : readings s 48 = 1) (ht : readings s 49 = 2)
    (fit : k + Nat.clog 2 (n + 1) < 2 ^ w) :
    ∃ es t, Runs pub macros (.whileLt 47 45 widthStep) s m es t m ∧
      traceCost es = 1 + 3 * Nat.clog 2 (n + 1) ∧
      readings t 46 = k + Nat.clog 2 (n + 1) := by
  by_cases pos : 0 < n
  · have halves := half_clog pos
    have inc : k + 1 < 2 ^ w := by omega
    have safe : widthStep.safeReadOnly w (readings pub) (readings m) (readings s) := by
      simp (config := {decide := true}) [widthStep, Code.safeReadOnly, Code.evalNat,
        addressOpFits, hk, ho, ht, inc]
    obtain ⟨es,t,r,_,eq⟩ := widthStep.runReadOnly pub macros m s safe
    have next (j : Reg) := congrFun eq j
    obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n / 2) (k + 1) t m
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hn, ht]
        using next 45)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hk, ho]
        using next 46)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, hz] using next 47)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ho] using next 48)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ht] using next 49)
      (by omega)
    have guard : s 47 < s 45 := show readings s 47 < readings s 45 by omega
    refine ⟨_,u,.whileStep guard r loop,?_,by omega⟩
    change 1 + traceCost (es ++ fs) = _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
      VPVNP.RAMBuckets.cost_append ..]
    rw [step_cost r, cl, halves]
    omega
  · have zero : n = 0 := by omega
    have guard : ¬ s 47 < s 45 := show ¬ readings s 47 < readings s 45 by omega
    exact ⟨_,s,.whileDone guard,by change 1 = _; simp [zero],by simp [zero,hk]⟩
termination_by n
decreasing_by omega

private theorem width_keeps (j : Reg) (hj : j.val < 45 ∨ 50 < j.val) : width.keeps j = true := by
  have ne (k : Reg) (h : 45 ≤ k.val ∧ k.val ≤ 50) : j ≠ k := by
    rintro rfl
    omega
  simp [width,widthSetup,widthStep,Code.block,Code.keeps,ne 45 (by decide),
    ne 46 (by decide),ne 47 (by decide),ne 48 (by decide),ne 49 (by decide)]

/-- The returned width and the exact trace cost of the deterministic calculation. -/
theorem width_exact {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    ∃ es t, Runs pub macros width s m es t m ∧
      traceCost es = 7 + 3 * Nat.clog 2 (readings s 45) ∧
      readings t 46 = Nat.clog 2 (readings s 45) := by
  let n := readings s 45
  have safe : widthSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [widthSetup, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits]
    exact ⟨fun h => by simp [h] at hw, hw, fun h => h⟩
  obtain ⟨es,t,first,_,eq⟩ := widthSetup.runReadOnly pub macros m s safe
  have setup : readings t 45 = n - 1 ∧ readings t 46 = 0 ∧ readings t 47 = 0 ∧
      readings t 48 = 1 ∧ readings t 49 = 2 := by
    rw [eq]
    by_cases hp : 0 < readings s 45
    · simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,addressOp,hp]
    · have z : readings s 45 = 0 := by omega
      simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,z]
  obtain ⟨pred,zero,h47,h48,h49⟩ := setup
  have log : Nat.clog 2 ((n - 1) + 1) = Nat.clog 2 n := by cases n <;> simp
  have bound : Nat.clog 2 n ≤ w := Nat.clog_le_of_le_pow (s 45).isLt.le
  obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n - 1) 0 t m pred zero h47 h48 h49
    (by rw [log, Nat.zero_add]; exact bound.trans_lt Nat.lt_two_pow_self)
  refine ⟨_, u, first.seq loop, ?_, by simpa [log,n] using ret⟩
  change traceCost (es ++ fs) = 7 + 3 * Nat.clog 2 n
  rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
    VPVNP.RAMBuckets.cost_append .., setup_cost first, cl, log]
  omega

/-- Four constants and a guarded decrement take six ticks, each halving takes
three ticks including the loop guard, and the final guard takes one tick. -/
theorem width_ticks {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (hw : 2 < 2 ^ w) (run : Runs pub macros width s m es t mt) :
    traceCost es = 7 + 3 * Nat.clog 2 (readings s 45) := by
  obtain ⟨_, _, witness, cost, _⟩ := width_exact pub macros s m hw
  rw [(run.unique_of_deterministic width_deterministic witness).1, cost]

/-- The fixed machine computes the ceiling binary logarithm within a linear
number of ticks in the resulting field width. Its memory and the caller's
registers outside the reserved scratch interval retain their exact readings. -/
theorem width_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    BoundedRun pub macros width s m (12 + 4 * Nat.clog 2 (readings s 45))
      (fun z => z.reg 46 = Nat.clog 2 (readings s 45) ∧ z.mem = readings m ∧
        ∀ j : Reg, (j.val < 45 ∨ 50 < j.val) → z.reg j = readings s j) := by
  obtain ⟨es,t,run,cost,ret⟩ := width_exact pub macros s m hw
  refine ⟨es, t, m, run, by omega, ret, rfl, ?_⟩
  intro j hj
  exact congrArg Fin.val (run.keepsReg (width_keeps j hj))

end RoutingISA.HeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryModel
section
/-! # Numeric fields of the ordered label-pair directory

The cube rank uses digits in radix `d²` and the orientation uses the first
coordinate. The remaining comparison bits form the vertex ordinal. All label
digits are read least significant first.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open Finset RoutingISA

/-- Symbol at coordinate `i` of the packed product label. -/
def digit (d x i : ℕ) := x / d^i % d

/-- Rank of the increasing pair of symbols at one coordinate. -/
def pairDigit (d u v i : ℕ) := min (digit d u i) (digit d v i)*d + max (digit d u i) (digit d v i)

/-- One bit recording whether the source symbol is the larger symbol. -/
def flip (d u v i : ℕ) := (decide (digit d v i < digit d u i)).toNat

/-- Rank of the prefix of the sorted symbol pairs. -/
def cubeRank (d u v k : ℕ) := ∑ i ∈ range k, pairDigit d u v i * (d*d)^i

/-- Binary ordinal of the vertex on coordinates beyond the first. -/
def vertexNo (d u v k : ℕ) := ∑ i ∈ range k, if i=0 then 0 else flip d u v i*2^(i-1)

/-- Orientation of the nonempty prefix. -/
def orientation (d u v k : ℕ) := if k=0 then 0 else flip d u v 0

/-- The prefix is a packet precisely if its two labels differ at every scanned symbol. -/
def kind (d u v : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if digit d u i = digit d v i then 0 else kind d u v i

/-- The numeric kind discriminates full pairs from retained singletons. -/
theorem kind_one_iff (d u v k : ℕ) : kind d u v k = 1 ↔ ∀ i < k, digit d u i ≠ digit d v i := by
  induction k with
  | zero => simp [kind]
  | succ k ih => rw [kind, Nat.forall_lt_succ_right, ← ih]; split <;> simp_all

/-- Bank ordinal of block zero of this oriented packet. -/
def firstPacketIndex (d u v k blocks : ℕ) := (cubeRank d u v k*2 + orientation d u v k)*blocks

/-- The pair rank is a genuine radix-`d²` digit. -/
theorem pairDigit_lt (d u v i : ℕ) (hd : 0 < d) : pairDigit d u v i < d*d := by
  have hu : digit d u i < d := Nat.mod_lt _ hd
  have hv : digit d v i < d := Nat.mod_lt _ hd
  have hlo : min (digit d u i) (digit d v i) + 1 ≤ d := (min_le_left ..).trans_lt hu
  have hhi : max (digit d u i) (digit d v i) < d := max_lt hu hv
  have h := Nat.mul_le_mul_right d hlo
  rw [Nat.succ_mul] at h
  unfold pairDigit
  omega

/-- The accumulated prefix fits the corresponding radix power. -/
theorem cubeRank_lt (d u v k : ℕ) (hd : 0 < d) : cubeRank d u v k < (d*d)^k := by
  induction k with
  | zero => simp [cubeRank]
  | succ k ih =>
    have h := Nat.mul_le_mul_left ((d*d)^k) (Nat.succ_le_of_lt (pairDigit_lt d u v k hd))
    rw [Nat.mul_succ] at h
    simp only [cubeRank, Finset.sum_range_succ, pow_succ]
    change cubeRank d u v k + _ < _
    rw [Nat.mul_comm (pairDigit d u v k)]
    omega

/-- The accumulated vertex ordinal fits in the binary digit bound. -/
theorem vertexNo_lt (d u v k : ℕ) : vertexNo d u v k < 2^k := by
  induction k with
  | zero => simp [vertexNo]
  | succ k ih =>
    have hb : flip d u v k ≤ 1 := Bool.toNat_le _
    have hp : 2^(k-1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul_right (2^(k-1)) hb
    simp only [Nat.one_mul] at hm
    simp only [vertexNo, Finset.sum_range_succ, pow_succ]
    change vertexNo d u v k + _ < _
    split <;> omega

/-- Layout loaded from the common frame and declaration header. -/
structure Layout where
  /-- Native frame base. -/
  frame : ℕ
  /-- Declaration-header address from frame word 63. -/
  header : ℕ
  /-- Symbol count per coordinate. -/
  d : ℕ
  /-- Number of product coordinates. -/
  axes : ℕ
  /-- Blocks in each ordered pair. -/
  blocks : ℕ
  /-- First word of the three-field directory. -/
  table : ℕ

/-- Number of product labels. -/
def Layout.Z (l : Layout) := l.d^l.axes

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.Z*l.Z

/-- Register ABI for the outer pair loop. Register 9 is its counter. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.d | 4 => l.axes | 5 => l.Z
  | 6 => l.blocks | 7 => l.table | 8 => l.count | 10 => l.d*l.d | _ => 0

/-- Registers fixed throughout both counted loops. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val ≤ 10 → j.val ≠ 9 → z.reg j = l.param j.val

/-- Runtime capacities for the actual addresses and ordinary numeric intermediates. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  positive : 0 < l.d
  axes : l.axes < 2^w
  radix : l.d*l.d < 2^w
  vertices : 2^l.axes < 2^w
  /-- Includes the unscaled oriented ordinal even if the number of blocks is zero. -/
  packets : 2*l.count*(l.blocks+1) < 2^w
  directory : l.table + 3*l.count < 2^w
  frame : l.frame+91 < 2^w
  header : l.header+7 < 2^w

/-- The radix-square width and the ordered-pair table have identical capacity. -/
theorem Layout.radixPower (l : Layout) : (l.d*l.d)^l.axes = l.count := by rw [mul_pow]; rfl

/-- Directory field at an absolute linear index. -/
def Layout.entry (l : Layout) (q f : ℕ) : ℕ :=
  let u := q/l.Z
  let v := q%l.Z
  match f with
  | 0 => kind l.d u v l.axes
  | 1 => firstPacketIndex l.d u v l.axes l.blocks
  | _ => vertexNo l.d u v l.axes

/-- Prefix image of the actual directory in shared word memory. -/
structure Image (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (mem : ℕ → ℕ) : Prop where
  fields : ∀ i < q, ∀ f < 3, mem (l.table+3*i+f) = l.entry i f
  outside : ∀ a, (a < l.table ∨ l.table+3*q ≤ a) → mem a = orig a

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryKernel
section
/-! # Native digit scan for an ordered label pair

Each iteration reads the next two symbols by division and remainder, sorts
them, and updates the cube rank, vertex number, kind and orientation. The
loop advances both positional powers by one multiplication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Running register interpretation after `i` low coordinates have been scanned. -/
structure Prefix (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  key : z.reg 9 = q
  axis : z.reg 20 = i
  place : z.reg 21 = l.d^i
  pairPlace : z.reg 22 = (l.d*l.d)^i
  vertexPlace : z.reg 23 = 2^(i-1)
  flag : z.reg 24 = kind l.d (q/l.Z) (q%l.Z) i
  rank : z.reg 25 = cubeRank l.d (q/l.Z) (q%l.Z) i
  orient : z.reg 26 = orientation l.d (q/l.Z) (q%l.Z) i
  vertex : z.reg 27 = vertexNo l.d (q/l.Z) (q%l.Z) i
  left : z.reg 28 = q/l.Z
  right : z.reg 29 = q%l.Z
  memory : z.mem = orig

/-- Initialize the local counters and decode source and destination from the row-major key. -/
def start : Code := .block [.copy 20 0,.copy 21 1,.copy 22 1,.copy 23 1,.copy 24 1,
  .copy 25 0,.copy 26 0,.copy 27 0,.binary .div 28 9 5,.binary .mod 29 9 5]

private def sortDigits : Code := .ifLt 31 30 (.block [.copy 32 31,.copy 33 30,.copy 34 1])
  (.block [.copy 32 30,.copy 33 31,.copy 34 0])

private def updateFlag : Code := .ifEq 30 31 (.copy 24 0) .nop

private def updateVertex : Code := .ifEq 20 0 (.copy 26 34)
  (.block [.binary .mul 35 34 23,.binary .add 27 27 35,.binary .add 23 23 23])

private def prepare : Code := .block [.binary .div 30 28 21,.binary .mod 30 30 3,
  .binary .div 31 29 21,.binary .mod 31 31 3,sortDigits,
  .binary .mul 32 32 3,.binary .add 32 32 33]

private def accumulate : Code := .block [updateFlag,.binary .mul 35 32 22,.binary .add 25 25 35,
  updateVertex,.binary .mul 22 22 10,.binary .mul 21 21 3,.binary .add 20 20 1]

/-- One complete native digit iteration. Registers 30 through 35 are temporary. -/
def body : Code := .seq prepare accumulate

/-- The complete digit scan, before writing the result to the output directory. -/
def kernel : Code := .seq start (.whileLt 20 4 body)

private theorem sort_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    sortDigits.evalNat p m r = Function.update (Function.update (Function.update r 32 (min (r 30) (r 31)))
      33 (max (r 30) (r 31))) 34 (if r 31 < r 30 then r 1 else r 0) := by
  by_cases h : r 31 < r 30
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_right h.le,max_eq_left h.le]
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_left (le_of_not_gt h),max_eq_right (le_of_not_gt h)]

private theorem flag_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateFlag.evalNat p m r = Function.update r 24 (if r 30 = r 31 then r 0 else r 24) := by
  by_cases h : r 30 = r 31 <;> simp [updateFlag,Code.evalNat,h]

private theorem vertex_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateVertex.evalNat p m r =
      Function.update (Function.update (Function.update (Function.update r
        26 (if r 20 = r 0 then r 34 else r 26))
        35 (if r 20 = r 0 then r 35 else r 34*r 23))
        27 (if r 20 = r 0 then r 27 else r 27+r 34*r 23))
        23 (if r 20 = r 0 then r 23 else r 23+r 23) := by
  funext j
  by_cases h : r 20 = r 0 <;> by_cases h26 : j=26 <;> by_cases h35 : j=35 <;>
    by_cases h27 : j=27 <;> by_cases h23 : j=23 <;>
    simp_all (config := {decide := true}) [updateVertex,Code.block,Code.evalNat,addressOp,Function.update]

private theorem accumulate_fields (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    let out := accumulate.evalNat p m s
    out 20 = s 20+s 1 ∧ out 21 = s 21*s 3 ∧ out 22 = s 22*s 10 ∧
    out 23 = (if s 20=s 0 then s 23 else s 23+s 23) ∧
    out 24 = (if s 30=s 31 then s 0 else s 24) ∧ out 25 = s 25+s 32*s 22 ∧
    out 26 = (if s 20=s 0 then s 34 else s 26) ∧
    out 27 = (if s 20=s 0 then s 27 else s 27+s 34*s 23) ∧ out 28 = s 28 ∧ out 29 = s 29 := by
  dsimp only
  simp only [accumulate,Code.block,Code.evalNat,flag_eval,vertex_eval,addressOp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem sort_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    sortDigits.safeReadOnly w p m r := by
  simp [sortDigits,Code.block,Code.safeReadOnly]

private theorem flag_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateFlag.safeReadOnly w p m r := by simp [updateFlag,Code.safeReadOnly]

private theorem vertex_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateVertex.safeReadOnly w p m r ↔ r 20 ≠ r 0 →
      r 34*r 23 < 2^w ∧ r 27+r 34*r 23 < 2^w ∧ r 23+r 23 < 2^w := by
  by_cases h : r 20 = r 0 <;> simp (config := {decide := true}) [updateVertex,Code.block,
    Code.evalNat,addressOp,addressOpFits,Code.safeReadOnly,h,Function.update]

private theorem sumVertex_succ (d u v i : ℕ) (hi : i ≠ 0) :
    vertexNo d u v (i+1) = vertexNo d u v i + flip d u v i * 2^(i-1) := by
  simp [vertexNo,Finset.sum_range_succ,hi]

private theorem sumRank_succ (d u v i : ℕ) :
    cubeRank d u v (i+1) = cubeRank d u v i + pairDigit d u v i * (d*d)^i := by
  simp [cubeRank,Finset.sum_range_succ]

private theorem flip_eq (d u v i : ℕ) : flip d u v i = if digit d v i < digit d u i then 1 else 0 := by
  by_cases h : digit d v i < digit d u i <;> simp [flip,h]

private theorem vertexPlace_succ {i : ℕ} (h : i ≠ 0) : 2^(i-1)+2^(i-1) = 2^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [pow_succ]
  simp; omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem body_spec (p : Arg → ℕ) (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState)
    (st : Prefix l q i orig z) {w : ℕ} (fit : l.Fits w) (hi : i < l.axes) :
    body.safeReadOnly w p z.mem z.reg ∧ Prefix l q (i+1) orig ⟨body.evalNat p z.mem z.reg,z.mem⟩ := by
  let u := q/l.Z
  let v := q%l.Z
  have r0 : z.reg 0 = 0 := st.ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r3 : z.reg 3 = l.d := st.ready 3 (by decide) (by decide)
  have r10 : z.reg 10 = l.d*l.d := st.ready 10 (by decide) (by decide)
  have hp : 0 < l.d^i := pow_pos fit.positive _
  have hsq : (l.d*l.d)^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_right (Nat.mul_pos fit.positive fit.positive) hi).trans_lt
    rw [l.radixPower]
    have := fit.directory
    omega
  have hplace : l.d^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ fit.positive) (i+1)).trans_lt hsq
  have hrank := (cubeRank_lt l.d u v (i+1) fit.positive).trans hsq
  have hv' := (vertexNo_lt l.d u v (i+1)).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt fit.vertices)
  have hpair := (pairDigit_lt l.d u v i fit.positive).trans fit.radix
  have hsucc := fit.axes
  have hsum : cubeRank l.d u v i + pairDigit l.d u v i * (l.d*l.d)^i < 2^w := sumRank_succ .. ▸ hrank
  have hterm : pairDigit l.d u v i * (l.d*l.d)^i < 2^w := (Nat.le_add_left ..).trans_lt hsum
  have hmin : min (digit l.d u i) (digit l.d v i)*l.d < 2^w := (Nat.le_add_right ..).trans_lt hpair
  have hplace' : l.d^i*l.d < 2^w := by simpa only [pow_succ] using hplace
  have hsq' : (l.d*l.d)^i*(l.d*l.d) < 2^w := by simpa only [pow_succ] using hsq
  have hincr : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt fit.axes
  have bits (h : i ≠ 0) : flip l.d u v i * 2^(i-1) < 2^w ∧
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) < 2^w ∧ 2^(i-1)+2^(i-1) < 2^w := by
    rw [sumVertex_succ _ _ _ _ h] at hv'
    exact ⟨(Nat.le_add_left ..).trans_lt hv', hv', (vertexPlace_succ h) ▸
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans_lt fit.vertices⟩
  have deq (x : ℕ) : x / l.d^i % l.d = digit l.d x i := rfl
  have peq : min (digit l.d u i) (digit l.d v i) * l.d + max (digit l.d u i) (digit l.d v i) = pairDigit l.d u v i := rfl
  have keep := body.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  have or0 : orientation l.d u v (i+1) = if i=0 then flip l.d u v i else orientation l.d u v i := by
    by_cases h : i=0 <;> simp [orientation,h]
  have vnext : vertexNo l.d u v (i+1) = if i=0 then vertexNo l.d u v i else
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) := by
    by_cases h : i=0 <;> simp [vertexNo,Finset.sum_range_succ,h]
  let r := prepare.evalNat p z.mem z.reg
  have kept (j : Reg) (hj : j.val < 30) : r j = z.reg j := prepare.evalNat_protected _ _ _ (by decide) j hj
  have hl : z.reg 28 = u := st.left
  have hr : z.reg 29 = v := st.right
  have prepOK : prepare.safeReadOnly w p z.mem z.reg := by
    simp (disch := decide) only [prepare,Code.block,Code.safeReadOnly,Code.evalNat,sort_safe,sort_eval,
      Function.update_self,Function.update_of_ne,addressOpFits,addressOp,st.place,hl,hr,r3,deq,
      hp,fit.positive,hmin,peq,hpair,and_true]
  have r30 : r 30 = digit l.d u i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,r3,deq]
  have r31 : r 31 = digit l.d v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hr,r3,deq]
  have r32 : r 32 = pairDigit l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r3,deq,peq]
  have r34 : r 34 = flip l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r0,r1,r3,deq,flip_eq]
  change (prepare.safeReadOnly w p z.mem z.reg ∧ accumulate.safeReadOnly w p z.mem r) ∧
    Prefix l q (i+1) orig ⟨accumulate.evalNat p z.mem r,z.mem⟩
  have rf : r 24 = kind l.d u v i := (kept _ (by decide)).trans st.flag
  have rr : r 25 = cubeRank l.d u v i := (kept _ (by decide)).trans st.rank
  have ro : r 26 = orientation l.d u v i := (kept _ (by decide)).trans st.orient
  have rv : r 27 = vertexNo l.d u v i := (kept _ (by decide)).trans st.vertex
  have r20 := (kept 20 (by decide)).trans st.axis
  have r21 := (kept 21 (by decide)).trans st.place
  have r22 := (kept 22 (by decide)).trans st.pairPlace
  have r23 := (kept 23 (by decide)).trans st.vertexPlace
  have rr0 := (kept 0 (by decide)).trans r0
  have rr1 := (kept 1 (by decide)).trans r1
  have rr3 := (kept 3 (by decide)).trans r3
  have rr10 := (kept 10 (by decide)).trans r10
  constructor
  · refine ⟨prepOK,?_⟩
    simp (disch := decide) only [accumulate,Code.block,Code.evalNat,Code.safeReadOnly,flag_eval,vertex_eval,
      flag_safe,vertex_safe,addressOp,addressOpFits,Function.update_self,Function.update_of_ne,
      r20,r21,r22,r23,r32,r34,rr,rv,rr0,rr1,rr3,rr10,hterm,hsum,hsq',hplace',hincr,true_and,and_true]
    exact bits
  · obtain ⟨f20,f21,f22,f23,f24,f25,f26,f27,f28,f29⟩ := accumulate_fields p z.mem r
    refine ⟨fun j hj hj' => (keep j (by omega)).trans (st.ready j hj hj'),(keep 9 (by decide)).trans st.key,
      ?_,?_,?_,?_,?_,?_,?_,?_,f28.trans ((kept _ (by decide)).trans st.left),
      f29.trans ((kept _ (by decide)).trans st.right),st.memory⟩
    · simpa only [r20,rr1] using f20
    · simpa only [r21,rr3,pow_succ] using f21
    · simpa only [r22,rr10,pow_succ] using f22
    · rw [r20,rr0,r23] at f23
      by_cases e : i=0
      · simpa [e] using f23
      · simpa only [ite_eq_right e,vertexPlace_succ e,Nat.add_sub_cancel] using f23
    · simpa only [r30,r31,rr0,rf,kind] using f24
    · simpa only [rr,r32,r22,sumRank_succ] using f25
    · rw [r20,rr0,r34,ro] at f26
      exact f26.trans or0.symm
    · rw [r20,rr0,rv,r34,r23] at f27
      exact f27.trans vnext.symm

private theorem start_spec (p : Arg → ℕ) (l : Layout) (q : ℕ) (z : NatState)
    (ready : l.Ready z) (key : z.reg 9 = q) {w : ℕ} (fit : l.Fits w) :
    start.safeReadOnly w p z.mem z.reg ∧ Prefix l q 0 z.mem ⟨start.evalNat p z.mem z.reg,z.mem⟩ := by
  have r0 : z.reg 0 = 0 := ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide) (by decide)
  have r5 : z.reg 5 = l.Z := ready 5 (by decide) (by decide)
  have hp : 0 < l.Z := pow_pos fit.positive _
  have keep := start.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  constructor
  · simp (disch := decide) [start,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,r5,hp]
  · refine ⟨fun j hj hj' => (keep j (by omega)).trans (ready j hj hj'), (keep 9 (by decide)).trans key, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) [start,Code.block,Code.evalNat,addressOp,cubeRank,vertexNo,kind,orientation,r0,r1,r5,key]

/-- The completed native scan returns the kind, cube rank, orientation and
vertex number, leaving every shared-memory word intact. -/
theorem run_kernel {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (ready : l.Ready (.ofWords s m))
    (key : readings s 9 = q) :
    BoundedRun pub mac kernel s m (start.slots+l.axes*(body.slots+1)+1)
      (Prefix l q l.axes (readings m)) := by
  obtain ⟨safe,out⟩ := start_spec (readings pub) l q (.ofWords s m) ready key fit
  obtain ⟨es,t,hr,hc,hread⟩ := start.runReadOnly pub mac m s safe
  have init : BoundedRun pub mac start s m start.slots (Prefix l q 0 (readings m)) :=
    ⟨es,t,m,hr,hc,by change Prefix l q 0 _ ⟨readings t,readings m⟩; rw [hread]; exact out⟩
  have step (i : ℕ) (hi : i < l.axes) (u : Bank w) (mu : Memory w) (st : Prefix l q i (readings m) (.ofWords u mu)) :
      BoundedRun pub mac body u mu body.slots (Prefix l q (i+1) (readings m)) := by
    obtain ⟨fits,hout⟩ := body_spec (readings pub) l q i (readings m) (.ofWords u mu) st fit hi
    obtain ⟨fs,y,run,hcap,hy⟩ := body.runReadOnly pub mac mu u fits
    exact ⟨fs,y,mu,run,hcap,by change Prefix l q (i+1) _ ⟨readings y,readings mu⟩; rw [hy]; exact hout⟩
  have loop (u : Bank w) (mu : Memory w) (st : Prefix l q 0 (readings m) (.ofWords u mu)) :=
    run_counted_loop pub mac 20 4 body l.axes body.slots (fun i => Prefix l q i (readings m))
      (fun _ _ h => ⟨h.axis,h.ready 4 (by decide) (by decide)⟩) step 0 (Nat.zero_le _) u mu st
  simpa only [kernel, Nat.sub_zero, Nat.add_assoc] using init.seq loop

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryPass
section
/-! # Building the ordered label-pair directory by one native traversal

Each row uses the two labels decoded from the pair counter. Its three output
words are written consecutively, and the rest of the shared memory is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def storeFields : Code := .block [.constant 35 3,.binary .mul 36 9 35,.binary .add 36 7 36,
  .store 36 24,.binary .add 36 36 1,.binary .mul 35 25 2,.binary .add 35 35 26,
  .binary .mul 35 35 6,.store 36 35,.binary .add 36 36 1,.store 36 27]

/-- Store the kind, first packet ordinal and vertex ordinal, then increment the row counter. -/
def commit : Code := .seq storeFields (.binary .add 9 9 1)

/-- Complete native per-key operation. -/
def writeRow : Code := .seq kernel commit

/-- Directory construction, with exactly one digit scan for each ordered pair. -/
def pass : Code := .seq (.copy 9 0) (.whileLt 9 8 writeRow)

/-- Stable registers, row cursor, and exact RAM image at an outer-loop boundary. -/
structure RowState (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  cursor : z.reg 9 = q
  image : Image l orig q z.mem

private def writeFields (l : Layout) (mem : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  let base := l.table+3*q
  Function.update (Function.update (Function.update mem base (l.entry q 0))
    (base+1) (l.entry q 1)) (base+2) (l.entry q 2)

private theorem image_write (l : Layout) (orig mem : ℕ → ℕ) (q : ℕ) (h : Image l orig q mem) :
    Image l orig (q+1) (writeFields l mem q) := by
  constructor
  · intro i hi f hf
    by_cases hit : i=q
    · subst i
      interval_cases f <;> simp (disch := omega) only [writeFields,Nat.add_zero,Function.update_self,Function.update_of_ne]
    · have h0 : l.table+3*i+f ≠ l.table+3*q := by omega
      have h1 : l.table+3*i+f ≠ l.table+3*q+1 := by omega
      have h2 : l.table+3*i+f ≠ l.table+3*q+2 := by omega
      simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
        using h.fields i (by omega) f hf
  · intro a ha
    have h0 : a ≠ l.table+3*q := by omega
    have h1 : a ≠ l.table+3*q+1 := by omega
    have h2 : a ≠ l.table+3*q+2 := by omega
    simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
      using h.outside a (by omega)

set_option maxRecDepth 5000 in
private theorem commit_spec (p : Arg → ℕ) (l : Layout) {w q : ℕ} (orig mem : ℕ → ℕ) (z : NatState)
    (st : Prefix l q l.axes mem z) (himg : Image l orig q mem) (fit : l.Fits w) (hq : q < l.count) :
    commit.fixedSafe w p z ∧ RowState l orig (q+1) (commit.fixedEval p z) := by
  let u := q/l.Z
  let v := q%l.Z
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r2 : z.reg 2 = 2 := st.ready 2 (by decide) (by decide)
  have r6 : z.reg 6 = l.blocks := st.ready 6 (by decide) (by decide)
  have r7 : z.reg 7 = l.table := st.ready 7 (by decide) (by decide)
  have rank : z.reg 25 = cubeRank l.d u v l.axes := st.rank
  have orient : z.reg 26 = orientation l.d u v l.axes := st.orient
  have hr := cubeRank_lt l.d u v l.axes fit.positive
  rw [l.radixPower] at hr
  have ho : orientation l.d u v l.axes ≤ 1 := by unfold orientation; split; omega; exact Bool.toNat_le _
  have hi : cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes ≤ 2*l.count := by omega
  have hsmall : 2*l.count < 2^w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt fit.packets
  have hscale : (cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes)*l.blocks < 2^w :=
    (Nat.mul_le_mul hi (Nat.le_succ _)).trans_lt fit.packets
  have ht := fit.directory
  have hw : 3 < 2^w := by omega
  have h0 : q*3 < 2^w := by omega
  have hbase : l.table+q*3 < 2^w := by omega
  have hnext : l.table+q*3+1 < 2^w := by omega
  have hend : l.table+q*3+1+1 < 2^w := by omega
  have hkey : q+1 < 2^w := by omega
  have ht0 : cubeRank l.d u v l.axes*2 < 2^w := by omega
  have ht1 := hi.trans_lt hsmall
  constructor
  · change (3 < 2^w ∧ z.reg 9*3 < 2^w ∧ z.reg 7+z.reg 9*3 < 2^w ∧ True ∧
      z.reg 7+z.reg 9*3+z.reg 1 < 2^w ∧ z.reg 25*z.reg 2 < 2^w ∧
      z.reg 25*z.reg 2+z.reg 26 < 2^w ∧ (z.reg 25*z.reg 2+z.reg 26)*z.reg 6 < 2^w ∧
      True ∧ z.reg 7+z.reg 9*3+z.reg 1+z.reg 1 < 2^w ∧ True) ∧ z.reg 9+z.reg 1 < 2^w
    rw [st.key,rank,orient,r1,r2,r6,r7]
    exact ⟨⟨hw,h0,hbase,trivial,hnext,ht0,ht1,hscale,trivial,hend,trivial⟩,hkey⟩
  · have keep (j : Reg) (hj : j.val ≤ 10) (hj9 : j.val ≠ 9) :
        (commit.fixedEval p z).reg j = z.reg j := by
      have ne9 : j ≠ 9 := fun h => hj9 (congrArg Fin.val h)
      exact (Function.update_of_ne ne9 ..).trans (storeFields.fixedEval_protected p z
        (lo := 35) (by decide) j (by omega))
    refine ⟨fun j hj h9 => (keep j hj h9).trans (st.ready j hj h9), ?_, ?_⟩
    · change z.reg 9+z.reg 1=q+1
      rw [st.key,r1]
    · have eqmem : (commit.fixedEval p z).mem = writeFields l mem q := by
        change Function.update (Function.update (Function.update z.mem (z.reg 7+z.reg 9*3) (z.reg 24))
          (z.reg 7+z.reg 9*3+z.reg 1) ((z.reg 25*z.reg 2+z.reg 26)*z.reg 6))
          (z.reg 7+z.reg 9*3+z.reg 1+z.reg 1) (z.reg 27) = writeFields l mem q
        rw [st.memory,st.key,st.flag,st.rank,st.orient,st.vertex,r1,r2,r6,r7,Nat.mul_comm q 3]
        rfl
      rw [eqmem]
      exact image_write l orig mem q himg

/-- A single row scan has a cost linear in the number of coordinates and gives
the next exact directory prefix. -/
theorem run_writeRow {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (orig : ℕ → ℕ) {q : ℕ} (s : Bank w) (m : Memory w) (fit : l.Fits w) (hq : q < l.count)
    (st : RowState l orig q (.ofWords s m)) :
    BoundedRun pub mac writeRow s m (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l orig (q+1)) := by
  apply (run_kernel pub mac l s m q fit st.ready st.cursor).seq
  intro t mt ht
  obtain ⟨safe, out⟩ := commit_spec (readings pub) l orig (readings m) (.ofWords t mt) ht st.image fit hq
  exact (commit.runFixed pub mac t mt safe).mono le_rfl (fun _ he => he ▸ out)

/-- The pass emits all `Z²` directory rows, with total work bounded by a fixed
linear function of the dimension times the number of pairs. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub mac pass s m (2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1))
      (RowState l (readings m) l.count) := by
  have init : BoundedRun pub mac (.copy 9 0) s m 1 (RowState l (readings m) 0) := by
    apply ((Code.copy 9 0).runFixed pub mac s m trivial).mono le_rfl
    rintro z rfl
    refine ⟨fun j hj hj9 => ?_, ready 0 (by decide) (by decide), ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩⟩
    exact (Function.update_of_ne (show j ≠ 9 from fun h => hj9 (congrArg Fin.val h)) ..).trans (ready j hj hj9)
  have loop (t : Bank w) (mt : Memory w) (ht : RowState l (readings m) 0 (.ofWords t mt)) :=
    run_counted_loop pub mac 9 8 writeRow l.count (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l (readings m)) (fun _ _ h => ⟨h.cursor,h.ready 8 (by decide) (by decide)⟩)
      (fun _ h t mt ht => run_writeRow pub mac l _ t mt fit h ht) 0 (Nat.zero_le _) t mt ht
  apply (init.seq loop).mono _ (fun _ => id)
  simp only [Nat.sub_zero]; omega

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPass
section
/-! # Scoring and committing a label by traversing the physical bin directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After a bin query, consume its old and new contributions in registers 26 and 27
and the cache address in register 31. Register 9 is scratch and 37 is the cursor. -/
def passUpdate : Bool → Code
  | false => .block [.load 9 31, .binary .mul 9 9 27, .binary .add 16 16 9,
      .binary .add 37 37 20]
  | true => .block [.load 9 31, .binary .sub 9 9 26, .binary .add 9 9 27,
      .store 31 9, .binary .add 37 37 20]

/-- Reset the bin ordinal and traverse exactly the directory size in register 39. -/
def pass (commit : Bool) (bin : Code) : Code := .seq (.constant 37 0)
  (.whileLt 37 39 (.seq bin (passUpdate commit)))

/-- Prefix memory is the input cache on a trial and the updated cache on a commit. -/
def PassBins.memory (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if commit then b.image m i else m

/-- Register 16 accumulates the trial sum and is preserved during commit. -/
def PassBins.total (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (score i : ℕ) : ℕ :=
  if commit then score else score + b.score m i

/-- Arithmetic requirements of the cache-update instructions at the current bin. -/
def PassBins.fits (b : PassBins) (commit : Bool) (w : ℕ) (m : ℕ → ℕ) (score i : ℕ) : Prop :=
  if commit then
    b.before i ≤ b.image m i (b.addr i) ∧
      b.image m i (b.addr i) - b.before i + b.after i < 2^w
  else score + b.score m i + m (b.addr i) * b.after i < 2^w

private theorem update_result (b : PassBins) (commit : Bool) (env : Arg → ℕ)
    (m : ℕ → ℕ) (z : NatState) (w score i : ℕ)
    (hm : z.mem = b.memory commit m i) (hs : z.reg 16 = b.total commit m score i)
    (hi : z.reg 37 = i) (ho : z.reg 20 = 1) (ha : z.reg 31 = b.addr i)
    (hb : z.reg 26 = b.before i) (hn : z.reg 27 = b.after i)
    (fit : b.fits commit w m score i) (inc : i+1 < 2^w) :
    (passUpdate commit).fixedSafe w env z ∧
    let out := (passUpdate commit).fixedEval env z
    out.reg 37 = i+1 ∧ out.reg 16 = b.total commit m score (i+1) ∧
      out.mem = b.memory commit m (i+1) := by
  cases commit <;> simp only [PassBins.fits, PassBins.total, PassBins.memory,
    Bool.false_eq_true, ite_false, ite_true] at hm hs fit ⊢
  · have prod : m (b.addr i) * b.after i < 2^w := by omega
    simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,fit,inc,
      prod,PassBins.score_succ,← Nat.add_assoc]
  · simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,hb,
      fit.1,fit.2,inc,PassBins.image]

private theorem pass_kept (commit : Bool) (bin : Code) (k : Reg) (keep : (pass commit bin).keeps k) :
    k ≠ 37 ∧ bin.keeps k = true ∧ (passUpdate commit).keeps k = true := by
  simpa [pass,Code.keeps] using keep

/-- Register 20 supplies one and register 39 supplies the directory length. -/
theorem pass_control_keeps (commit : Bool) (bin : Code) (k : Reg)
    (which : k = 20 ∨ k = 39) (hb : bin.keeps k = true) : (pass commit bin).keeps k = true := by
  rcases which with rfl | rfl <;> cases commit <;> simp (config := {decide := true})
    [pass,passUpdate,Code.block,Code.keeps,hb]

/-- Execute the physical bin pass from a word bank. The bin evaluator is invoked only
with the actual memory image of the previously visited ordinals. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (bin : Code) (b : PassBins) (s : Bank w) (m : Memory w)
    (G cost : ℕ) (bound : (s 39).val = G) (one : (s 20).val = 1)
    (control : ∀ k ∈ ([16,20,37,39] : List Reg), bin.keeps k = true)
    (kernel : ∀ i < G, ∀ (t : Bank w) (mt : Memory w),
      (∀ k, (pass commit bin).keeps k = true → t k = s k) →
      (t 37).val = i → readings mt = b.memory commit (readings m) i →
      ∃ es u, Runs pub macros bin t mt es u mt ∧ traceCost es ≤ cost ∧
        (u 26).val = b.before i ∧ (u 27).val = b.after i ∧ (u 31).val = b.addr i)
    (fit : ∀ i < G, b.fits commit w (readings m) (s 16).val i) :
    ∃ es t mt, Runs pub macros (pass commit bin) s m es t mt ∧
      traceCost es ≤ G*(cost+6)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let P i (z : NatState) := (∀ k, (pass commit bin).keeps k = true → z.reg k = (s k).val) ∧
    z.reg 37 = i ∧ z.reg 16 = b.total commit (readings m) (s 16).val i ∧
    z.mem = b.memory commit (readings m) i
  have regs i z (h : P i z) : z.reg 37 = i ∧ z.reg 39 = G :=
    ⟨h.2.1,(h.1 39 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans bound⟩
  let body := Code.seq bin (passUpdate commit)
  have step (i : ℕ) (hi : i < G) (t : Bank w) (mt : Memory w) (h : P i (.ofWords t mt)) :
      BoundedRun pub macros body t mt (cost+5) (P (i+1)) := by
    obtain ⟨es,u,ru,cu,ub,un,ua⟩ := kernel i hi t mt (fun k hk => Fin.ext (h.1 k hk)) h.2.1 h.2.2.2
    have kept (k : Reg) (hk : k ∈ ([16,20,37,39] : List Reg)) : u k = t k :=
      ru.keepsReg (control k hk)
    have tOne := (h.1 20 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans one
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (bound ▸ (s 39).isLt)
    obtain ⟨safe,next⟩ := update_result b commit (readings pub) (readings m) (.ofWords u mt) w (s 16).val i
      h.2.2.2 ((congrArg Fin.val (kept 16 (by decide))).trans h.2.2.1)
      ((congrArg Fin.val (kept 37 (by decide))).trans h.2.1)
      ((congrArg Fin.val (kept 20 (by decide))).trans tOne) ua ub un (fit i hi) inc
    obtain ⟨fs,v,mv,rv,cv,ev⟩ := (passUpdate commit).runFixed pub macros u mt safe
    have rr : Runs pub macros body t mt (es++fs) v mv := ru.seq rv
    refine ⟨_,v,mv,rr,?_,?_,?_⟩
    · have slots : (passUpdate commit).slots ≤ 5 := by cases commit <;> decide
      exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cu (cv.trans slots))
    · intro k hk
      have keep := pass_kept commit bin k hk
      exact (congrArg Fin.val (rr.keepsReg (Bool.and_eq_true_iff.mpr keep.2))).trans (h.1 k hk)
    · rw [ev]
      exact next
  let init := Function.update s (37 : Reg) (0 : Word w)
  have initRun : Runs pub macros (.constant 37 0) s m [tick w] init m := Runs.localStep m rfl rfl
  have initState : P 0 (.ofWords init m) := by
    refine ⟨fun k hk => congrArg Fin.val (Function.update_of_ne (pass_kept commit bin k hk).1 ..),?_,?_,?_⟩
    · simp [init,NatState.ofWords,readings]
    · cases commit <;> simp (config := {decide := true})
        [init,NatState.ofWords,readings,PassBins.total,PassBins.score]
    · cases commit <;> rfl
  obtain ⟨es,t,mt,run,hc,h⟩ := run_counted_loop pub macros 37 39 body G (cost+5)
    P regs step 0 (Nat.zero_le _) init m initState
  refine ⟨_,t,mt,initRun.seq run,?_,h.2⟩
  change 1 + traceCost es ≤ _
  simp only [Nat.sub_zero] at hc
  change traceCost es ≤ G*(cost+6)+1 at hc
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end
