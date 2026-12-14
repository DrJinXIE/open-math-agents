-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0236x3
import OAI.Fused.B0241
import OAI.Fused.B0239
import OAI.Fused.B0208
import OAI.Fused.B0233x2
import OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
import OAI.Fused.B0221
import OAI.Fused.B0232
import OAI.Fused.B0233x0
import OAI.Fused.B0240
import Mathlib.Data.List.GetD
import OAI.Fused.B0106x0
import OAI.Fused.B0104

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRows
section
/-! # Executing the physical packet and singleton iterators

The only varying code is the local work for a selected packet or bit family.
Candidate generation, digit validation, address preparation, counter advance,
and skipped candidates use fixed ordinary instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube Cube.Physical.Owned

variable {n d blocks w : ℕ}

/-- Input registers for an owned packet row. -/
def packetReady (i : Fin (n+1)) (pair : Symbols d) (stride base cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ z.reg 10 = d ∧ z.reg 11 = d*d ∧
  z.reg 12 = (d*d)^i.val ∧ z.reg 13 = blocks ∧ z.reg 14 = pair.val.1.val ∧
  z.reg 15 = pair.val.2.val ∧ z.reg 16 = stride ∧ z.reg 17 = base ∧ z.reg 18 = cursor ∧
  z.reg 19 = packetTrials n d blocks

/-- Register-level address delivered to the packet callback. -/
def packetAt (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ)
    (t : Fin (packetTrials n d blocks)) (z : NatState) : Prop :=
  let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
  z.reg 24 = base+k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k

/-- The full local packet loop runs exactly the successful checks on the
physical row. Its output contains their accumulated state in the invariant. -/
theorem packetRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (stride base : ℕ) (body : Code)
    (cost : Fin (packetTrials n d blocks) → ℕ) (good : Fin (packetTrials n d blocks) → Prop)
    (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → packetReady (blocks := blocks) i pair stride base k z)
    (fit : packetTrials n d blocks < 2^w) (hs : 0 < stride)
    (room : ∀ t : Fin (packetTrials n d blocks),
      base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w)
    (visit : ∀ t, packetTrialValid t → ∀ s m, I t.val (.ofWords s m) →
      packetAt i pair stride base t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (packetTrials n d blocks), ¬packetTrialValid t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (packetCandidate n) body) s m
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then cost t else 1))+1)
      (∀ t, packetTrialValid t → good t) (I (packetTrials n d blocks)) := by
  apply finiteRow_run pub macros (packetCandidate n) body (6*n+19) cost packetTrialValid good
    (packetAt i pair stride base) I fit stable ?_ ?_ (packetCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,_⟩ := regs t.val _ hi
    apply (packetCandidate_run pub macros u mu i pair t r0 r1 r2 r10 r11 r12 r13 r14 r15
      r16 r17 r18 hs (room t)).mono le_rfl
    rintro z ⟨a,o,k,f,hl,hm⟩
    exact ⟨⟨a,o,k⟩,f,hl,hm⟩

/-- Input registers for one orientation of a singleton row. -/
def singleReady (i : Fin (n+1)) (a b : Fin d) (cursor : ℕ) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 10 = d ∧ z.reg 11 = d^n ∧ z.reg 12 = d^i.val ∧
  z.reg 14 = a.val ∧ z.reg 15 = b.val ∧ z.reg 18 = cursor ∧ z.reg 19 = singlePairTrials n d

/-- The callback reads the actual full label codes of the two endpoints. -/
def singleAt (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) (z : NatState) : Prop :=
  let p := (singleOrderedPairs i a b t).val
  z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val

/-- The singleton family fragment is entered only for actual singleton pairs,
where registers 24 and 25 contain the true ordered endpoint labels. -/
theorem singleRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (a b : Fin d) (body : Code) (cost : Fin (singlePairTrials n d) → ℕ)
    (good : Fin (singlePairTrials n d) → Prop) (I : ℕ → NatState → Prop) (stable : stableLow I)
    (regs : ∀ k z, I k z → singleReady i a b k z)
    (fit : singlePairTrials n d < 2^w) (labels : d^(n+1) ≤ 2^w)
    (visit : ∀ t, singleTrialValid i a b t → ∀ s m, I t.val (.ofWords s m) →
      singleAt i a b t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t : Fin (singlePairTrials n d), ¬singleTrialValid i a b t →
      ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop (singleCandidate n) body) s m
      ((∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i a b t then cost t else 1))+1)
      (∀ t, singleTrialValid i a b t → good t) (I (singlePairTrials n d)) := by
  apply finiteRow_run pub macros (singleCandidate n) body (6*n+17) cost (singleTrialValid i a b)
    good (singleAt i a b) I fit stable ?_ ?_ (singleCandidate_deterministic n) visit skip s m start
  · intro k z hi
    obtain ⟨_,h1,_,_,_,_,_,hc,hN⟩ := regs k z hi
    exact ⟨h1,hc,hN⟩
  · intro t u mu hi
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,r18,_⟩ := regs t.val _ hi
    apply (singleCandidate_run pub macros u mu i a b t r0 r1 r10 r11 r12 r14 r15 r18
      (Fin.isLt _ |>.trans_le labels) (Fin.isLt _ |>.trans_le labels)).mono le_rfl
    rintro z ⟨src,dst,f,hl,hm⟩
    exact ⟨⟨src,dst⟩,f,hl,hm⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupModel
section
/-! # Addressed inputs of the physical cube row iterators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Primary and secondary scalars needed by the row setup code. -/
structure Layout where
  /-- Symbol alphabet. -/
  d : ℕ
  /-- Number of physical blocks. -/
  blocks : ℕ
  /-- Scalar block width. -/
  bc : ℕ
  /-- Base of the table of alphabet powers. -/
  power : ℕ
  /-- Secondary header base. -/
  header : ℕ
  /-- Packet bank base. -/
  bank : ℕ

/-- Real frame and table words read by the native setup. -/
structure Layout.Loaded (l : Layout) (n : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  axes : frameField pub mem 60 = n+1
  /-- Scalar width. -/
  bc : frameField pub mem 61 = l.bc
  /-- Power table pointer. -/
  power : frameField pub mem 62 = l.power
  /-- Header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Physical blocks. -/
  blocks : mem (l.header+7) = l.blocks
  /-- Actual bank pointer. -/
  bank : mem (l.header+8) = l.bank
  /-- Every table entry used by a valid axis, including the last. -/
  powers : ∀ j ≤ n, mem (l.power+j) = l.d^j

/-- Address and arithmetic bounds for the mixed-radix row loop setup. -/
structure Layout.Fits (l : Layout) (w n frame : ℕ) : Prop where
  /-- Last primary-frame address read. -/
  primary : frame+63 < 2^w
  /-- Last secondary field read. -/
  header : l.header+8 < 2^w
  /-- Last addressed power. -/
  powers : l.power+n < 2^w
  /-- Symbol square radix. -/
  square : l.d*l.d < 2^w
  /-- Whole singleton trial bound. -/
  endpoints : l.d^n*l.d^n < 2^w
  /-- Bits in the oriented scalar-block rectangle. -/
  single : l.blocks*l.bc < 2^w

/-- Calling registers kept across each row setup. -/
abbrev Held (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23,36,37] : List Reg)

/-- Native setup common to the packet and singleton iterators. It also computes the
singleton trial count and the per-orientation number of scalar bits. -/
def single : Code := .block [readFrame 10 62 63 59,readFrame 5 62 63 60,.binary .sub 5 5 1,
  readFrame 51 62 63 63,.constant 54 7,.binary .add 54 51 54,.load 13 54,
  .constant 54 8,.binary .add 54 51 54,.load 17 54,readFrame 52 62 63 62,
  .binary .add 53 52 4,.load 12 53,.binary .add 53 52 5,.load 11 53,
  .binary .mul 19 11 11,readFrame 55 62 63 61,.binary .mul 21 13 55,
  .copy 18 0,.constant 2 2]

/-- Read-only register result before selecting an orientation or a packet stride. -/
structure Prepared (l : Layout) (n i : ℕ) (reg : Reg → ℕ) : Prop where
  /-- Orientation radix. -/
  two : reg 2 = 2
  /-- Number of other coordinates. -/
  dim : reg 5 = n
  /-- Symbol radix. -/
  radix : reg 10 = l.d
  /-- Number of other-coordinate labels. -/
  labels : reg 11 = l.d^n
  /-- Grouping coordinate place. -/
  place : reg 12 = l.d^i
  /-- Packet blocks. -/
  blocks : reg 13 = l.blocks
  /-- Packet-bank base. -/
  bank : reg 17 = l.bank
  /-- Initial trial cursor. -/
  cursor : reg 18 = 0
  /-- Ordered endpoint label trial count. -/
  trials : reg 19 = singlePairTrials n l.d
  /-- Bits at one singleton orientation. -/
  bits : reg 21 = l.blocks*l.bc

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyFamily
section
/-! # Native local tallies for a whole accepted singleton interval

One classified ordered label pair supplies its two packed endpoint words.
Only that pair's occupied interval is traversed. Each offset executes the
physical cut scan, adding one precisely on directions where the two radix
digits differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube.RowAccum VPVNP.BurstRAM

/-- Initialize the actual row base, dimension, and radix for the accepted pair. -/
def setup : Code := .block [.copy 45 9, .binary .add 46 5 1, .copy 47 10]

/-- Run one actual coordinate-tally scan per scalar singleton offset. -/
def family : Code := .seq setup (Owned.bitLoop singleLoop)

/-- Memory after `k` bits of one singleton family have been added. -/
def familyImage (mem : ℕ → ℕ) (base dim d x y k addr : ℕ) :=
  mem addr + k*(if base ≤ addr ∧ addr < base+dim then unequalDigit d x y (addr-base) else 0)

private theorem image_step (mem : ℕ → ℕ) (base dim d x y k : ℕ) :
    singleImage (familyImage mem base dim d x y k) base d x y dim =
      familyImage mem base dim d x y (k+1) := by
  funext a
  by_cases h : base ≤ a ∧ a < base+dim <;> simp [singleImage, familyImage, h, Nat.succ_mul, Nat.add_assoc]

/-- The singleton callback computes its exact aggregate row image and
preserves the outer candidate registers. It accepts every legal layout. -/
theorem family_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base n d x y bits : ℕ)
    (r0 : (r 0).val = 0) (r1 : (r 1).val = 1) (rb : (r 9).val = base)
    (rn : (r 5).val = n) (rd : (r 10).val = d) (rx : (r 24).val = x) (ry : (r 25).val = y)
    (r21 : (r 21).val = bits) (hd : 0 < d) (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j < n+1, readings m (base+j) + bits*unequalDigit d x y j < 2^w) :
    TestRun pub macros family r m (5 + bits*(13*(n+1)+7)) True (fun z =>
      z.mem = familyImage (readings m) base (n+1) d x y bits ∧
      ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val) := by
  let I (k : ℕ) (z : NatState) : Prop := z.reg 20 = k ∧ z.reg 21 = bits ∧ z.reg 1 = 1 ∧
    z.reg 45 = base ∧ z.reg 46 = n+1 ∧ z.reg 47 = d ∧ z.reg 24 = x ∧ z.reg 25 = y ∧
    z.mem = familyImage (readings m) base (n+1) d x y k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val
  have regs (j : ℕ) (z : NatState) (hj : I j z) := And.intro hj.1 hj.2.1
  have visit (k : ℕ) (hk : k < bits) (u : Bank w) (mm : Memory w) (hh : I k (.ofWords u mm)) :
      TestRun pub macros singleLoop u mm (13*(n+1)+5) True (Owned.nextAt I 20 k) := by
    obtain ⟨h20,h21,h1,h45,h46,h47,h24,h25,hm,hr⟩ := hh
    have cap (j : ℕ) (hj : j < n+1) : readings mm (base+j) + unequalDigit d x y j < 2^w := by
      change (NatState.ofWords u mm).mem _ + _ < _
      rw [hm]
      simp only [familyImage, Nat.le_add_right, Nat.add_lt_add_iff_left, hj, and_self, ite_true,
        Nat.add_sub_cancel_left]
      have h := Nat.mul_le_mul_right (unequalDigit d x y j) hk
      rw [Nat.succ_mul] at h
      exact (by omega : readings m (base+j) + k*unequalDigit d x y j + unequalDigit d x y j ≤
        readings m (base+j)+bits*unequalDigit d x y j).trans_lt (fit j hj)
    have run := singleLoop_run pub macros u mm base (n+1) d x y h45 h46 h47 h24 h25 hd room cap
    obtain ⟨es,t,mt,rt,cost,mem⟩ := run
    have keep (j : Reg) (hj : j.val < 50) : (t j).val = (u j).val :=
      congrArg Fin.val (rt.keepsReg ((by decide : ∀ j : Reg, j.val < 50 → singleLoop.keeps j = true) j hj))
    have br : BoundedRun pub macros singleLoop u mm (13*(n+1)+5) (Owned.nextAt I 20 k) := by
      refine ⟨es,t,mt,rt,cost,(keep 1 (by decide)).trans h1,(keep 20 (by decide)).trans h20,?_⟩
      have hm' : readings mt = familyImage (readings m) base (n+1) d x y (k+1) := by
        change (NatState.ofWords t mt).mem = _
        rw [mem, show readings mm = _ from hm, image_step]
      have eq (j : Reg) (hj : j.val < 50) (hne : j ≠ 20) :
          (Owned.increment 20 (.ofWords t mt)).reg j = (u j).val :=
        (Function.update_of_ne hne ..).trans (keep j hj)
      refine ⟨?_, (eq 21 (by decide) (by decide)).trans h21, (eq 1 (by decide) (by decide)).trans h1,
        (eq 45 (by decide) (by decide)).trans h45, (eq 46 (by decide) (by decide)).trans h46,
        (eq 47 (by decide) (by decide)).trans h47, (eq 24 (by decide) (by decide)).trans h24,
        (eq 25 (by decide) (by decide)).trans h25, hm', fun j hj hne => (eq j (by omega) hne).trans (hr j hj hne)⟩
      simp [Owned.increment, NatState.ofWords, readings, keep 20 (by decide), show (u 20).val = k from h20]
    exact br.asTest (by decide)
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simpa (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,readings,rn,r1] using dim
  have init := (setup.runFixed pub macros r m safe).asTest (by decide)
  have run := init.seq (b := Owned.bitLoop singleLoop) (cb := 2 + bits*(13*(n+1)+7))
    (ob := True) (Q := I bits) (fun u mm hu => by
      have hz : readings u 0 = 0 := by
        have e := congrArg (fun z : NatState => z.reg 0) hu
        exact (e.trans (setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) 0 (by decide))).trans r0
      apply (Owned.bitLoop_run singleLoop bits (fun _ => 13*(n+1)+5) (fun _ => True) I
        (r21 ▸ (r 21).isLt) regs visit u mm hz ?_).mono (by simp) (by simp) (fun _ h => h)
      change I 0 ⟨Function.update (NatState.ofWords u mm).reg 20 0,(NatState.ofWords u mm).mem⟩
      rw [hu]
      refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r21
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r1
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rb
      · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,rn,r1]
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rd
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rx
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using ry
      · funext a
        simp [setup,Code.block,Code.fixedEval,Code.evalNat,familyImage,NatState.ofWords]
      · intro j hj hne
        change Function.update _ _ _ _ = _
        rw [Function.update_of_ne hne]
        exact setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) j (by omega))
  exact run.mono (by change 3+(2+_) ≤ _; omega) (by simp) (fun _ hz => hz.2.2.2.2.2.2.2.2)

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupSingle
section
/-! # Native setup for the two orientations of an owned singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Shared-frame reads compute the grouping place, number of trials and scalar width. -/
theorem prepare_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : l.Fits w n (readings pub 0)) (h0 : readings s 0 = 0) (h1 : readings s 1 = 1)
    (axis : readings s 4 = i.val) : BoundedRun pub mac single s m single.slots (fun z =>
      Prepared l n i.val z.reg ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  obtain ⟨d,axes,bc,power,header,blocks,bank,powers⟩ := loaded
  simp only [frameField] at d axes bc power header
  have pi := powers i.val (Nat.le_of_lt_succ i.isLt)
  have pn := powers n le_rfl
  have frame (dst : Reg) (f : Word 8) (st : NatState) (h : f.val ≤ 63) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st := readFrame_fixedSafe _ _ _ _ _
        ((Nat.add_le_add_left h _).trans_lt fit.primary)
  have room : single.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [single,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,d,axes,bc,power,header,
      blocks,bank,pn,axis,h1,fit.header,fit.powers,fit.endpoints,fit.single,
      frame _ _ _ (by decide : (59 : Word 8).val ≤ 63),frame _ _ _ (by decide : (60 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (61 : Word 8).val ≤ 63),frame _ _ _ (by decide : (62 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (63 : Word 8).val ≤ 63)]
    have hi := i.isLt
    have hh := fit.header
    have hp := fit.powers
    omega
  apply (Code.runFixed single pub mac s m room).mono le_rfl
  rintro _ rfl
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,d,axes,bc,power,header,blocks,bank,pi,pn,axis,h0,h1,singlePairTrials]
  · intro j hj
    simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;>
      simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,NatState.ofWords]
  · simp [single,Code.block,readFrame_fixedEval,Code.fixedEval,NatState.ofWords]

/-- Singleton row setup supplies the full iterator contract and the endpoint scalar-bit count. -/
theorem single_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (a b : Fin l.d)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (axis : readings s 4 = i.val)
    (ha : readings s 14 = a.val) (hb : readings s 15 = b.val) :
    BoundedRun pub mac single s m single.slots (fun z => Owned.singleReady i a b 0 z ∧ z.reg 5 = n ∧
      z.reg 21 = l.blocks*l.bc ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac s m l i loaded fit h0 h1 axis).mono le_rfl
  rintro z ⟨p,keep,mem⟩
  exact ⟨⟨(keep _ (by decide)).trans h0,(keep _ (by decide)).trans h1,p.radix,p.labels,p.place,
    (keep _ (by decide)).trans ha,(keep _ (by decide)).trans hb,p.cursor,p.trials⟩,p.dim,p.bits,keep,mem⟩

/-- Reverse the two endpoint symbols for the second orientation. -/
def swap : Code := .block [.copy 54 14,.copy 14 15,.copy 15 54]

/-- The reversed row has exactly the interchanged endpoint symbols, with memory, trial
cursor and every other caller register preserved. -/
theorem swap_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    BoundedRun pub mac swap s m 3 (fun z => z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 14 ∧
      (∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (Code.runFixed swap pub mac s m (by exact ⟨trivial,trivial,trivial⟩)).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  intro j h14 h15 h54
  simp [h14,h15,h54]

/-- Both singleton setup and symbol reversal are deterministic. -/
theorem single_swap_deterministic : single.deterministic = true ∧ swap.deterministic = true := by decide

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportGuess
section
/-! # Exactly one native guess per actual supplemental report bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The public length has already been computed from the owned cell's actual
weighted positions and fixed gadget fields. Registers 22 and 18 are its base and length. -/
def guessSetup : Code := .block [.copy 33 18,.constant 38 1,.constant 39 0,.copy 40 22,.constant 41 0]

/-- Guess the compact report bank once, before the cell's private macro reads it. -/
def guessReports : Code := .seq guessSetup (.whileLt 41 33 guessBody)

/-- Any prescribed sequence of raw report bits has one positive native run; only
its compact external interval is written. Registers below 33 remain caller-owned. -/
theorem guessReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (bs : List Bool) (hs : (s 22).val=start)
    (hn : (s 18).val=bs.length) (hspace : start+bs.length<2^w) :
    ∃ es z, Runs pub mac guessReports s m es z (putBits m start bs) ∧
      TraceOK es bs (6*bs.length+6) ∧ (∀ j : Reg, j.val<33 → z j=s j) := by
  let a := effect false s m guessSetup
  let d : Frame := ⟨(s 32).val,bs.length,(s 34).val,(s 35).val,(s 36).val,(s 37).val⟩
  have valword (x : Word w) : x=word w x.val := Fin.ext (word_val w x.val x.isLt).symm
  have header : d.stable a.bank ∧ a.bank 41=word w 0 ∧ a.bank 40=word w start ∧ a.mem=m ∧
      TraceOK a.trace [] 5 := by
    simp [a,d,guessSetup,Code.block,effect,Frame.stable,Frame.loaded,Function.update,TraceOK,tick,
      ← hn,← hs]
    exact ⟨⟨⟨valword _,valword _,valword _,valword _,valword _,valword _⟩,rfl⟩,valword _⟩
  obtain ⟨stable,i,cur,mem,tr⟩ := header
  obtain ⟨z,⟨es,rr,hr⟩,_,_⟩ := guess_loop pub mac d bs a.bank m 0 start
    stable i cur (by simp [d]) (by change bs.length<2^w; omega) hspace
  have first := effect_runs pub mac false s m guessSetup (by decide)
  change Runs pub mac guessSetup s m a.trace a.bank a.mem at first
  rw [mem] at first
  refine ⟨_,z,first.seq rr,?_,?_⟩
  · rw [show 6*bs.length+6=5+(6*bs.length+1) by omega]
    simpa only [List.nil_append] using tr.append hr
  intro j hj
  have keeps : ∀ r : Reg, r.val<33 → guessReports.keeps r=true := by decide
  exact (first.seq rr).keepsReg (keeps j hj)

/-- Every returning path guesses exactly the bits it wrote. This includes arbitrary
machine tapes, even if a caller supplies extra choices. -/
theorem guessReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start len : ℕ) (hs : (s 22).val=start) (hn : (s 18).val=len)
    (hspace : start+len<2^w) {es z mt} (run : Runs pub mac guessReports s m es z mt) :
    ∃ bs, bs.length=len ∧ TraceOK es bs (6*len+6) ∧ mt=putBits m start bs := by
  let stream := es.flatMap TeamRAM.Event.choices ++ List.replicate len false
  have hlen : len ≤ stream.length := by simp [stream]
  let bs := stream.take len
  have hb : bs.length=len := by simp [bs,hlen]
  obtain ⟨fs,t,r,tr,_⟩ := guessReports_runs pub mac s m start bs hs (hn.trans hb.symm) (hb ▸ hspace)
  have he : es.flatMap TeamRAM.Event.choices ++ List.replicate len false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop len := by rw [tr.2.1]; exact (List.take_append_drop ..).symm
  obtain ⟨rfl,_,hm⟩ := unique_returns (c := guessReports) (by decide) run r he
  exact ⟨bs,hb,hb ▸ tr,hm⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsReplay
section
/-!
# Exact multiplicity of a fixed-length pin guess

The original native fetch semantics determines the full chronological trace from a stream
of guesses. Padding a returned stream is used only in this proof, to show that prescribed
fixed-length executions exhaust every possible successful return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w k : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w}

/-- One possible return of the preparation code, recording the whole trace and both
the actual final register bank and the actual final memory. -/
def Return (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros preparePins s m z.1 z.2.1 z.2.2}

/-- Two returns of pin preparation on compatible complete guess streams coincide, including
all accesses, words and the final bank. -/
theorem return_eq_of_stream {a b : Return pub macros s m} {u v : List Bool}
    (h : a.val.1.flatMap TeamRAM.Event.choices ++ u = b.val.1.flatMap TeamRAM.Event.choices ++ v) :
    a = b := by
  obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns (c := preparePins)
    (by decide) a.property b.property h
  exact Subtype.ext (Prod.ext he (Prod.ext hr hm))

/-- Every return of the actual native pin preparation is represented by the fixed
number of guessed bits, provided one returning execution has been constructed for
each of these bit assignments. Its effects and trace are uniquely determined. -/
noncomputable def returnEquiv (run : (Fin k → Bool) → Return pub macros s m)
    (bits : ∀ b, (run b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b) :
    (Fin k → Bool) ≃ Return pub macros s m := Equiv.ofBijective run (by
  constructor
  · intro a b he
    exact List.ofFn_injective ((bits a).symm.trans (he ▸ bits b))
  · intro z
    let stream := z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false
    have hk : k ≤ stream.length := by simp [stream]
    let b (i : Fin k) := stream[i.val]'(i.isLt.trans_le hk)
    have cut : List.ofFn b = stream.take k := by
      apply List.ext_getElem (by simp [hk])
      intro i _ _
      simp [b]
    have shared : (run b).val.1.flatMap TeamRAM.Event.choices ++ stream.drop k =
        z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false := by
      rw [bits, cut, List.take_append_drop]
    exact ⟨b, return_eq_of_stream shared⟩)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsComplete
section
/-!
# The exact fixed-length index guess in the native evaluator

Every return is counted once by its prescribed index assignment. The statement includes
zero-width indices, the other teams, the physical memory effect and the uniform runtime.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Number of real private guesses made by this team. -/
def Layout.guessWidth (L : Layout) := if L.team = 0 then L.width else 0

/-- Extend the true fixed-length assignment by zero on the unused pin positions. -/
def extendGuess {k : ℕ} (b : Fin k → Bool) (x : ℕ) : Bool := if h : x < k then b ⟨x,h⟩ else false

/-- Section 11's substituted-index choices are in bijection with all returns of the
physical native fragment. Each return has positive sign, uses precisely its bit string,
fits the stated clock, and produces the specified copy of the live and substituted pins. -/
theorem preparePins_exact {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ E : (Fin L.guessWidth → Bool) ≃ Return pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count := by
  have complete (b : Fin L.guessWidth → Bool) : ∃ z : Return pub macros s m,
      z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost z.val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ z.val.1, e.sign = .plus) ∧ Ready L L.count z.val.2.1 ∧
      z.val.2.2 = preparedMemory L (extendGuess b) m L.count := by
    obtain ⟨es,t,r,ct,bits,hr⟩ := preparePins_run L pub macros m s (extendGuess b) frame hframe
      ht hs hc hwidth fits
    refine ⟨⟨⟨es,t,_⟩,r⟩, ?_, ct, preparePins_positive r, hr, rfl⟩
    change es.flatMap TeamRAM.Event.choices = _
    rw [bits]
    apply congrArg List.ofFn
    funext i
    exact dite_eq_left i.isLt
  choose run effects using complete
  exact ⟨returnEquiv run (fun b => (effects b).1), effects⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterDispatch
section
/-! # Finite native dispatch of the owned packet layout

Register 43 names the selector, 44 carries the one-hot coordinate and 45 the
owner bit. Register 59 contains one. The generated code scans consecutive
selector numbers by increment and coordinate masks by doubling. It writes only
register 58 before the selected layout begins. Exhaustion or a nonbinary owner
reaches the rejecting opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

private def scan (key : Reg) (advance : Code) : {k : ℕ} → (Fin k → Code) → Code
  | 0, _ => .reject
  | _+1, branches => .ifEq key 58 (branches 0) (.seq advance (scan key advance (branches ∘ Fin.succ)))

private inductive Indexing where
  | selector | coordinate

private def Indexing.key : Indexing → Reg | .selector => 43 | .coordinate => 44

private def Indexing.value : Indexing → ℕ → ℕ | .selector, i => i | .coordinate, i => 2^i

private def Indexing.advance : Indexing → Code
  | .selector => .binary .add 58 58 59
  | .coordinate => .binary .add 58 58 58

private def Indexing.initial : Indexing → Word 8 | .selector => 0 | .coordinate => 1

private def Indexing.lookup {k : ℕ} (idx : Indexing) (branches : Fin k → Code) : Code :=
  .seq (.constant 58 idx.initial) (scan idx.key idx.advance branches)

private def ownerCode (branches : Bool → Code) : Code :=
  .seq (.constant 58 0) (.ifEq 45 58 (branches false) (.ifEq 45 59 (branches true) .reject))

/-- Finite length-independent layout selection on selector, coordinate, and owner. -/
def dispatch {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) : Code :=
  Indexing.selector.lookup fun k => Indexing.coordinate.lookup fun i => ownerCode (branch k i)

private abbrev mark {w : ℕ} (s : Bank w) (x : Word w) := Function.update s (58 : Reg) x

private abbrev ticks {w : ℕ} (k : ℕ) (fs : List (TeamRAM.Event w)) := List.replicate k (tick w) ++ fs

private theorem ticks_add {w : ℕ} (j k : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks j (ticks k fs) = ticks (j+k) fs := by simp only [ticks, List.replicate_add, List.append_assoc]

private theorem ticks_two {w : ℕ} (i : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks (2*(i+1)+1) fs = tick w :: tick w :: ticks (2*i+1) fs := by
  rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega]
  simp only [ticks, List.replicate_succ, List.cons_append]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem reject_false {s m es t mt} (r : Runs pub mac .reject s m es t mt) : False := by
  cases r with | atom h _ _ => cases h

private theorem ifEq_iff {x y : Reg} {a b : Code} {s m es t mt} :
    Runs pub mac (.ifEq x y a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧
      Runs pub mac (if s x = s y then a else b) s m gs t mt := by
  constructor
  · intro h
    cases h with
    | atom h _ _ => cases h
    | ifEq h => exact ⟨_, rfl, h⟩
  · rintro ⟨_,rfl,h⟩
    exact .ifEq h

private theorem seq_tick_iff {a b : Code} {s m u es t mt} (det : a.deterministic = true)
    (head : Runs pub mac a s m [tick w] u m) :
    Runs pub mac (.seq a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧ Runs pub mac b u m gs t mt := by
  constructor
  · intro h
    obtain ⟨v,mv,fs,gs,he,hf,hg⟩ := Runs.seq_iff.mp h
    obtain ⟨rfl,rfl,rfl⟩ := hf.unique_of_deterministic det head
    exact ⟨gs, he, hg⟩
  · rintro ⟨_,rfl,h⟩
    exact head.seq h

private theorem Indexing.advance_run (idx : Indexing) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (i : ℕ) :
    Runs pub mac idx.advance (mark s (word w (idx.value i))) m [tick w]
      (mark s (word w (idx.value (i+1)))) m := by
  apply Runs.localStep m (by cases idx <;> rfl)
  cases idx with
  | selector =>
    simp (config := {decide := true}) [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval,
      mark, Function.update_of_ne, one, Function.update_idem]
  | coordinate =>
    have h : 2^(i+1) = 2^i+2^i := by rw [pow_succ]; omega
    simp [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval, mark, Function.update_idem, h]

private theorem Indexing.guard_eq (idx : Indexing) (s : Bank w) (i : ℕ) :
    mark s (word w (idx.value i)) idx.key = mark s (word w (idx.value i)) 58 ↔
    s idx.key = word w (idx.value i) := by
  cases idx <;> simp (config := {decide := true}) [mark, Indexing.key, Function.update_of_ne]

private theorem Indexing.value_inj (idx : Indexing) {i j : ℕ}
    (hi : idx.value i < 2^w) (hj : idx.value j < 2^w)
    (h : word w (idx.value i) = word w (idx.value j)) : i = j := by
  have he := congrArg Fin.val h
  rw [word_val _ _ hi, word_val _ _ hj] at he
  cases idx with
  | selector => exact he
  | coordinate => exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) he

private theorem Indexing.scan_iff (idx : Indexing) (s : Bank w) (m : Memory w) (one : s 59 = 1)
    (off k : ℕ) (branch : Fin k → Code) (fit : ∀ j : Fin k, idx.value (off+j.val) < 2^w)
    {es t mt} : Runs pub mac (scan idx.key idx.advance branch) (mark s (word w (idx.value off))) m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value (off+j.val)) ∧ ∃ fs,
        es = ticks (2*j.val+1) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value (off+j.val)))) m fs t mt := by
  induction k generalizing off es with
  | zero =>
    exact ⟨fun h => (reject_false h).elim, fun ⟨j,_⟩ => j.elim0⟩
  | succ k ih =>
    have add_succ (j : Fin k) : (off+1)+j.val = off+j.succ.val := by simp only [Fin.val_succ]; omega
    have fit' (j : Fin k) : idx.value ((off+1)+j.val) < 2^w := by
      rw [add_succ]; exact fit j.succ
    have tail (gs : List (TeamRAM.Event w)) := ih (off+1) (branch ∘ Fin.succ) fit' (es := gs)
    have heq := idx.guard_eq s off
    rw [scan, ifEq_iff]
    constructor
    · rintro ⟨gs,rfl,run⟩
      by_cases he : s idx.key = word w (idx.value off)
      · rw [ite_eq_left (heq.mpr he)] at run
        exact ⟨0, by simpa using he, gs, rfl, by simpa using run⟩
      · rw [ite_eq_right (fun h => he (heq.mp h))] at run
        obtain ⟨hs,rfl,hr⟩ := (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mp run
        obtain ⟨j,hj,fs,hes,hf⟩ := (tail _).mp hr
        refine ⟨j.succ, by simpa only [add_succ] using hj, fs, ?_, ?_⟩
        · rw [Fin.val_succ, ticks_two, hes]
        · simpa only [Function.comp_apply, add_succ] using hf
    · rintro ⟨j,hj,fs,rfl,hf⟩
      cases j using Fin.cases with
      | zero =>
        have he : s idx.key = word w (idx.value off) := by simpa using hj
        refine ⟨fs, rfl, ?_⟩
        rw [ite_eq_left (heq.mpr he)]
        simpa using hf
      | succ j =>
        have he : s idx.key ≠ word w (idx.value off) := by
          intro h0
          have hv := idx.value_inj (i := off+0) (j := off+j.succ.val) (fit 0) (fit j.succ) (h0.symm.trans hj)
          simp at hv
        refine ⟨tick w :: ticks (2*j.val+1) fs, ticks_two j.val fs, ?_⟩
        rw [ite_eq_right (fun h => he (heq.mp h))]
        apply (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mpr
        refine ⟨_,rfl,(tail _).mpr ⟨j, ?_, fs, rfl, ?_⟩⟩
        · simpa only [add_succ] using hj
        · simpa only [Function.comp_apply, add_succ] using hf

private theorem Indexing.lookup_iff (idx : Indexing) {k : ℕ} (branch : Fin k → Code)
    (s : Bank w) (m : Memory w) (one : s 59 = 1) (fit : ∀ j : Fin k, idx.value j.val < 2^w)
    {es t mt} : Runs pub mac (idx.lookup branch) s m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value j.val) ∧ ∃ fs,
        es = ticks (2*j.val+2) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value j.val))) m fs t mt := by
  have init : Runs pub mac (.constant 58 idx.initial) s m [tick w] (mark s (word w (idx.value 0))) m :=
    Runs.localStep m rfl (by cases idx <;> rfl)
  have tail (gs : List (TeamRAM.Event w)) :=
    idx.scan_iff (pub := pub) (mac := mac) s m one 0 k branch (by simpa using fit) (es := gs) (t := t) (mt := mt)
  simp only [Nat.zero_add] at tail
  rw [lookup, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,h⟩
    obtain ⟨j,hj,fs,rfl,hf⟩ := (tail gs).mp h
    exact ⟨j,hj,fs,rfl,hf⟩
  · rintro ⟨j,hj,fs,rfl,hf⟩
    exact ⟨_, rfl, (tail _).mpr ⟨j,hj,fs,rfl,hf⟩⟩

private theorem owner_iff (branch : Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (hne : (1 : Word w) ≠ 0) {es t mt} :
    Runs pub mac (ownerCode branch) s m es t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧ ∃ fs,
      es = ticks (2+b.toNat) fs ∧ Runs pub mac (branch b) (mark s 0) m fs t mt := by
  have init : Runs pub mac (.constant 58 0) s m [tick w] (mark s 0) m := Runs.localStep m rfl rfl
  have h0 : mark s 0 45 = mark s 0 58 ↔ s 45 = 0 := by simp (config := {decide := true}) [mark,Function.update]
  have h1 : mark s 0 45 = mark s 0 59 ↔ s 45 = 1 := by simp (config := {decide := true}) [mark,Function.update,one]
  rw [ownerCode, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,r⟩
    obtain ⟨hs,rfl,guard⟩ := ifEq_iff.mp r
    by_cases hz : s 45 = 0
    · rw [ite_eq_left (h0.mpr hz)] at guard
      exact ⟨false,hz,hs,rfl,guard⟩
    · rw [ite_eq_right (fun h => hz (h0.mp h))] at guard
      obtain ⟨fs,rfl,test⟩ := ifEq_iff.mp guard
      by_cases hu : s 45 = 1
      · rw [ite_eq_left (h1.mpr hu)] at test
        exact ⟨true,hu,fs,rfl,test⟩
      · rw [ite_eq_right (fun h => hu (h1.mp h))] at test
        exact (reject_false test).elim
  · rintro ⟨b,hb,fs,rfl,hf⟩
    cases b with
    | false =>
      refine ⟨_, rfl, ifEq_iff.mpr ⟨fs,rfl,?_⟩⟩
      rwa [ite_eq_left (h0.mpr hb)]
    | true =>
      have hu : s 45 = 1 := hb
      have hz : s 45 ≠ 0 := hu.symm ▸ hne
      refine ⟨_,rfl,ifEq_iff.mpr ⟨_,rfl,?_⟩⟩
      rw [ite_eq_right (fun h => hz (h0.mp h))]
      refine ifEq_iff.mpr ⟨fs,rfl,?_⟩
      rwa [ite_eq_left (h1.mpr hu)]

/-- Exact number of ordinary positive ticks before the branch, including all
failed candidates and the valid owner test. -/
def dispatchTicks {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) : ℕ :=
  2*k.val + 2*i.val + 6 + owner.toNat

/-- Linear dispatch cost in the two finite table dimensions. -/
theorem dispatchTicks_le {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) :
    dispatchTicks k i owner ≤ 2*(count+a)+3 := by
  have hk := k.isLt
  have hi := i.isLt
  have hb := owner.toNat_le
  unfold dispatchTicks
  omega

/-- Complete forward and inverse execution of the dispatcher. The prefix is
probe-free and contains no choices. At the branch entry register 58 contains
zero, all other registers retain their values, and the memory is unchanged. -/
theorem dispatch_iff {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (fit : max count (2^a) < 2^w) {es t mt} :
    Runs pub mac (dispatch branch) s m es t mt ↔ ∃ k : Fin count, ∃ i : Fin a, ∃ owner : Bool,
      s 43 = word w k.val ∧ s 44 = word w (2^i.val) ∧ s 45 = wordBit w owner ∧
      ∃ fs, es = List.replicate (dispatchTicks k i owner) (tick w) ++ fs ∧
        Runs pub mac (branch k i owner) (Function.update s (58 : Reg) 0) m fs t mt := by
  let byCoord (k : Fin count) := Indexing.coordinate.lookup fun i => ownerCode (branch k i)
  let bankK (k : Fin count) := mark s (word w k.val)
  let bankI (i : Fin a) := mark s (word w (2^i.val))
  have fitsK (k : Fin count) : Indexing.selector.value k.val < 2^w :=
    k.isLt.trans ((le_max_left ..).trans_lt fit)
  have fitsI (i : Fin a) : Indexing.coordinate.value i.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have keyLookup := Indexing.selector.lookup_iff (pub := pub) (mac := mac) byCoord s m one fitsK (es := es) (t := t) (mt := mt)
  change Runs pub mac (Indexing.selector.lookup byCoord) s m es t mt ↔ _
  rw [keyLookup]
  have coords (k : Fin count) (gs : List (TeamRAM.Event w)) :
      Runs pub mac (byCoord k) (bankK k) m gs t mt ↔
      ∃ i : Fin a, s 44 = word w (2^i.val) ∧ ∃ hs, gs = ticks (2*i.val+2) hs ∧
        Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt := by
    simpa (config := {decide := true}) only [Indexing.key, Indexing.value, byCoord, bankK, bankI,
      mark, Function.update_of_ne (show (44 : Reg) ≠ 58 by decide), Function.update_idem] using
      (Indexing.coordinate.lookup_iff (fun i => ownerCode (branch k i)) (bankK k) m
        (by simpa (config := {decide := true}) [bankK, mark, Function.update] using one) fitsI (es := gs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have hne : (1 : Word w) ≠ 0 := by
    have hfit : 1 < 2^w := (Nat.one_le_pow a 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
    intro he
    have hz : (word w 1).val = (word w 0).val := congrArg Fin.val he
    rw [word_val _ _ hfit, word_val _ _ (by omega)] at hz
    contradiction
  have owns (k : Fin count) (i : Fin a) (hs : List (TeamRAM.Event w)) :
      Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧
      ∃ fs, hs = ticks (2+b.toNat) fs ∧ Runs pub mac (branch k i b) (mark s 0) m fs t mt := by
    simpa only [bankI, mark, Function.update_of_ne (show (45 : Reg) ≠ 58 by decide), Function.update_idem] using
      (owner_iff (branch k i) (bankI i) m (by simpa (config := {decide := true}) [bankI, mark, Function.update] using one)
        hne (es := hs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have clock (k : Fin count) (i : Fin a) (b : Bool) (fs : List (TeamRAM.Event w)) :
      ticks (2*k.val+2) (ticks (2*i.val+2) (ticks (2+b.toNat) fs)) = ticks (dispatchTicks k i b) fs := by
    rw [ticks_add, ticks_add, dispatchTicks]
    congr 1
    omega
  constructor
  · rintro ⟨k,hk,gs,rfl,hr⟩
    obtain ⟨i,hi,hs,rfl,hc⟩ := (coords k gs).mp hr
    obtain ⟨b,hb,fs,rfl,hf⟩ := (owns k i hs).mp hc
    exact ⟨k,i,b,hk,hi,hb,fs,clock k i b fs,hf⟩
  · rintro ⟨k,i,b,hk,hi,hb,fs,rfl,hf⟩
    refine ⟨k,hk,_,(clock k i b fs).symm,(coords k _).mpr ⟨i,hi,_,rfl,(owns k i _).mpr ⟨b,hb,fs,rfl,hf⟩⟩⟩

/-- Native layout branches give a fully native dispatch table, even when the number of
selectors and coordinates is a symbolic parameter. -/
theorem dispatch_nativeOnly {count a : ℕ} (branch : Fin count → Fin a → Bool → Code)
    (native : ∀ k i owner, (branch k i owner).nativeOnly = true) : (dispatch branch).nativeOnly = true := by
  have scanNative (key : Reg) (step : Code) (hs : step.nativeOnly = true) (l : ℕ) (f : Fin l → Code)
      (hf : ∀ i, (f i).nativeOnly = true) : (scan key step f).nativeOnly = true := by
    induction l with
    | zero => rfl
    | succ l ih =>
      simp only [scan,Code.nativeOnly,hf,hs,Bool.true_and]
      exact ih _ (fun j => hf j.succ)
  have lookup (idx : Indexing) {l : ℕ} (f : Fin l → Code) (hf : ∀ i, (f i).nativeOnly = true) :
      (idx.lookup f).nativeOnly = true := by
    simp only [Indexing.lookup,Code.nativeOnly,Bool.true_and]
    exact scanNative _ _ (by cases idx <;> rfl) _ f hf
  apply lookup
  intro k
  apply lookup
  intro i
  simp [ownerCode,Code.nativeOnly,native]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterImage
section
/-! # Exact image of a packet scatter with its two routed input streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- The actual expected bit and the way it reaches its packet slot. -/
inductive Position
  | selector (bit : Bool) | crossing (bit : Bool) | localBit (bit : Bool) | unused

/-- Routed bits carry no local choice. -/
def Position.digit : Position → Digit
  | .selector _ => .selector | .crossing _ => .crossing | .localBit b => .privateBit b | .unused => .unused

/-- Unused reservations have no specified value and retain their incoming word. -/
def Position.value : Position → Option Bool
  | .selector b | .crossing b | .localBit b => some b | .unused => none

/-- The two routed read cursors and the consecutive destination cursor. -/
structure Cursor where
  /-- Address of the next common selector bit. -/
  selector : ℕ
  /-- Address of the next crossing bit after the selector prefix. -/
  crossing : ℕ
  /-- Address of the next reserved word in this packet or singleton block. -/
  dest : ℕ

/-- Each source advances exactly on positions supplied by its corresponding stream. -/
def Cursor.next (c : Cursor) (p : Position) : Cursor :=
  ⟨match p with | .selector _ => c.selector+1 | _ => c.selector,
   match p with | .crossing _ => c.crossing+1 | _ => c.crossing, c.dest+1⟩

/-- The entry ABI of the per-digit scatter. -/
def Cursor.loaded {w : ℕ} (c : Cursor) (s : Bank w) : Prop :=
  s 36 = word w c.selector ∧ s 37 = word w c.crossing ∧ s 38 = word w c.dest ∧ s 59 = 1

/-- Resident, addressable source and a separated packet-bank destination. -/
def Position.ready {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (m : Memory w) : Prop :=
  c.dest ∉ src ∧ c.dest < 2^w ∧ match p with
    | .selector b => c.selector ∈ src ∧ c.selector < 2^w ∧ m c.selector = wordBit w b
    | .crossing b => c.crossing ∈ src ∧ c.crossing < 2^w ∧ m c.crossing = wordBit w b
    | _ => True

/-- The write at a single reserved packet position. -/
def Position.write {w : ℕ} (p : Position) (dst : ℕ) (m : Memory w) : Memory w :=
  match p.value with | some b => Function.update m dst (wordBit w b) | none => m

private theorem ready_congr {w : ℕ} {src : Set ℕ} {c : Cursor} {p : Position} {m m' : Memory w}
    (h : ∀ x ∈ src, m' x = m x) (hp : p.ready src c m) : p.ready src c m' := by
  cases p with
  | selector b | crossing b =>
    obtain ⟨d,e,f,g,i⟩ := hp
    exact ⟨d,e,f,g,(h _ f).trans i⟩
  | localBit _ | unused => exact hp

private theorem writes_outside {w : ℕ} (p : Position) (m : Memory w) {dst x : ℕ} (h : x ≠ dst) :
    p.write dst m x = m x := by
  cases p <;> simp [Position.write,Position.value,Function.update_of_ne h]

/-- Exact word, cursor and register effects of one instruction group. -/
theorem digit_image {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (s : Bank w) (m : Memory w)
    (hc : c.loaded s) (hp : p.ready src c m) :
    let e := p.digit.step s m
    (c.next p).loaded e.bank ∧ e.mem = p.write c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  obtain ⟨h36,h37,h38,h59⟩ := hc
  obtain ⟨_,hd,hr⟩ := hp
  have succWord (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  cases p with
  | selector b | crossing b =>
    obtain ⟨_,ha,hb⟩ := hr
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,
      BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd,
      word_val _ _ ha,hb]
    intro j h36' h37' h38' h60'
    simp [h36',h37',h38',h60']
  | localBit b =>
    cases b <;>
      simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,writeLocal,
        Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,wordBit,
        BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd] <;>
      intro j h36' h37' h38' h60' <;> simp [h38',h60']
  | unused =>
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,effect,
      Cursor.next,Cursor.loaded,Position.write,Position.value,BinaryOp.eval,Function.update,
      h36,h37,h38,h59,succWord,-word_add]
    intro j h36' h37' h38' h60'
    simp [h38']

/-- Prescribed routed words and separation for every position in chronological order. -/
def Prepared {w : ℕ} (src : Set ℕ) : List Position → Cursor → Memory w → Prop
  | [],_,_ => True
  | p::ps,c,m => p.ready src c m ∧ Prepared src ps (c.next p) m

/-- A prepared scatter depends only on the contents of its routed source addresses. -/
theorem prepared_congr {w : ℕ} {src : Set ℕ} (ps : List Position) (c : Cursor)
    (m m' : Memory w) (h : ∀ x ∈ src, m' x = m x) (hp : Prepared src ps c m) : Prepared src ps c m' := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih => exact ⟨ready_congr h hp.1, ih _ hp.2⟩

/-- Mathematical writes to the destination bank in native order. -/
def image {w : ℕ} : List Position → ℕ → Memory w → Memory w
  | [],_,m => m
  | p::ps,dst,m => image ps (dst+1) (p.write dst m)

/-- Final routed cursor values after the listed positions. -/
def advance : List Position → Cursor → Cursor
  | [],c => c
  | p::ps,c => advance ps (c.next p)

/-- The entire returned packet bank is the mathematical image; all scratch-free registers
retain their values for the surrounding owned-row scan. -/
theorem result_image {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (s : Bank w)
    (m : Memory w) (hc : c.loaded s) (hp : Prepared src ps c m) :
    let e := result (ps.map Position.digit) s m
    (advance ps c).loaded e.bank ∧ e.mem = image ps c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  induction ps generalizing c s m with
  | nil => exact ⟨hc,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨hc',hm,hr⟩ := digit_image p src c s m hc hp.1
    have same (x : ℕ) (hx : x ∈ src) : (p.digit.step s m).mem x = m x := by
      rw [hm]
      exact writes_outside p m (by intro h; exact hp.1.1 (h ▸ hx))
    obtain ⟨endc,endm,endr⟩ := ih _ _ _ hc' (prepared_congr ps _ _ _ same hp.2)
    exact ⟨endc,by simpa only [List.map_cons,result,image,Cursor.next,hm] using endm,
      fun j hj => (endr j hj).trans (hr j hj)⟩

/-- An address outside the packet reservation retains its original contents. -/
theorem image_outside {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) {a : ℕ}
    (ha : a < dst ∨ dst+ps.length ≤ a) : image ps dst m a = m a := by
  induction ps generalizing dst m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons] at ha
    exact (ih (dst+1) _ (by omega)).trans (writes_outside p m (by omega))

/-- The image of a prepared scatter leaves every word of the routed source region in place. -/
theorem Prepared.image_source {w : ℕ} {src : Set ℕ} {ps : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) {a : ℕ} (ha : a ∈ src) : image ps c.dest m a = m a := by
  induction ps generalizing c m with
  | nil => rfl
  | cons p ps ih =>
    have kept (j : ℕ) (hj : j ∈ src) : p.write c.dest m j = m j :=
      writes_outside p m (by intro eqn; exact hp.1.1 (eqn ▸ hj))
    have ready := prepared_congr ps (c.next p) m (p.write c.dest m) kept hp.2
    exact (ih (c := c.next p) ready).trans (kept a ha)

/-- Split a single prepared sequence at its prefix, taking the actual prefix writes and cursor
advances into account in the preparation of the remaining positions. -/
theorem Prepared.split {w : ℕ} {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src (ps ++ qs) c m) :
    Prepared src ps c m ∧ Prepared src qs (advance ps c) (image ps c.dest m) := by
  have orig : Prepared src ps c m ∧ Prepared src qs (advance ps c) m := by
    induction ps generalizing c with
    | nil => exact ⟨trivial,hp⟩
    | cons p ps ih =>
      obtain ⟨pre,tail⟩ := ih (c := c.next p) hp.2
      exact ⟨⟨hp.1,pre⟩,tail⟩
  exact ⟨orig.1,prepared_congr qs _ _ _ (fun _ ha => orig.1.image_source ha) orig.2⟩

/-- Every used slot contains its prescribed bit at its native word address. -/
theorem image_at {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    {b : Bool} (hb : ps[k].value = some b) : image ps dst m (dst+k.val) = wordBit w b := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k hb
    · intro h
      have e : p.value = some b := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
      simp
    · intro h
      have e := ih (dst+1) (p.write dst m) j h
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using e

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingletonLoop
section
/-! # Native singleton scatter over a runtime-sized interval

The loop issues one shared word copy or one binary local choice per physical
bit. Its output memory agrees with the per-position scatter model even though
the instruction table is independent of the length in the register.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Actual guard and ordinary instruction events of the counted native scatter. -/
def walkTrace : List Digit → Bank w → Memory w → List (TeamRAM.Event w)
  | [],_,_ => [tick w]
  | d::ds,r,m => tick w :: ((d.step r m).trace ++ walkTrace ds (d.step r m).bank (d.step r m).mem)

private theorem step_cursors (d : Digit) (r : Bank w) (m : Memory w) (one : r 59 = 1) :
    let t := (d.step r m).bank
    t 59 = 1 ∧ t 57 = r 57 ∧ t 38 = r 38 + 1 := by
  cases d with
  | privateBit b =>
    cases b <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one]
  | _ =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one]

/-- At the physical cursor and end sentinel, all returning runs are precisely the
listed realizations of the fixed bit source, in the original wire order. -/
theorem walk_iff (mode : Mode) (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac (.whileLt 38 57 mode.code) r m es t mt ↔
      ∃ ds, ds.map Digit.mode = List.replicate len mode ∧
        es = walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  induction len generalizing start r m es t mt with
  | zero =>
    have ends : r 38 = r 57 := by simp [stop,cur]
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone => exact ⟨[],rfl,rfl,rfl,rfl⟩
      | whileStep h _ _ => exact False.elim (h.ne ends)
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      have eq : ds = [] := by simpa using hd
      subst ds
      exact .whileDone (by rw [ends]; exact lt_irrefl _)
  | succ len ih =>
    have guard : r 38 < r 57 := by
      change (r 38).val < (r 57).val
      rw [cur,stop,word_val _ _ (by omega),word_val _ _ fits]
      omega
    have succInput (d : Digit) :
        let next := (d.step r m).bank
        next 59 = 1 ∧ next 38 = word w (start+1) ∧ next 57 = word w (start+1+len) := by
      obtain ⟨o,e,v⟩ := step_cursors d r m one
      exact ⟨o,by rw [v,cur,word_add,word_one],by rw [e,stop]; congr 1; omega⟩
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone hg => contradiction
      | whileStep _ first tail =>
        obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv first
        obtain ⟨o,c,e⟩ := succInput d
        obtain ⟨ds,hds,rfl,rfl,rfl⟩ := (ih (start+1) _ _ o c e (by omega)).mp tail
        exact ⟨d::ds,by simp [hd,hds,List.replicate_succ],rfl,rfl,rfl⟩
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      cases ds with
      | nil => simp [List.replicate_succ] at hd
      | cons d ds =>
        obtain ⟨hm,hds⟩ := List.cons.inj (show d.mode::ds.map Digit.mode = mode::List.replicate len mode by
          simpa [List.replicate_succ] using hd)
        obtain ⟨o,c,e⟩ := succInput d
        exact .whileStep guard (hm ▸ step_run _ _ d r m)
          ((ih (start+1) _ _ o c e (by omega)).mpr ⟨ds,hds,rfl,rfl,rfl⟩)

/-- The only choices are local singleton bits, each made at a positive-sign step. -/
theorem walk_cost (ds : List Digit) (r : Bank w) (m : Memory w) :
    let es := walkTrace ds r m
    TraceOK es (ds.flatMap Digit.choices) es.length ∧ traceCost es ≤ 5*ds.length+1 := by
  induction ds generalizing r m with
  | nil => simp [walkTrace,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨step,hs,hcost⟩ := d.trace_spec r m
    obtain ⟨rest,hr⟩ := ih (d.step r m).bank (d.step r m).mem
    refine ⟨by simpa [walkTrace] using (step.append rest).cons_tick,?_⟩
    change 1+traceCost ((d.step r m).trace++_) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_cons]
    change 1+(traceCost (d.step r m).trace+traceCost (walkTrace ds _ _)) ≤ _
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawFrame
section
/-! # Write confinement for arbitrary routed machine words

The byte ISA copies the raw source word, whatever its value. Every position
advances the destination by exactly one word, and no store can modify an
address outside the consecutive destination rectangle. This fact applies to
returning malformed declarations before decoding their crossing payload.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ}

private theorem raw_step (d : Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base < 2^w) :
    let e := d.step r m
    e.bank 38 = word w (base+1) ∧ (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x ≠ base → e.mem x = m x) ∧ (d.mode ≠ .selector → e.bank 36 = r 36) := by
  have inc : word w base+1 = word w (base+1) := (word_add w base 1).symm
  cases d with
  | privateBit bit =>
    cases bit <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room] <;>
      constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim)
  | selector | crossing | unused =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one,address,inc,-word_add,word_val _ _ room]
    first | (constructor <;> first | (intro j h36 h37 h38 h60; simp_all) | (intro x hx eqn; exact (hx eqn).elim))
            | (intro j h36 h37 h38 h60; simp_all)

/-- Exact destination and memory confinement of any realized native digit sequence.
Only selector digits can move the selector cursor. No premise constrains the
crossing cursor, the copied words, or the values of private choices. -/
theorem result_frame (ds : List Digit) (r : Bank w) (m : Memory w) (base : ℕ)
    (one : r 59 = 1) (address : r 38 = word w base) (room : base+ds.length ≤ 2^w) :
    let e := result ds r m
    e.bank 38 = word w (base+ds.length) ∧
      (∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = r j) ∧
      (∀ x, x < base ∨ base+ds.length ≤ x → e.mem x = m x) ∧
      (Mode.selector ∉ ds.map Digit.mode → e.bank 36 = r 36) := by
  induction ds generalizing base r m with
  | nil => exact ⟨address,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  | cons d ds ih =>
    simp only [List.length_cons] at room ⊢
    obtain ⟨ptr,keep,away,sel⟩ := raw_step d r m base one address (by omega)
    obtain ⟨ptr',keep',away',sel'⟩ := ih (d.step r m).bank (d.step r m).mem (base+1)
      ((keep 59 (by decide)).trans one) ptr (by omega)
    refine ⟨by simpa only [result,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using ptr',
      fun j hj => (keep' j hj).trans (keep j hj),fun j hj => (away' j (by omega)).trans (away j (by omega)),?_⟩
    intro no
    simp only [List.map_cons,List.mem_cons,not_or] at no
    exact (sel' no.2).trans (sel (Ne.symm no.1))

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMRecords
section
/-!
# Sparse subtotal records emitted for a private cell

One native record is needed per weighted unary occurrence and per fixed gadget position.
The private cell's own checker accounts for every scalar occurrence, including zero entries,
before reporting the counts of the fixed positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open Diagonal.CellEntries DiagonalTallyScatter

variable {h u : ℕ}

/-- Emit each unary occurrence's two public words, including a zero increment for
a false use bit. Ordinary tests and private scalar reads emit no unary record. -/
def unaryRecord : Leaf (Fin h) (Fin u) → Option (ℕ × ℕ)
  | .power i j b => some (i.val, if b then 2^j else 0)
  | _ => none

/-- A private cell reports the total number of selections of each fixed gadget entry. -/
def gadgetRecords (h : ℕ) (counts : Fin u → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun g => (h+g.val, counts g)

/-- Actual sparse stream for a cell with a private assignment and checked counts. -/
noncomputable def cellRecords (ls : List (Leaf (Fin h) (Fin u))) : List (ℕ × ℕ) :=
  ls.filterMap unaryRecord ++ gadgetRecords h (scalarCounts ls)

private theorem increment_append (base a : ℕ) (xs ys : List (ℕ × ℕ)) :
    incrementAt base a (xs++ys) = incrementAt base a xs + incrementAt base a ys := by
  induction xs with
  | nil => simp [incrementAt]
  | cons x xs ih => simp [incrementAt,ih,Nat.add_assoc]

private theorem increment_gadget (base a offset : ℕ) (c : Fin u → ℕ) :
    incrementAt base a (gadgetRecords offset c) =
      ∑ g, if base+(offset+g.val) = a then c g else 0 := by
  induction u generalizing offset with
  | zero => simp [gadgetRecords,incrementAt]
  | succ u ih =>
    rw [Fin.sum_univ_succ]
    unfold gadgetRecords
    rw [List.ofFn_succ,incrementAt]
    have htail :
        (List.ofFn (fun g : Fin u => (offset+(g.succ).val,c g.succ))) =
          gadgetRecords (offset+1) (fun g => c g.succ) := by
      simp [gadgetRecords,Fin.val_succ,Nat.add_comm,Nat.add_left_comm]
    rw [htail,ih]
    simp [Fin.val_succ,Nat.add_comm,Nat.add_left_comm]

private theorem increment_unary (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (i : Fin h) :
    incrementAt base (base+i.val) (ls.filterMap unaryRecord) = powerCounts ls i := by
  classical
  induction ls with
  | nil => simp [incrementAt,powerCounts]
  | cons l ls ih =>
    cases l with
    | check b | scalar b =>
      simpa [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent] using ih
    | power p j b =>
      cases b <;> by_cases he : p = i <;>
        simp_all [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent,
          Finsupp.single_apply,incrementAt,Fin.ext_iff]

private theorem increment_unary_outside (ls : List (Leaf (Fin h) (Fin u))) (base a : ℕ) (ha : h ≤ a) :
    incrementAt base (base+a) (ls.filterMap unaryRecord) = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | check b | scalar b => simpa [List.filterMap_cons,unaryRecord] using ih
    | power p j b =>
      have he : p.val ≠ a := by omega
      simp [unaryRecord,incrementAt,he,ih]

/-- The external sparse update accumulates precisely the private assignment's
selected binary powers for this parameter. -/
theorem cellRecords_parameter (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (p : Fin h) :
    incrementAt base (base+p.val) (cellRecords ls) = powerCounts ls p := by
  classical
  rw [cellRecords,increment_append,increment_unary,increment_gadget]
  have hz (g : Fin u) : h+g.val ≠ p.val := by omega
  simp [hz]

/-- The external update adds the private checker's count for a particular table
position, regardless of the scalar stored in that position. -/
theorem cellRecords_gadget (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (g : Fin u) :
    incrementAt base (base+(h+g.val)) (cellRecords ls) = scalarCounts ls g := by
  classical
  rw [cellRecords,increment_append,increment_unary_outside ls base _ (by omega),zero_add,
    increment_gadget]
  simp [← Fin.ext_iff]

/-- Reading a cell's summaries requires one external update per weighted occurrence
and one per fixed gadget position. -/
theorem cellRecords_length (ls : List (Leaf (Fin h) (Fin u))) :
    (cellRecords ls).length = (ls.filterMap unaryRecord).length+u := by
  simp [cellRecords,gadgetRecords]

/-- Several cells with the same owner contribute additively even when their
record coordinates coincide. -/
theorem increment_flatMap {α : Type*} (base a : ℕ) (xs : List α) (records : α → List (ℕ × ℕ)) :
    incrementAt base a (xs.flatMap records) =
      (xs.map fun x => incrementAt base a (records x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [increment_append,ih]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBits
section
/-! # Native little-endian packing of broadcast subtotal bits

Registers 50 through 53 contain the first bit address, word count, bits per
word, and first destination address. Register 63 contains one. The fragment
consumes consecutive one-word bits, advances both cursors, and verifies the
encoding and machine width on the actual instruction path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Consume one Boolean digit and advance its address, power of two, and position. -/
def digitUpdate : Code := .block [.binary .mul 60 59 57, .binary .add 56 56 60,
  .binary .add 57 57 57, .binary .add 50 50 63, .binary .add 55 55 63]

/-- Read and reject a nonbinary digit before arithmetic uses it. -/
def bitBody : Code := .seq (.load 59 50) (.ifLt 63 59 .reject digitUpdate)

/-- Start a subtotal with zero bits, accumulator zero, and place value one. -/
def startWord : Code := .block [.constant 55 0, .constant 56 0, .copy 57 63]

/-- Store the packed word and advance the destination and completed-word counter. -/
def finishWord : Code := .block [.store 53 56, .binary .add 53 53 63, .binary .add 54 54 63]

/-- Pack one word from its low bit upwards. -/
def wordBody : Code := .seq startWord (.seq (.whileLt 55 52 bitBody) finishWord)

/-- For positive width test the highest requested place value. Shifting beyond the
physical word width gives zero, which rejects. Zero requested bits always fit. -/
def widthGuard : Code := .seq (.constant 60 0) (.ifEq 52 60 .nop
  (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
    (.ifEq 61 60 .reject .nop))))

/-- Validate the width and pack every claimed subtotal. -/
def pack : Code := .seq widthGuard (.seq (.constant 54 0) (.whileLt 54 51 wordBody))

/-- Bits laid out consecutively in the physical input memory, one full word each. -/
def BitsAt {w : ℕ} (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b :: bs => (m p).val = b.toNat ∧ BitsAt m (p+1) bs

/-- Register bank agreement outside a finite list of destinations. -/
def Preserves {w : ℕ} (d : List Reg) (s t : Bank w) : Prop := ∀ i ∉ d, t i = s i

/-- Word registers touched by the digit loop. -/
def digitScratch : List Reg := [50,55,56,57,59,60]

/-- Word registers touched by the complete packing fragment. -/
def scratch : List Reg := [50,53,54,55,56,57,59,60,61]

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBitsWidth
section
/-! # Native validation of the bit width for a tally broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- Width zero takes the short branch. Positive width performs a highest-bit test. -/
def widthTicks (width : ℕ) := if width = 0 then 3 else 6

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyBitsLoop
section
/-! # Packing every claimed subtotal at its allocated physical destination -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The input buffer is a list of consecutive little-endian words. -/
def WordsAt (m : Memory w) : ℕ → List (List Bool) → Prop
  | _, [] => True
  | p, b::bs => BitsAt m p b ∧ WordsAt m (p+b.length) bs

/-- Write the decoded words at successive destination addresses. -/
def outputMemory : Memory w → ℕ → List (List Bool) → Memory w
  | m, _, [] => m
  | m, d, b::bs => outputMemory (Function.update m d (word w (value b))) (d+1) bs

private theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI
end
