-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0239
import OAI.Fused.B0222
import OAI.Fused.B0233x2
import OAI.Fused.B0236x3
import OAI.Fused.B0232
import OAI.Fused.B0061x1
import OAI.Fused.B0238
import OAI.Fused.B0240
import OAI.Fused.B0223

-- SOURCE OAI.Computability.BorderVNP.RoutingISACellBankProof
section
/-! # Execution proof for the physical cell receiving directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

private theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros setup s m setup.slots (fun z ↦ l.Ready z 0 ∧ z.mem = readings m) := by
  obtain ⟨cells,groups,labels,owners,dest,powers,header,controls,axis,place,start,stride⟩ := fields
  have next : l.controls+9+1 = l.controls+10 := by omega
  have fr := fit.frameRoom
  have hw : w ≠ 0 := by rintro rfl; simp at fr
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ _ _ (by rw [frame]; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    simp (config := {decide:=true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
      addressOp,requireLt,Layout.Ready,NatState.ofWords,frame,cells,groups,labels,owners,dest,
      powers,header,controls,axis,place,start,stride,next,fit.positive,fit.divisor]
  · have cr := fit.controlRoom
    have hh := fit.headerRoom
    have pow := fit.powerRoom
    simp (disch := decide) [setup,Code.block,Code.fixedSafe,readFrame_fixedEval,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,requireLt,fs,
      NatState.ofWords,frame,cells,groups,labels,owners,dest,powers,header,controls,
      axis,place,start,stride,next,fit.positive,fit.divisor]
    omega

private theorem step_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (fit : l.Fits w) {i : ℕ} (hi : i < l.cells)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m) i)
    (memory : readings m = l.written orig i) :
    BoundedRun pub macros step s m step.slots
      (fun z ↦ l.Ready z (i+1) ∧ z.mem = l.written orig (i+1)) := by
  let z := NatState.ofWords s m
  change z.mem = l.written orig i at memory
  change l.Ready z i at ready
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := ready
  have g : l.group orig i < l.groups := Nat.mod_lt _ fit.positive
  have oldL : z.mem (l.labels+i) = orig (l.labels+i) := by
    rw [memory]
    apply l.written_outside
    obtain h | h := fit.labelsOff <;> omega
  have oldO : z.mem (l.owners+l.group orig i) = l.owner orig i := by
    rw [memory,Layout.owner]
    apply l.written_outside
    obtain h | h := fit.ownersOff <;> omega
  have gExpr : (orig (l.labels+i)/l.place)%l.groups = l.group orig i := rfl
  have imul : i*2 = 2*i := Nat.mul_comm ..
  have lab := fit.labelRoom
  have own := fit.ownerRoom
  have tab := fit.tableRoom
  have bank := fit.bankRoom
  have prod := Nat.mul_le_mul_right l.stride hi.le
  apply (step.runFixed pub macros s m ?_).mono le_rfl
  · rintro u rfl
    change l.Ready (step.fixedEval _ z) (i+1) ∧ (step.fixedEval _ z).mem = l.written orig (i+1)
    simp (config := {decide:=true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      Layout.Ready,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,oldO,imul]
    rw [memory,Layout.written]
    rfl
  · change step.fixedSafe w (readings pub) z
    simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,imul,
      fit.divisor,fit.positive]
    omega

/-- The actual native code visits each cell once and installs its chosen owner
and bank address. The exact memory image includes preservation of every word
outside the two-word-per-cell table. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros install s m (setup.slots+l.cells*15+1)
      (fun z ↦ z.mem = l.written (readings m) l.cells) := by
  let I (i : ℕ) (z : NatState) := l.Ready z i ∧ z.mem = l.written (readings m) i
  have first := setup_run pub macros l s m frame fields fit
  have tail (t : Bank w) (mt : Memory w) (h : l.Ready (.ofWords t mt) 0 ∧ readings mt = readings m) :=
    run_counted_loop pub macros 11 3 step l.cells step.slots I
      (fun _ _ hz ↦ ⟨hz.1.2.2.2.2.2.2.2.2.2.2.2,hz.1.2.2.2.1⟩)
      (fun i hi u mu hu ↦ step_run pub macros l (readings m) fit hi u mu hu.1 hu.2)
      0 (Nat.zero_le _) t mt h
  exact (first.seq tail).mono (by change _ + ((l.cells-0)*15+1) ≤ _; omega) (fun _ h ↦ h.2)

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAdviceProof
section
/-! # Exact memory image of the literal advice copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The address directory for one bit of advice in each of the first processors. -/
structure AdviceLayout where
  /-- Offset from the start of each source processor's literal. -/
  offset : ℕ
  /-- Number of actual copied words. -/
  count : ℕ
  /-- Start of the consecutive output array. -/
  dst : ℕ

/-- The three directory entries are loaded from the original shared-memory frame. -/
def AdviceLayout.At (a : AdviceLayout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 26 = a.offset ∧ frameField pub mem 27 = a.count ∧ frameField pub mem 28 = a.dst

/-- Address of the advice bit in the literal field of the specified processor. -/
def AdviceLayout.src (a : AdviceLayout) (f : BroadcastFrame) (i : ℕ) := i*f.stride+a.offset

/-- The physical source and destination intervals are addressable and disjoint. -/
structure AdviceLayout.Fits (a : AdviceLayout) (f : BroadcastFrame) (w base : ℕ) : Prop where
  /-- The source offset belongs to the first literal, before the exterior bits. -/
  literal : a.offset < f.literal
  /-- There is an initialized processor segment for every requested advice bit. -/
  count : a.count ≤ f.processors
  /-- Every destination word fits. -/
  dest : a.dst + a.count ≤ 2^w
  /-- Stores cannot overwrite any part of an initialized processor tape. -/
  sourceDisjoint : ∀ x < f.processors*f.stride, ¬ (a.dst ≤ x ∧ x-a.dst < a.count)
  /-- Stores cannot overwrite any of the 31 boot-frame fields. -/
  frameDisjoint : ∀ j < 31, ¬ (a.dst ≤ base+j ∧ base+j-a.dst < a.count)

/-- The array after processing the first `n` source processors. -/
def AdviceLayout.copied (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (n x : ℕ) : ℕ :=
  if a.dst ≤ x ∧ x-a.dst < n then original (a.src f (x-a.dst)) else original x

/-- Every addressed output word is exactly the processor's original literal word. -/
theorem AdviceLayout.copied_at (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) {i n : ℕ}
    (hi : i < n) : a.copied f original n (a.dst+i) = original (a.src f i) := by simp [copied,hi]

/-- Any physical address outside the output interval retains its original word. -/
theorem AdviceLayout.copied_outside (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ)
    {x n : ℕ} (hx : ¬ (a.dst ≤ x ∧ x-a.dst < n)) : a.copied f original n x = original x := by
  simp [copied,hx]

private theorem copied_next (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) :
    Function.update (a.copied f original i) (a.dst+i) (original (a.src f i)) = a.copied f original (i+1) := by
  funext x
  by_cases hx : x = a.dst+i
  · subst x; simp [AdviceLayout.copied]
  · rw [Function.update_of_ne hx]
    unfold AdviceLayout.copied
    split_ifs <;> first | rfl | omega

/-- A requested literal slot is inside the corresponding processor's input segment. -/
theorem AdviceLayout.src_lt_input {a : AdviceLayout} {f : BroadcastFrame} {w base : ℕ}
    (fit : a.Fits f w base) {i : ℕ} (hi : i < a.count) : a.src f i < f.processors*f.stride := by
  have h₁ : a.offset < f.stride := by unfold BroadcastFrame.stride; have := fit.literal; omega
  have h₂ := Nat.mul_le_mul_right f.stride (hi.trans_le fit.count : i < f.processors)
  rw [Nat.succ_mul] at h₂
  unfold src; omega

private structure AdviceState (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (i : ℕ) (z : NatState) : Prop where
  off : z.reg 34 = a.offset
  count : z.reg 35 = a.count
  dst : z.reg 36 = a.dst
  stride : z.reg 38 = f.stride
  cursor : z.reg 39 = i
  one : z.reg 40 = 1
  two : z.reg 41 = 2
  memory : z.mem = a.copied f original i
  keep : ∀ j : Reg, j.val < 30 → z.reg j = bank j

private theorem advice_setup {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    BoundedRun pub macros literalAdviceSetup s m literalAdviceSetup.slots
      (AdviceState a f (readings m) (readings s) 0) := by
  obtain ⟨_,r,p,lit,link,_,_⟩ := image
  obtain ⟨off,count,dst⟩ := fields
  have hs : f.stride < 2^w := by
    have hh := Nat.le_mul_of_pos_left f.stride fit.procs
    exact hh.trans_lt (fit.input.trans_lt (pub 0).isLt)
  have size : (pub 0).val + 28 < 2^w := by have := fit.frame; have := fit.out; omega
  have nonzero : w ≠ 0 := by rintro rfl; simp at size
  have read (d : Reg) (k : Word 8) (hk : k.val ≤ 28) (t : Reg → ℕ) :
      (readFrame d 62 63 k).safeReadOnly w (readings pub) (readings m) t := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,readings]
    omega
  have guard : ¬ f.processors < a.count := Nat.not_lt.mpr room.count
  have safe : literalAdviceSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,readFrameFixed,requireLt,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r,p,lit,link,off,count,dst,guard,
      room.literal,read _ _ (by decide : (1:Word 8).val ≤ 28),
      read _ _ (by decide : (2:Word 8).val ≤ 28), read _ _ (by decide : (3:Word 8).val ≤ 28),
      read _ _ (by decide : (4:Word 8).val ≤ 28), read _ _ (by decide : (26:Word 8).val ≤ 28),
      read _ _ (by decide : (27:Word 8).val ≤ 28), read _ _ (by decide : (28:Word 8).val ≤ 28)]
    have := fit.three
    unfold BroadcastFrame.stride at hs
    omega
  obtain ⟨es,t,run,cap,val⟩ := literalAdviceSetup.runReadOnly pub macros m s safe
  refine ⟨es,t,m,run,cap,?_⟩
  constructor
  case keep =>
    intro j hj
    exact (congrFun val j).trans (literalAdviceSetup.evalNat_protected _ _ _
      (by decide : literalAdviceSetup.protects 30 = true) j hj)
  case memory => funext x; simp [AdviceLayout.copied,NatState.ofWords]
  all_goals
    change readings t _ = _
    rw [val]
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,
      Code.evalNat,readFrameFixed,addressOp,requireLt,r,p,lit,link,off,count,dst,guard,
      room.literal,BroadcastFrame.stride,Nat.add_comm,Nat.mul_comm]

private theorem advice_bit {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, original (a.src f i) < 2)
    (i : ℕ) (hi : i < a.count) (s : Bank w) (m : Memory w)
    (hs : AdviceState a f original bank i (.ofWords s m)) :
    BoundedRun pub macros literalAdviceBit s m literalAdviceBit.slots (AdviceState a f original bank (i+1)) := by
  let st := NatState.ofWords s m
  have off : st.reg 34 = a.offset := hs.off
  have count : st.reg 35 = a.count := hs.count
  have dest : st.reg 36 = a.dst := hs.dst
  have stride : st.reg 38 = f.stride := hs.stride
  have cur : st.reg 39 = i := hs.cursor
  have one : st.reg 40 = 1 := hs.one
  have two : st.reg 41 = 2 := hs.two
  have addr := AdviceLayout.src_lt_input room hi
  have inside : i*f.stride+a.offset < 2^w := addr.trans_le (fit.input.trans (pub 0).isLt.le)
  have outside : ¬ (a.dst ≤ a.src f i ∧ a.src f i - a.dst < i) :=
    fun h => room.sourceDisjoint _ addr ⟨h.1,h.2.trans hi⟩
  have originalBit : st.mem (i*f.stride+a.offset) = original (a.src f i) :=
    (congrFun hs.memory _).trans (a.copied_outside f original outside)
  have bit := boolean i hi
  have stridePos : 0 < f.stride := by unfold BroadcastFrame.stride; have := room.literal; omega
  have procFits : f.processors < 2^w :=
    (Nat.le_mul_of_pos_right _ stridePos).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have safe : literalAdviceBit.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedSafe,Code.fixedEval,
      requireLt,Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,cur,stride,off,dest,one,two,originalBit,bit]
    have := room.dest
    have := room.count
    omega
  apply (literalAdviceBit.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  case keep =>
    intro j hj
    exact (literalAdviceBit.fixedEval_protected (readings pub) st
      (by decide : literalAdviceBit.protects 30 = true) j hj).trans (hs.keep j hj)
  case memory =>
    change (literalAdviceBit.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,stride,off,dest,two,originalBit,bit,← copied_next]
    exact congrArg (fun b => Function.update b (a.dst+i) (original (a.src f i))) hs.memory
  all_goals
    change (literalAdviceBit.fixedEval (readings pub) st).reg _ = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,one,off,dest,two,stride,originalBit,bit,count]

/-- A fitted finite word table copies exactly the declared physical literal bits.
The formula for the memory image covers every address, including untouched
input tapes and frame slots. Each copied bit uses a constant number of ticks. -/
theorem readLiteralAdvice_run {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    BoundedRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) := by
  have start := advice_setup f a pub macros s m image fields fit room
  let I := AdviceState a f (readings m) (readings s)
  have loop t mt (h : I 0 (.ofWords t mt)) := run_counted_loop pub macros 39 35 literalAdviceBit
    a.count literalAdviceBit.slots I (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi => advice_bit f a pub macros (readings m) (readings s) fit room boolean i hi)
    0 (Nat.zero_le _) t mt h
  apply (start.seq loop).mono
  · simp [Nat.add_assoc]
  · exact fun _ h => ⟨h.memory,h.keep⟩

/-- Arbitrary successful native returns have the identical memory image and
preserve the same low registers. -/
theorem readLiteralAdvice_test {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) :=
  (readLiteralAdvice_run f a pub macros s m image fields fit room boolean).asTest (by decide)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAdviceInput
section
/-! # The advice array contains bits of the actual initialized processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} {a : AdviceLayout} {L : Pins.Layout}
  {pub : Arg → Word w} {m : Memory w}

private theorem same_geometry (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) :
    f.processors = L.processors ∧ f.literal = L.literal ∧ f.stride = L.stride := by
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := broadcast
  refine ⟨proc.symm.trans pins.processors,lit.symm.trans pins.literal,?_⟩
  rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pins.teams,
    lit.symm.trans pins.literal,link.symm.trans pins.link]
  omega

/-- A physical advice word is the actual specified bit of the specified
processor's original literal field, including program-prefix bits. -/
theorem AdviceLayout.src_literal {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (i : Fin L.processors)
    (j : Fin L.literal) (off : j.val = a.offset) :
    m (a.src f i) = TeamTapeInputEmit.headerWord w (r.literal i) j := by
  have h := (same_geometry broadcast pins).2.2
  simpa only [src,h,← off] using input.literal i j

private theorem headerWord_lt_two (bits : List Bool) (i : ℕ) :
    (TeamTapeInputEmit.headerWord w bits i).val < 2 := by
  have hb : (bits[i]?.getD false).toNat ≤ 1 := by cases (bits[i]?.getD false) <;> decide
  change (bits[i]?.getD false).toNat % 2^w < 2
  exact (Nat.mod_le ..).trans_lt (by omega)

/-- Every source word of the fitted copy is Boolean by the initialized tape
layout; no separate advice-bit premise is needed. -/
theorem AdviceLayout.source_bits {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (room : a.Fits f w (pub 0).val) :
    ∀ i < a.count, readings m (a.src f i) < 2 := by
  intro i hi
  obtain ⟨procs,lit,_⟩ := same_geometry broadcast pins
  let k : Fin L.processors := ⟨i,procs ▸ hi.trans_le room.count⟩
  let j : Fin L.literal := ⟨a.offset,lit ▸ room.literal⟩
  change (m (a.src f k)).val < 2
  rw [AdviceLayout.src_literal broadcast pins input k j rfl]
  exact headerWord_lt_two (r.literal k) j

/-- The accepted startup execution copies bits from the actual parser fields
to consecutive destination addresses and preserves every other physical word. -/
theorem readLiteralAdvice_processorFields (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Pins.ProcessorFields L) (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) (input : r.ContainsInput m)
    (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧
        (∀ j : Reg, j.val < 30 → z.reg j = (s j).val) ∧
        ∀ i : Fin L.processors, i.val < a.count → ∀ j : Fin L.literal, j.val = a.offset →
          z.mem (a.dst+i) = (TeamTapeInputEmit.headerWord w (r.literal i) j).val) := by
  apply (readLiteralAdvice_test f a pub macros s m broadcast fields fit room
    (AdviceLayout.source_bits broadcast pins input room)).mono le_rfl Iff.rfl
  rintro z ⟨hm,hr⟩
  refine ⟨hm,hr,?_⟩
  intro i hi j off
  rw [hm,a.copied_at f (readings m) hi]
  exact congrArg Fin.val (AdviceLayout.src_literal broadcast pins input i j off)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelPassFit
section
/-! # The native trial and commit arithmetic from the semantic cache bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- The contiguous cable and delivery caches assign distinct physical addresses to
all visited ordinal positions. -/
theorem Frame.cacheAddr_injective (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    {i j : ℕ} (eq : p.cacheAddr i = p.cacheAddr j) : i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- Every bin address follows the immutable incidence and demand directories. -/
theorem Frame.cacheAddr_lower (p : Frame) (separate : p.cables+p.Z^2 ≤ p.data)
    (i : ℕ) : p.cables ≤ p.cacheAddr i := by unfold cacheAddr; split <;> omega

/-- Commit and trial prefixes preserve all memory below the cache. -/
theorem prefix_below (p : Frame) (b : PassBins) (addr : b.addr = p.cacheAddr)
    (separate : p.cables+p.Z^2 ≤ p.data) (commit : Bool) (m : ℕ → ℕ) (i x : ℕ)
    (hx : x < p.cables) : b.memory commit m i x = m x := by
  cases commit
  · rfl
  · exact b.image_off m i x (fun k _ eq => by
      rw [addr] at eq; have := p.cacheAddr_lower separate k; omega)

/-- The unvisited position still contains its old mean on a partially written pass. -/
theorem PassBins.before_image (b : PassBins) (m : ℕ → ℕ) (i : ℕ)
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.image m i (b.addr i) = m (b.addr i) :=
  b.image_off m i _ distinct

/-- Componentwise correspondence with the source traffic tables yields both the
underflow check and the word-size bound for an updated mean. -/
theorem commit_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (cap : totalWidth rows*(z+1)^2 < 2^w) (i score : ℕ) (hi : i < (z+1)^2+(z+1))
    (distinct : ∀ j < i, b.addr i ≠ b.addr j) : b.fits true w m score i := by
  let j := (binOrdinal z).symm ⟨i,hi⟩
  have ord : (binOrdinal z j).val = i := congrArg Fin.val ((binOrdinal z).apply_symm_apply _)
  have cacheEq := means j
  have old := before j
  have new := after j
  rw [ord] at cacheEq old new
  change b.before i ≤ _ ∧ _ < _
  rw [b.before_image m i distinct,cacheEq,old,new]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  · change commit rows s x c v (cache rows s x) j < _
    rw [commit_cache]
    exact (cache_le ..).trans_lt cap

/-- Every trial prefix is a partial sum of the final nonnegative semantic score.
The final score bound therefore protects every multiply and add of the scan. -/
theorem trial_fits {C I : Type*} [DecidableEq C] [Fintype I] {z w : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (score : ℕ) (cap : score+2*(z+1)^6*(totalWidth rows)^2 < 2^w)
    (i : ℕ) (hi : i < (z+1)^2+(z+1)) : b.fits false w m score i := by
  change score+b.score m i + m (b.addr i)*b.after i < _
  rw [Nat.add_assoc,← b.score_succ]
  have leq : b.score m (i+1) ≤ b.score m ((z+1)^2+(z+1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _
  rw [pass_score_eq rows s x c v b m means after] at leq
  exact (Nat.add_le_add_left (leq.trans (scoreNat_le ..)) score).trans_lt cap

/-- At the end of a commit, each native bin contains exactly the conditional
mean after fixing the chosen label. -/
theorem commit_image_cache {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ) (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (before : ∀ j, b.before (binOrdinal z j).val = incidentSum rows c s x j)
    (after : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j)
    (distinct : Function.Injective b.addr) (j : Bins z) :
    b.image m ((z+1)^2+(z+1)) (b.addr (binOrdinal z j).val) =
      cache rows (insert c s) (Function.update x c v) j := by
  rw [b.image_at _ _ _ (binOrdinal z j).isLt (fun _ _ _ _ he => distinct he),means,before,after]
  exact congrFun (commit_cache rows s x c v) j

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAFramePass
section
/-! # Running the bin-directory pass with the actual incident-chain scanner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Cache coordinates and per-bin changes for the candidate at the current cell. -/
def Frame.bins (p : Frame) (c v : ℕ) (m : ℕ → ℕ) (es : List Incident) : PassBins where
  addr := p.cacheAddr
  before i := (p.incident c v i m es).1
  after i := (p.incident c v i m es).2

/-- Neither pass changes the fixed parameters, cell, candidate or incumbent. -/
theorem framePass_keeps (commit : Bool) :
    ∀ k ∈ params ++ [1,2,17,18], (pass commit binContrib).keeps k = true := by
  cases commit <;> decide

/-- All scored and committed bins follow a deterministic instruction sequence. -/
theorem framePass_deterministic (commit : Bool) :
    (pass commit binContrib).deterministic = true := by cases commit <;> decide

/-- The native scanner and cache updater process the ordered cable and delivery bins
using a bounded number of passes over the incidence list of this cell. -/
theorem framePass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (loaded : p.loaded (.ofWords s m)) (cell : (s 1).val = c) (cand : (s 2).val = v)
    (room : ∀ i < p.Z^2+p.Z, p.room w c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es)
    (agrees : ∀ i < p.Z^2+p.Z, p.incident c v i
      ((p.bins c v (readings m) es).memory commit (readings m) i) es = p.incident c v i (readings m) es)
    (fit : ∀ i < p.Z^2+p.Z, (p.bins c v (readings m) es).fits commit w (readings m) (s 16).val i) :
    let b := p.bins c v (readings m) es
    let G := p.Z^2+p.Z
    ∃ tr t mt, Runs pub macros (pass commit binContrib) s m tr t mt ∧
      traceCost tr ≤ G*(24*es.length+18)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let b := p.bins c v (readings m) es
  apply pass_run pub macros commit binContrib b s m (p.Z^2+p.Z) (24*es.length+12)
    (loaded 39 (by decide)) (loaded 20 (by decide)) (by decide) _ fit
  intro i hi t mt kept idx memory
  have ready : p.ready c v i (.ofWords t mt) := by
    refine ⟨fun k hk => (congrArg Fin.val (kept k (framePass_keeps commit k
      (List.mem_append_left _ hk)))).trans (loaded k hk),?_,?_,idx⟩
    · exact (congrArg Fin.val (kept 1 (framePass_keeps commit 1 (by decide)))).trans cell
    · exact (congrArg Fin.val (kept 2 (framePass_keeps commit 2 (by decide)))).trans cand
  obtain ⟨tr,u,ru,cost,addr,old,new⟩ := binContrib_run pub macros p c v i t mt es ready
    (memory ▸ room i hi)
  rw [memory, agrees i hi] at old new
  exact ⟨tr,u,ru,cost,old,new,addr⟩

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPassFootprint
section
/-! # Separation of the incident-directory inputs from the bin cache

The sparse memory hypothesis refers to the addresses of the cells actually read:
the head, the delivery total, five addresses per incidence, and the cache words.
It permits empty lists and any physical order of the incident nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Probe addresses along the actual pointer chain, including the opposite-end labels. -/
def chainProbes (nodes labels : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → List ℕ
  | _, [] => []
  | ptr, e :: es =>
    let a := nodeAddr nodes ptr
    [a,a+1,a+2,a+3,labels+e.other] ++ chainProbes nodes labels m (m a) es

/-- The input addresses used when scanning one cell in the cable and delivery bins. -/
def Frame.probes (p : Frame) (c : ℕ) (m : ℕ → ℕ) (es : List Incident) : List ℕ :=
  (p.heads+c) :: (p.demands+c) :: chainProbes p.nodes p.labels m (m (p.heads+c)) es

private theorem chain_transport (q : Query) (w : ℕ) (m n : ℕ → ℕ) (ptr : ℕ) (es : List Incident)
    (ch : Chain m q.nodes ptr es) (room : q.room w m ptr es)
    (same : ∀ a ∈ chainProbes q.nodes q.labels m ptr es, n a = m a) :
    Chain n q.nodes ptr es ∧ q.room w n ptr es ∧ q.sums n es = q.sums m es := by
  induction ch with
  | nil => exact ⟨.nil,trivial,rfl⟩
  | @cons ptr e es live dir other width tail ih =>
    let a := nodeAddr q.nodes ptr
    have word (j) (hj : j ∈ ([a,a+1,a+2,a+3,q.labels+e.other] : List ℕ)) : n j = m j :=
      same _ (List.mem_append_left _ hj)
    have next : n a = m a := word a (by simp)
    obtain ⟨ch',room',sums⟩ := ih room.2.2.2 fun j hj => same j (List.mem_append_right _ hj)
    have eEq : q.weights n e = q.weights m e := by
      simp only [Query.weights,word (q.labels+e.other) (by simp)]
    refine ⟨.cons live ((word _ (by simp [a])).trans dir) ((word _ (by simp [a])).trans other)
      ((word _ (by simp [a])).trans width) (next ▸ ch'),⟨room.1,room.2.1,room.2.2.1,next ▸ room'⟩,?_⟩
    have add (f : ℕ → ℕ) : q.sums f (e::es) =
        ((q.weights f e).1+(q.sums f es).1,(q.weights f e).2+(q.sums f es).2) := by
      simp [Query.sums]
    rw [add,add,eEq,sums]

/-- Matching words at the physical input addresses preserve the fit conditions and
both incident numerators, including those for a delivery bin. -/
theorem Frame.transport (p : Frame) (w c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es) (same : ∀ a ∈ p.probes c m es, n a = m a) :
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  have head : n (p.heads+c) = m (p.heads+c) := same _ (by simp [probes])
  have demand : n (p.demands+c) = m (p.demands+c) := same _ (by simp [probes])
  rcases room with ⟨hz,cache,room⟩
  by_cases hi : i < p.Z^2
  · simp only [hi,ite_true] at room
    obtain ⟨fit,chain,safe,old,new⟩ := room
    obtain ⟨chain',safe',sums⟩ := chain_transport (p.query c v i) w m n _ es chain safe
      (fun a ha => same a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    simp only [Frame.room, Frame.incident,hi,ite_true,head,sums]
    exact ⟨⟨hz,cache,fit,chain',safe',old,new⟩,trivial⟩
  · simp only [hi,ite_false] at room
    simp only [Frame.room, Frame.incident,hi,ite_false,demand]
    exact ⟨⟨hz,cache,room⟩,trivial⟩

/-- Disjoint input and cache addresses suffice for the scan hypotheses throughout a
pass. Only the preceding bins have been written at ordinal `i`. -/
theorem Frame.pass_room (p : Frame) (commit : Bool) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (room : p.room w c v i m es)
    (off : ∀ a ∈ p.probes c m es, ∀ j < i, a ≠ p.cacheAddr j) :
    let n := (p.bins c v m es).memory commit m i
    p.room w c v i n es ∧ p.incident c v i n es = p.incident c v i m es := by
  apply p.transport w c v i m _ es room
  intro a ha
  cases commit with
  | false => rfl
  | true => exact (p.bins c v m es).image_off m i a (off a ha)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAChooser
section
/-! # Public frame, score, and reference images for the native label chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Load the alphabet, arrays and cell count, and start at cell zero. -/
def setup : Code := .block [
  readFrame 0 62 63 56, readFrame 19 62 63 11, readFrame 21 62 63 48,
  readFrame 28 62 63 49, readFrame 29 62 63 50, readFrame 34 62 63 51,
  readFrame 35 62 63 52, readFrame 36 62 63 53, .constant 1 0, .constant 23 0,
  .constant 20 1, .constant 30 4, .binary .mul 38 0 0, .binary .add 39 38 0]

/-- Score one candidate, including a fresh zero accumulator. -/
def candidate : Code := .seq (.constant 16 0) (pass false binContrib)

/-- Commit the winning candidate by replacing each scaled cache word. -/
def commit : Code := pass true binContrib

/-- Complete finite instruction table after the linked incidence index has been built. -/
def program : Code := .seq setup (assign candidate commit)

/-- The fixed label program contains only ordinary deterministic operations. -/
theorem program_deterministic : program.deterministic = true := by decide

set_option maxHeartbeats 600000 in
/-- Loading the allocated frame preserves shared memory and produces every static
parameter of the chooser. Only the last frame address and the bin count need room. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val + 56 < 2^w)
    (hz : let p := Frame.decode (pub 0).val (readings m); p.Z^2+p.Z < 2^w) :
    let p := Frame.decode (pub 0).val (readings m)
    ∃ tr t, Runs pub macros setup s m tr t m ∧ traceCost tr ≤ setup.slots ∧
      p.loaded (.ofWords t m) ∧ (t 1).val = 0 := by
  intro p
  let z := NatState.ofWords s m
  have fs (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' :=
    readFrame_fixedSafe d f _ _ w (by change (pub 0).val+f.val < _; omega)
  have safe : setup.fixedSafe w (readings pub) z := by
    change (readings m ((pub 0).val+56))^2 + readings m ((pub 0).val+56) < 2^w at hz
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,fs,z,
      NatState.ofWords,readings,pow_two] at hz ⊢
    have hw : w ≠ 0 := by rintro rfl; simp at hf
    simp_all
    omega
  obtain ⟨tr,t,mt,r,hcost,he⟩ := setup.runFixed pub macros s m safe
  have eqmem : mt = m := funext fun a => Fin.ext (congrFun (congrArg NatState.mem he) a)
  subst mt
  refine ⟨_,t,r,hcost,?_,?_⟩
  · intro k hk
    rw [he]
    simp only [params,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Frame.param,Frame.decode,p,addressOp,NatState.ofWords,readings,pow_two]
  · change (NatState.ofWords t m).reg 1 = 0
    rw [he]
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval]

/-- Score computed from the true old means and the new incident contributions. -/
def Frame.score (p : Frame) (c : ℕ) (m : ℕ → ℕ) (rows : List Incident) (v : ℕ) :=
  (p.bins c v m rows).score m (p.Z^2+p.Z)

/-- The first minimizing label in public numeric order. -/
def Frame.winner (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : Fin (z+1) :=
  Cube.firstMinimum (fun v => p.score c m rows v.val)

/-- Full committed mean table before writing the cell label. -/
def Frame.updated (p : Frame) (z c : ℕ) (m : ℕ → ℕ) (rows : List Incident) : ℕ → ℕ :=
  (p.bins c (p.winner z c m rows).val m rows).image m (p.Z^2+p.Z)

/-- The mathematical memory image after the first `c` decisions. The recurrence
takes its minimizer over unbounded natural scores. -/
def Frame.prefix (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | c+1 => let t := p.prefix z rows m c
           Function.update (p.updated z c t (rows c)) (p.labels+c) (p.winner z c t (rows c)).val

/-- Conditions on physical addresses and natural arithmetic at the bin probes of a pass. -/
structure PassRoom (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (rows : List Incident) (change : Bool) : Prop where
  /-- The incidence links are valid and all of their address computations fit. -/
  room : ∀ i < p.Z^2+p.Z, p.room w c v i ((p.bins c v m rows).memory change m i) rows
  /-- Earlier cache writes preserve the row data and labels used by this bin. -/
  same : ∀ i < p.Z^2+p.Z, p.incident c v i ((p.bins c v m rows).memory change m i) rows =
    p.incident c v i m rows
  /-- Each visited bin and the accumulated integer score fit the selected word width. -/
  fit : ∀ i < p.Z^2+p.Z, (p.bins c v m rows).fits change w m 0 i

/-- Native cost of one whole pass excluding the optional score-accumulator reset. -/
def Frame.passTicks (p : Frame) (rows : List Incident) :=
  (p.Z^2+p.Z)*(24*rows.length+18)+2

/-- Static register invariant independent of memory. -/
def Frame.registers {w : ℕ} (p : Frame) (s : Bank w) := ∀ k ∈ params, (s k).val = p.param k.val

/-- Assigning a scratch register preserves the fixed layout parameters. -/
theorem Frame.registers_update {w : ℕ} {p : Frame} {s : Bank w} (h : p.registers s)
    {r : Reg} (off : r ∉ params) (u : Word w) : p.registers (Function.update s r u) := by
  intro k hk
  have ne : k ≠ r := by rintro rfl; exact off hk
  rw [Function.update_of_ne ne]
  exact h k hk

/-- A run that does not overwrite any layout parameter preserves the static frame. -/
theorem Frame.registers_run {w : ℕ} {p : Frame} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m c tr t mt} (h : p.registers s) (r : Runs pub macros c s m tr t mt)
    (kept : ∀ k ∈ params, c.keeps k = true) : p.registers t := by
  intro k hk
  rw [r.keepsReg (kept k hk)]
  exact h k hk

/-- The fitted native trial fragment computes its score from the physical old means
and all incident-after sums, leaving shared memory unchanged. -/
theorem candidate_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows false) :
    ∃ tr t, Runs pub macros candidate s m tr t m ∧ traceCost tr ≤ p.passTicks rows+1 ∧
      p.registers t ∧ (t 1).val = c ∧ (t 16).val = p.score c (readings m) rows v := by
  let u := Function.update s 16 (0 : Word w)
  have init : Runs pub macros (.constant 16 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := p.registers_update h (r := 16) (by decide) (0 : Word w)
  have u16 : (u 16).val = 0 := by simp [u]
  obtain ⟨fs,t,mt,run,cost,_,score,mem⟩ := framePass_run pub macros false p c v u m rows hu
    (by simpa (config := {decide := true}) [u] using hc)
    (by simpa (config := {decide := true}) [u] using hv) room.room room.same
    (by simpa only [u16] using room.fit)
  have mt' : mt = m := funext fun j => Fin.ext (congrFun mem j)
  subst mt
  have rr : Runs pub macros candidate s m _ t m := init.seq run
  refine ⟨_,_,rr,?_,p.registers_run h rr (by decide),?_,?_⟩
  · change 1+traceCost fs ≤ _; unfold Frame.passTicks; omega
  · rw [rr.keepsReg (k := 1) (by decide)]; exact hc
  · simpa only [PassBins.total,u16,Frame.score,Bool.false_eq_true,ite_false,Nat.zero_add] using score

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelTrialTables
section
/-! # Trial arithmetic on the linked rows agrees with the traffic-table minimizer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

/-- The two outputs of the native incident scan are the semantic before and after subtotals
of the sparse traffic tables, with both types of bins in their actual public order. -/
theorem Frame.incident_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (j : MeanChoice.Bins z) :
    p.incident c.val v.val (binOrdinal z j).val m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x j,
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) j) := by
  rcases j with ⟨u,t⟩|u
  · obtain ⟨hi,hu,ht⟩ := binOrdinal_cable_decode u t
    simp only [Frame.incident,Frame.query,hz,hi,ite_true,hu,ht]
    exact cable_subtotals l before ep m c s x v u t p.labels p.nodes prior read
  · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
    have hc := (prior c).not.mpr (lt_irrefl c)
    simp only [Frame.incident,hz,not_lt.mpr hi,ite_false,hu,demand,data_subtotal,factor,hc,
      mem_insert_self,Function.update_self,mul_one]
    by_cases h : v = u
    · simp only [h,ite_true]
    · have ne : v.val ≠ u.val := fun hv => h (Fin.ext hv)
      simp only [h,ne,ite_false,ite_true,mul_zero]

/-- A complete pass returns the exact natural score used to choose this cell's next label. -/
theorem Frame.score_tables {z : ℕ} (p : Frame) (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before)
    (m : ℕ → ℕ) (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v : Fin (z+1))
    (hz : p.Z = z+1) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (p.labels+o.val) = (x o).val)
    (demand : m (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount)
    (means : ∀ j, m (p.cacheAddr (binOrdinal z j).val) = cache (fromTables l before ep) s x j) :
    p.score c.val m (incidents (cableAt l before) c.val l.cableCount) v.val = scoreNat (fromTables l before ep) s x c v := by
  rw [Frame.score,hz]
  apply pass_score_eq _ _ _ _ _ _ _ means
  intro j; exact congrArg Prod.snd (p.incident_tables l before ep m c s x v hz prior read demand j)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPassRoom
section
/-! # Word and address bounds for the complete label pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- The scored partial sums increase with the number of visited bins. -/
theorem PassBins.score_mono (b : PassBins) (m : ℕ → ℕ) : Monotone (b.score m) :=
  monotone_nat_of_le_succ fun i => by rw [b.score_succ]; omega

/-- The trial's full score bounds every intermediate score and each multiplication. -/
theorem PassRoom.trial (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (cap : p.score c m es v < 2^w) : PassRoom p w c v m es false := by
  refine ⟨initial,fun _ _ => rfl,?_⟩
  intro i hi
  let b := p.bins c v m es
  change 0 + b.score m i + m (b.addr i) * b.after i < 2^w
  rw [Nat.zero_add, ← b.score_succ]
  exact (b.score_mono m (Nat.succ_le_of_lt hi)).trans_lt cap

/-- Disjoint cache segments assign a unique physical address to every bin ordinal. -/
theorem Frame.cacheAddr_inj (p : Frame)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    {i j : ℕ} (hi : i < p.Z^2+p.Z) (hj : j < p.Z^2+p.Z) (eq : p.cacheAddr i = p.cacheAddr j) :
    i = j := by
  unfold cacheAddr at eq
  split at eq <;> split at eq <;> omega

/-- A commit can use initial fit bounds at every bin, since earlier writes touch
distinct cache addresses and leave the scanner's input words intact. -/
theorem PassRoom.commit (p : Frame) (w c v : ℕ) (m : ℕ → ℕ) (es : List Incident)
    (initial : ∀ i < p.Z^2+p.Z, p.room w c v i m es)
    (segments : p.cables+p.Z^2 ≤ p.data ∨ p.data+p.Z ≤ p.cables)
    (off : ∀ a ∈ p.probes c m es, ∀ j < p.Z^2+p.Z, a ≠ p.cacheAddr j)
    (safe : ∀ i < p.Z^2+p.Z,
      let b := p.bins c v m es
      b.before i ≤ m (b.addr i) ∧ m (b.addr i) - b.before i + b.after i < 2^w) :
    PassRoom p w c v m es true := by
  let b := p.bins c v m es
  have transport (i : ℕ) (hi : i < p.Z^2+p.Z) := p.pass_room true w c v i m es (initial i hi)
    (fun a ha j hj => off a ha j (hj.trans hi))
  refine ⟨fun i hi => (transport i hi).1,fun i hi => (transport i hi).2,?_⟩
  intro i hi
  have orig : b.image m i (b.addr i) = m (b.addr i) := b.image_off m i (b.addr i) (by
    intro j hj eq
    exact (Nat.ne_of_gt hj) (p.cacheAddr_inj segments hi (hj.trans hi) eq))
  change b.before i ≤ b.image m i (b.addr i) ∧ b.image m i (b.addr i)-b.before i+b.after i < 2^w
  rw [orig]
  exact safe i hi

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISARealization
section
/-! # Physical execution of the complete sparse label scan

The hypotheses refer only to the decoded frame, incidence lists, and the unbounded
natural memory images. The conclusion runs the single fixed instruction table with
arbitrary initial registers and reads back every chosen label and final bin word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Natural-word room for the reachable label and mean tables, including separation
of the output label array from all cache writes. -/
structure Frame.Fitted (p : Frame) (w z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : Prop where
  /-- Number of legal labels. -/
  alphabet : p.Z = z+1
  /-- Last counted bin ordinal fits in a word. -/
  count : p.Z^2+p.Z < 2^w
  /-- Addresses of the final chosen labels. -/
  labels : ∀ c < p.cells, p.labels+c < 2^w
  /-- The label array is disjoint from the conditional-mean cache. -/
  distinct : ∀ c < p.cells, ∀ i < p.Z^2+p.Z, p.labels+c ≠ p.cacheAddr i
  /-- All candidate queries are safe on the natural prefix image. -/
  trials : ∀ c < p.cells, ∀ v : Fin (z+1),
    PassRoom p w c v.val (p.prefix z rows m c) (rows c) false
  /-- Updating the winning cache preserves its own incident input arrays. -/
  commits : ∀ c < p.cells, let t := p.prefix z rows m c
    PassRoom p w c (p.winner z c t (rows c)).val t (rows c) true

private theorem commit_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows true) :
    ∃ tr t mt, Runs pub macros commit s m tr t mt ∧ traceCost tr ≤ p.passTicks rows ∧
      p.registers t ∧ readings mt = (p.bins c v (readings m) rows).image (readings m) (p.Z^2+p.Z) := by
  obtain ⟨tr,t,mt,run,cost,_,_,mem⟩ := framePass_run pub macros true p c v s m rows h hc hv
    room.room room.same room.fit
  exact ⟨_,_,_,run,cost,p.registers_run h run (by decide),mem⟩

private theorem readings_update {w : ℕ} (m : Memory w) (k : ℕ) (v : Word w) :
    readings (Function.update m k v) = Function.update (readings m) k v.val := by
  funext j
  by_cases eq : j = k <;> simp [readings,eq]

private theorem assignment {w z : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (rows : ℕ → List Incident) (m₀ : ℕ → ℕ) (fit : p.Fitted w z rows m₀) :
    let pref := p.prefix z rows m₀
    let score := fun c (v : Fin (z+1)) => p.score c (pref c) (rows c) v.val
    AssignmentPass pub macros candidate commit p.cells p.labels
      (fun c => p.passTicks (rows c)+1) (fun c => p.passTicks (rows c)) score p.registers
      (fun c m => readings m = pref c) (fun c m => readings m = p.updated z c (pref c) (rows c)) := by
  intro pref score
  refine ⟨fun s h => ⟨h 19 (by decide), h 20 (by decide), h 21 (by decide)⟩,?_,fit.labels,?_,
    by decide,?_,?_⟩
  · intro s h k hk u
    apply p.registers_update h
    rcases hk with rfl|rfl|rfl <;> decide
  · intro c hc m image
    refine ⟨fun s h => ⟨(h.1 0 (by decide)).trans fit.alphabet, h.1 20 (by decide),h.1 23 (by decide)⟩,
      ?_,?_,?_⟩
    · intro s hs k hk u
      have off : k ∉ params := by rcases hk with rfl|rfl|rfl <;> decide
      have ne : (1 : Reg) ≠ k := by rcases hk with rfl|rfl|rfl <;> decide
      exact ⟨p.registers_update hs.1 off u,by rw [Function.update_of_ne ne]; exact hs.2⟩
    · intro k hk
      rcases hk with rfl|rfl|rfl <;> decide
    · intro v s hs hv
      obtain ⟨tr,t,run,cost,ht,cell,result⟩ := candidate_run pub macros p c v s m (rows c)
        hs.1 hs.2 hv (image ▸ fit.trials c hc v)
      rw [image] at result
      exact ⟨_,_,run,cost,⟨ht,cell⟩,result⟩
  · intro c hc s m hs cell image hv
    let v := p.winner z c (pref c) (rows c)
    change (s 2).val = v.val at hv
    obtain ⟨tr,t,mt,run,cost,ht,mem⟩ := commit_run pub macros p c v s m (rows c) hs cell hv
      (image ▸ fit.commits c hc)
    refine ⟨_,_,_,run,cost,ht,by simpa only [image,Frame.updated,v] using mem,?_⟩
    intro j hj
    apply Fin.ext
    change readings mt (p.labels+j) = readings m (p.labels+j)
    rw [mem]
    exact PassBins.image_off _ _ _ _ (fun i hi => fit.distinct j (hj.trans hc) i hi)
  · intro c _ m after v hv
    rw [readings_update,after,hv]
    rfl

/-- The actual native table returns the complete memory image, including the same first
minimizer as the unbounded natural calculation for each visited cell. The upper bound
counts the linked visits, arithmetic, all trials and commits, and frame reads. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (rows : ℕ → List Incident) (s : Bank w) (m : Memory w)
    (hf : (pub 0).val+56 < 2^w)
    (fit : (Frame.decode (pub 0).val (readings m)).Fitted w z rows (readings m)) :
    let p := Frame.decode (pub 0).val (readings m)
    let pref := p.prefix z rows (readings m)
    ∃ tr t mt, Runs pub macros program s m tr t mt ∧
      traceCost tr ≤ assignmentTicks setup.slots z p.cells (fun c => (rows c).length) ∧
      (t 1).val = p.cells ∧ readings mt = pref p.cells ∧
      ∀ c < p.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro p pref
  obtain ⟨gs,b,load,setupCost,params,zero⟩ := setup_run pub macros s m hf fit.count
  have ctx := assignment pub macros p rows (readings m) fit
  obtain ⟨fs,t,mt,run,cost,_,cells,mem,labels⟩ := assign_run ctx (c := 0) (Nat.zero_le _)
    b m params zero rfl (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  refine ⟨_,t,mt,load.seq run,?_,cells,mem,labels⟩
  unfold assignmentTicks
  apply (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add setupCost ?_)
  have hz : p.Z = z+1 := fit.alphabet
  simpa only [Frame.passTicks,hz,scoreTicks,commitTicks,Nat.add_assoc] using cost

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelStageCache
section
/-! # Cache and chosen labels after each physical stage

Initialization establishes the empty conditioned means. At a fresh cell the read-only trial
computes its semantic score, and committing its least minimizer replaces every affected mean.
The label word is written after this commit, leaving the linked rows and all preceding labels
intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset

/-- Memory readback for the assigned prefix and the current conditional means. -/
structure StageView (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (labelBase z k : ℕ)
    (initial current : ℕ → ℕ) : Prop where
  /-- Every label word below the native cursor is the corresponding selected label. -/
  labels : ∀ c : Fin l.cells, c.val < k → current (labelBase+c.val) = (stage (fromTables l before ep) z k c).val
  /-- Every cache word is the scaled conditional mean on exactly that prefix of cells. -/
  means : ∀ j, current ((l.trialFrame labelBase).cacheAddr (binOrdinal z j).val) =
    cache (fromTables l before ep) (cellsBefore l.cells k) (stage (fromTables l before ep) z k) j
  /-- Heads, linked rows, and per-cell demands retain their initialized values. -/
  inputs : ∀ a, l.heads ≤ a → a < l.cableMean → current a = initial a

private theorem first_stage {l : Layout} {before : ℕ → ℕ} (ep : Endpoints l before)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) : StageView l before ep labelBase z 0 a.mem a.mem := by
  constructor
  · intro c hc; omega
  · have empty : cellsBefore l.cells 0 = ∅ := by simp [cellsBefore]
    intro j
    rw [empty]
    rcases j with ⟨u,t⟩|u
    · obtain ⟨hi,_,_⟩ := binOrdinal_cable_decode u t
      rw [empty_cable_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      rw [hz,ite_eq_left hi]
      exact (view.pairs _ (by simpa [hz,pow_two] using hi)).trans view.cableTotal
    · obtain ⟨hi,hu⟩ := binOrdinal_data_decode u
      rw [empty_data_cache]
      change a.mem (if _ < l.labels^2 then l.cableMean+_ else l.dataMean+_) = _
      simp only [Layout.trialFrame,hz,not_lt.mpr hi,ite_false,hu]
      rw [view.bins u.val (by rw [hz]; exact u.isLt),view.dataTotal,hz]
  · exact fun _ _ _ => rfl

/-- The full prefix of the physical scoring and commit table agrees with the ascending
semantic minimizer after every stage, on both the chosen labels and the scaled mean cache. -/
theorem stage_cache (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (al : Allocated l)
    (a : Acc) (view : View l before a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (labelBase z : ℕ) (hz : l.labels = z+1) (separate : labelBase+l.cells ≤ l.heads)
    (k : ℕ) (hk : k ≤ l.cells) :
    StageView l before ep labelBase z k a.mem ((l.trialFrame labelBase).prefix z
      (fun c => incidents (cableAt l before) c l.cableCount) a.mem k) := by
  let p := l.trialFrame labelBase
  let es := fun c => incidents (cableAt l before) c l.cableCount
  let rows := fromTables l before ep
  have seg : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  induction k with
  | zero => exact first_stage ep a view labelBase z hz
  | succ k ih =>
    have ok : k < l.cells := hk
    let c : Fin l.cells := ⟨k,ok⟩
    let old := p.prefix z es a.mem k
    let s := cellsBefore l.cells k
    let x := stage rows z k
    let v := firstMinimum (scoreNat rows s x c)
    let pass := p.bins c.val v.val old (es k)
    let mid := pass.image old (p.Z^2+p.Z)
    have oldView : StageView l before ep labelBase z k a.mem old := ih ok.le
    have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by simp [s,cellsBefore,Fin.lt_def,c]
    have read (o : Fin l.cells) (h : o < c) : old (p.labels+o.val) = (x o).val := oldView.labels o h
    have he := al.heads
    have hn := al.nodes
    have hd := al.data
    have demand : old (p.demands+c.val) = sumWidth
        (fun i => if (deliveryAt l before i).1 = c.val then (deliveryAt l before i).2 else 0) l.deliveryCount :=
      (oldView.inputs _ (by change l.heads ≤ l.data+k; omega) (by change l.data+k < l.cableMean; omega)).trans
        (view.data k ok)
    have chosen : p.winner z k old (es k) = v := congrArg firstMinimum (funext fun u =>
      p.score_tables l before ep old c s x u hz prior read demand oldView.means)
    have incident (j) := p.incident_tables l before ep old c s x v hz prior read demand j
    have off (addr : ℕ) (h : addr < l.cableMean) : mid addr = old addr := by
      apply pass.image_off
      intro j _ eq
      have low := p.cacheAddr_lower seg j
      change p.cables ≤ p.cacheAddr j at low
      change addr = p.cacheAddr j at eq
      change addr < p.cables at h; omega
    have writes : p.prefix z es a.mem (k+1) = Function.update mid (labelBase+k) v.val := by
      change Function.update (p.updated z k old (es k)) (labelBase+k) (p.winner z k old (es k)).val = _
      rw [Frame.updated,chosen]
    have semantic : stage rows z (k+1) = Function.update x c v := by rw [stage,dite_eq_left ok]
    have fixed : cellsBefore l.cells (k+1) = insert c s := cellsBefore_succ ok
    change StageView l before ep labelBase z (k+1) a.mem (p.prefix z es a.mem (k+1))
    rw [writes]
    constructor
    · intro o h
      change Function.update mid (labelBase+k) v.val (labelBase+o.val) = (stage rows z (k+1) o).val
      rw [semantic]
      by_cases same : o = c
      · subst o; simp [c]
      · have hn : o.val ≠ k := fun hv => same (Fin.ext hv)
        rw [Function.update_of_ne (show labelBase+o.val ≠ labelBase+k by omega),Function.update_of_ne same,
          off _ (by omega)]
        exact oldView.labels o (by omega)
    · intro j
      change Function.update mid (labelBase+k) v.val (p.cacheAddr (binOrdinal z j).val) =
        cache rows (cellsBefore l.cells (k+1)) (stage rows z (k+1)) j
      have low := p.cacheAddr_lower seg (binOrdinal z j).val
      change l.cableMean ≤ _ at low
      rw [Function.update_of_ne (show p.cacheAddr (binOrdinal z j).val ≠ labelBase+k by omega),semantic,fixed]
      change pass.image old (p.Z^2+p.Z) (pass.addr (binOrdinal z j).val) = _
      rw [show p.Z = z+1 from hz]
      exact commit_image_cache rows s x c v pass old oldView.means
        (fun b => congrArg Prod.fst (incident b)) (fun b => congrArg Prod.snd (incident b))
        (fun _ _ eq => p.cacheAddr_injective seg eq) j
    · intro addr h₁ h₂
      rw [Function.update_of_ne (show addr ≠ labelBase+k by omega),off addr h₂]
      exact oldView.inputs addr h₁ h₂

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end
