-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0255x3
import OAI.Fused.B0208
import OAI.Fused.B0247
import OAI.Fused.B0234
import OAI.Fused.B0236x0

-- SOURCE OAI.Computability.BorderVNP.CellPacketEncode
section
/-! # End-to-end native serialization of the sparse generator input

The complete counted word loop accepts any contiguous source interval. It preserves
all surrounding memory and protected registers and returns the exact encoded bit
length in its destination cursor. Its cost is linear in the source word count
times the physical word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Physical source words, in the order in which the sparse generator parses them. -/
def Source (m : Memory w) (src : ℕ) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), readings m (src+i) = xs[i]

private theorem encoder_exact (e : Bool) (xs : List ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (endReg : readings s 15 = readings s 14 + xs.length)
    (input : Source m (readings s 14) xs)
    (separate : CompactWrite.Disjoint (readings s 14) xs.length (readings s 20) (tags e (packet xs)).length)
    (fit : readings s 20 + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m ((11*w+12)*xs.length+1)
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  induction xs generalizing s m with
  | nil =>
    have guard : ¬ s 14 < s 15 := show ¬ readings s 14 < readings s 15 by simp [endReg]
    rw [show packet [] = [] by rfl, tags_nil]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    apply loop_done guard
    exact ⟨fun _ _ _ _ _ => rfl, (Nat.add_zero _).symm,
      (Nat.add_zero _).symm,rfl⟩
  | cons a xs ih =>
    let src := readings s 14
    let dst := readings s 20
    let part := recordBits e a
    let suffix := tags e (packet xs)
    have total := packet_chunk e a xs
    rw [total,List.length_append] at fit separate
    change dst+(part.length+suffix.length) < 2^w at fit
    have read : readings m src = a := by
      have h := input 0 (by simp)
      change readings m (src+0) = a at h
      simpa only [Nat.add_zero] using h
    have fitSrc : src+xs.length+1 < 2^w := by
      have h := (endReg.symm.trans_lt (s 15).isLt)
      simpa [src,List.length_cons,Nat.add_assoc] using h
    have hguard : s 14 < s 15 := show readings s 14 < readings s 15 by rw [endReg]; simp
    have word := record_run (pub := pub) (macros := macros) e s m a read c
      (by change src+1 < 2^w; omega) (by change dst+part.length < 2^w; omega)
    have ha : a.bits.length ≤ w := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (read ▸ (m src).isLt)
    apply (loop_step (f := (11*w+12)*xs.length+1) hguard word
      (Q := Effect (.ofWords s m) (1+xs.length) (part++suffix)) ?_).mono
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · intro z h
      simpa only [total,List.length_cons,Nat.add_comm 1,part,suffix] using h
    · intro t mt h
      have src' : readings t 14 = src+1 := h.source
      have dst' : readings t 20 = dst+part.length := h.destination
      have mem : readings mt = putDigits (readings m) dst part := h.memory
      have sep : src+(xs.length+1) ≤ dst ∨ dst+(part.length+suffix.length) ≤ src := separate
      have sep' : CompactWrite.Disjoint (readings t 14) xs.length (readings t 20) suffix.length := by
        unfold CompactWrite.Disjoint
        omega
      have input' : Source mt (readings t 14) xs := by
        intro i hi
        have bound : readings t 14+i < dst ∨ dst+part.length ≤ readings t 14+i := by omega
        have a' := input (i+1) (by simpa using hi)
        rw [mem,putDigits_outside _ _ _ _ bound,src']
        simpa [src,Nat.add_assoc,Nat.add_comm 1] using a'
      have end' : readings t 15 = readings t 14+xs.length := by
        have h15 := h.fixed 15 (by decide) (by decide) (by decide) (by decide)
        change readings t 15 = readings s 15 at h15
        rw [h15,endReg,src']
        simp [src,Nat.add_assoc,Nat.add_comm 1]
      apply (ih t mt (h.fixed.constants c) end' input' sep' (by change readings t 20+suffix.length < 2^w; omega)).mono le_rfl
      intro z g
      exact h.append g

/-- The physical RAM encodes every scalar once with one bit iteration per canonical
binary digit. The enclosing form can be concatenated across chunks before emitting
the enclosing terminator and external-wire suffix. -/
theorem encoder_run (e : Bool) (xs : List ℕ) (src dst : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (source : readings s 14 = src)
    (endReg : readings s 15 = src+xs.length) (destination : readings s 20 = dst)
    (input : Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (tags e (packet xs)).length)
    (fit : dst + (tags e (packet xs)).length < 2^w) :
    BoundedRun pub macros (encoder e) s m (40*(xs.length+1)*(w+1))
      (Effect (.ofWords s m) xs.length (tags e (packet xs))) := by
  subst src dst
  exact (encoder_exact e xs s m c endReg input separate fit).mono (by nlinarith) fun _ h => h

/-- The natural memory effect is the physical writer's consecutive word image,
using one machine word of value zero or one per scratch digit. -/
theorem putDigits_eq_putWords (m : Memory w) (dst : ℕ) (bs : List Bool) (hw : 0 < w) :
    putDigits (readings m) dst bs =
      readings (putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [putDigits,List.map_cons,putWords]
    have hb : b.toNat < 2^w := by
      have h := Nat.one_lt_two_pow hw.ne'
      cases b <;> simp_all
    have update : Function.update (readings m) dst b.toNat =
        readings (Function.update m dst (DiagonalResidueRAM.word w b.toNat)) := by
      funext i
      by_cases h : i = dst
      · subst i; simp [readings, DiagonalResidueRAM.word_val w _ hb]
      · simp [readings,h]
    rw [update,ih]

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFinishSuffix
section
/-! # Terminating the sparse descriptor and appending the external input bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- After the final field marker, copy the separately addressed external bits verbatim. -/
def writeSuffix : Code := .seq CellPacketCopy.appendOne
  (.seq (.block [.copy 14 4, .binary .add 15 4 5]) (CellPacketCopy.copy false))

/-- Registers used by the enclosing cell dispatcher survive preparation of the external suffix. -/
def Controls (s t : Reg → ℕ) := ∀ i : Reg, i.val ≤ 9 → t i = s i

private theorem controls_of_fixed {s t : Reg → ℕ} (h : Fixed s t) : Controls s t := by
  intro i hi
  apply h <;> intro e <;> subst i <;> norm_num at hi

private theorem copy_setup (s : Bank w) (m : Memory w) (fit : readings s 4+readings s 5 < 2^w) :
    BoundedRun pub macros (.block [.copy 14 4, .binary .add 15 4 5]) s m 2 (fun z =>
      z.reg 14 = readings s 4 ∧ z.reg 15 = readings s 4+readings s 5 ∧
      (∀ j, j ≠ 14 → j ≠ 15 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let setup := Code.block [.copy 14 4, .binary .add 15 4 5]
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, fit]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords]
  intro j h14 h15
  simp [h14,h15]

/-- The source read is preserved across the terminator store. The native bit-copy loop
then leaves the enclosing marker and every external bit consecutively in shared memory. -/
theorem writeSuffix_run (s : Bank w) (m : Memory w) (ext : List Bool) (base cursor : ℕ)
    (c : Constants (readings s)) (sourceReg : readings s 4 = base)
    (lengthReg : readings s 5 = ext.length) (destReg : readings s 20 = cursor)
    (input : CompactWrite.Source m base ext)
    (apart : CompactWrite.Disjoint base ext.length cursor ([true]++ext).length)
    (srcFit : base+ext.length < 2^w) (dstFit : cursor+([true]++ext).length < 2^w) :
    BoundedRun pub macros writeSuffix s m (7*ext.length+5) (fun z =>
      Controls (readings s) z.reg ∧ z.reg 20 = cursor+([true]++ext).length ∧
      z.mem = putDigits (readings m) cursor ([true]++ext)) := by
  have length : ([true]++ext).length = 1+ext.length := by simp [Nat.add_comm]
  rw [length] at apart dstFit
  have init := CellPacketCopy.appendOne_run (pub := pub) (macros := macros) s m c (by omega)
  have run := init.seq (b := .seq (.block [.copy 14 4,.binary .add 15 4 5]) (CellPacketCopy.copy false))
    (t := 2+(7*ext.length+1)) (Q := fun z => Controls (readings s) z.reg ∧
      z.reg 20 = cursor+([true]++ext).length ∧ z.mem = putDigits (readings m) cursor ([true]++ext)) (by
      intro t mt h
      have base' : readings t 4 = base := (h.regs 4 (by decide)).trans sourceReg
      have len' : readings t 5 = ext.length := (h.regs 5 (by decide)).trans lengthReg
      have cur' : readings t 20 = cursor+1 := h.cursor.trans (congrArg (· + 1) destReg)
      have mem' : readings mt = putDigits (readings m) cursor [true] := by
        rw [← destReg]; exact h.mem
      have c' := h.effect.fixed.constants c
      apply (copy_setup (pub := pub) (macros := macros) t mt (by omega)).seq
        (b := CellPacketCopy.copy false) (t := 7*ext.length+1)
      rintro u mu ⟨h14,h15,regs,mem⟩
      have src : readings u 14 = base := h14.trans base'
      have cursor' : readings u 20 = cursor+1 := (regs 20 (by decide) (by decide)).trans cur'
      have stop : readings u 15 = readings u 14+ext.length := by
        change readings u 15 = readings t 4+readings t 5 at h15; omega
      have cu : Constants (readings u) :=
        ⟨(regs 0 (by decide) (by decide)).trans c'.1, (regs 1 (by decide) (by decide)).trans c'.2.1,
         (regs 18 (by decide) (by decide)).trans c'.2.2⟩
      have input' (i : Fin ext.length) : readings mu (readings u 14+i.val) = ext[i].toNat := by
        change readings mu = readings mt at mem
        rw [mem,mem',src,putDigits_outside]
        · exact input i i.isLt
        · have hi := i.isLt
          rcases apart with ha | ha <;> change _ < _ ∨ _ + 1 ≤ _ <;> omega
      have disj : readings u 14+ext.length ≤ readings u 20 ∨ readings u 20+ext.length ≤ readings u 14 := by
        rcases apart with ha | ha <;> omega
      apply (CellPacketCopy.copy_run (pub := pub) (macros := macros) false u mu ext cu stop input' disj
        (by change readings u 20+ext.length < 2^w; omega)).mono le_rfl
      rintro z ⟨fixed,_,dest,mz⟩
      constructor
      · intro i hi
        have n14 : i ≠ 14 := by intro eq; subst i; norm_num at hi
        have n15 : i ≠ 15 := by intro eq; subst i; norm_num at hi
        exact ((controls_of_fixed fixed i hi).trans (regs i n14 n15)).trans
          (controls_of_fixed h.effect.fixed i hi)
      constructor
      · change z.reg 20 = readings u 20+ext.length at dest
        rw [length]; omega
      · change z.mem = putDigits (readings mu) (readings u 20) ext at mz
        change readings mu = readings mt at mem
        rw [putDigits_append, ← mem', ← mem, show [true].length = 1 by rfl, ← cursor', mz])
  exact run.mono (by omega) fun _ h => h

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExterior
section
/-! # Sparse external inputs for a private call on the dense sewn cell layout

A fragment names its logical position, physical RAM source and the contiguous
bits received there. The private decoder inserts zeros between fragments. The
report tail follows the supplied bank and is transported verbatim, so its last
count words remain available to the independent finite-field scalar read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open RationalHitting.StackLanguage VPVNP.BurstRAM

/-- A true interval of a cell's supplied bank. The native descriptor is exactly
the triple consisting of the relative logical start, physical source and width. -/
structure Span where
  /-- Relative index of the first logical bit. -/
  start : ℕ
  /-- Absolute RAM address at which the received interval begins. -/
  source : ℕ
  /-- The contiguous bit values at the source address. -/
  bits : List Bool
  deriving DecidableEq

/-- Exclusive dense logical endpoint. -/
def Span.stop (s : Span) := s.start+s.bits.length

/-- Three physical scalar words in the chronological source table. -/
def Span.words (s : Span) := [s.start,s.source,s.bits.length]

/-- The dense bank and its physical source agree on every listed bit. -/
def Span.Reads {w : ℕ} (s : Span) (m : Memory w) := CompactWrite.Source m s.source s.bits

/-- All intervals are ordered and disjoint and lie within the logical extent. -/
def Ordered (width : ℕ) : ℕ → List Span → Prop
  | pos,[] => pos ≤ width
  | pos,s::ss => pos ≤ s.start ∧ Ordered width s.stop ss

/-- The compact field uses one marker and two prefix-free words per live
interval. The final marker introduces the trailing zero length and raw report bits. -/
def encode (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => false :: (codeWord (width-pos).bits ++ tail)
  | pos,s::ss => true :: (codeWord (s.start-pos).bits ++ codeWord s.bits ++ encode width tail s.stop ss)

/-- Private restoration of the supplied slots, in the unchanged logical slot order. -/
def expand (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => List.replicate (width-pos) false ++ tail
  | pos,s::ss => List.replicate (s.start-pos) false ++ s.bits ++ expand width tail s.stop ss

/-- The zero-filled supplied interval has exactly the declared logical length. -/
theorem expand_length {width pos : ℕ} (tail : List Bool) (ss : List Span) (ordered : Ordered width pos ss) :
    pos+(expand width tail pos ss).length=width+tail.length := by
  induction ss generalizing pos with
  | nil => simp only [expand,List.length_append,List.length_replicate]; change pos ≤ width at ordered; omega
  | cons s ss ih =>
    have h := ih ordered.2
    simp only [expand,List.length_append,List.length_replicate,Span.stop] at h ⊢
    have := ordered.1
    omega

/-- Only addressed live bits, the true report tail and the word-sized interval
boundaries are read or written by the exterior serialization pass. -/
theorem encode_length {w width pos : ℕ} (tail : List Bool) (ss : List Span)
    (ordered : Ordered width pos ss) (fit : width < 2^w) :
    (encode width tail pos ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun s => s.bits.length)).sum+tail.length := by
  have finish (p : ℕ) (rows : List Span) (h : Ordered width p rows) : p ≤ width := by
    induction rows generalizing p with
    | nil => exact h
    | cons s ss ih => exact h.1.trans ((Nat.le_add_right ..).trans (ih _ h.2))
  have bitWidth (x : ℕ) (hx : x ≤ width) : x.bits.length ≤ w :=
    Nat.size_eq_bits_len x ▸ Nat.size_le.mpr (hx.trans_lt fit)
  induction ss generalizing pos with
  | nil =>
    have gap := bitWidth (width-pos) (Nat.sub_le ..)
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.length_nil,List.map_nil,List.sum_nil]
    omega
  | cons s ss ih =>
    have more := ih ordered.2
    have gap := bitWidth (s.start-pos) ((Nat.sub_le ..).trans ((Nat.le_add_right ..).trans (finish _ _ ordered.2)))
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.map_cons,List.sum_cons]
    rw [Nat.mul_succ]
    omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNative
section
/-! # Native serialization of a cell's sorted live exterior intervals

Registers 21 and 22 delimit the consecutive three-word descriptors. Register
23 holds the logical supplied width, registers 24 and 25 delimit the report
tail by base and length, and register 20 addresses the next output bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode

/-- The quotient loop writes a prefix-free gap count in little-endian order. -/
def gap : Code := .seq (.whileLt 0 16 (digit false)) CellPacketCopy.appendOne

/-- The live data is a prefix-free word even when it is empty. -/
def value : Code := .seq (CellPacketCopy.copy true) CellPacketCopy.appendOne

/-- Read one actual descriptor, determine the gap since the previous interval,
advance the descriptor address, and remember the new exclusive logical end. -/
def loadSpan : Code := .block [.load 27 21,.binary .add 21 21 1,.load 14 21,
  .binary .add 21 21 1,.load 28 21,.binary .add 21 21 1,.binary .add 15 14 28,
  .binary .sub 16 27 26,.binary .add 26 27 28]

/-- Emit one continuation marker, one gap and one actual live interval. -/
def span : Code := .seq loadSpan (.seq (emit false 1) (.seq gap value))

/-- Address the raw report tail and compute the final gap count. -/
def loadTail : Code := .block [.copy 14 24,.binary .add 15 24 25,.binary .sub 16 23 26]

/-- Terminate the interval list and transport the report bits in their original order. -/
def finish : Code := .seq loadTail (.seq (emit false 0) (.seq gap (CellPacketCopy.copy false)))

/-- Initialize the constants and empty logical prefix. -/
def initRegs : Code := .block [.constant 0 0,.constant 1 1,.constant 18 2,.constant 26 0]

/-- The complete exterior pass for one owned cell. -/
def write : Code := .seq initRegs (.seq (.whileLt 21 22 span) finish)

/-- The writer returns to its caller and performs ordinary unsigned steps only. -/
theorem ordinary : write.deterministic=true ∧ write.withoutAccept=true := by decide

/-- The outer scan can retain all of its state in the upper registers. -/
theorem keeps_high : ∀ j : Reg, 40 ≤ j.val → write.keeps j=true := by decide

/-- Exact effect of appending an uncompressed list of encoded output bits. -/
structure Output (input : NatState) (bits : List Bool) (z : NatState) : Prop where
  /-- Exclusive write position. -/
  cursor : z.reg 20 = input.reg 20 + bits.length
  /-- All of shared memory, including preservation outside the output interval. -/
  memory : z.mem = putDigits input.mem (input.reg 20) bits

theorem Output.append {u v z : NatState} {bs cs : List Bool} (hu : Output u bs v)
    (hv : Output v cs z) : Output u (bs++cs) z :=
  ⟨by rw [hv.cursor,hu.cursor,List.length_append,Nat.add_assoc],
   by rw [hv.memory,hu.memory,hu.cursor,putDigits_append]⟩

/-- The output interval remains disjoint from a later source interval when it
is split into a prefix and a suffix. -/
theorem split_apart {a n b k l : ℕ} (h : CompactWrite.Disjoint a n b (k+l)) :
    CompactWrite.Disjoint a n b k ∧ CompactWrite.Disjoint a n (b+k) l := by
  rcases h with h | h
  · exact ⟨Or.inl h,Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

/-- Source words in a disjoint interval survive every emitted prefix. -/
theorem Output.unchanged {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n i : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (hi : i<n) :
    z.mem (a+i)=u.mem (a+i) := by
  rw [effect.memory,putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorPrivate
section
/-! # Fixed private stack instructions for restoring omitted external zeros -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)
open private value_bits from OAI.Fused.B0247

private def emptyCounters : Fin 3 → List Bool := fun _ => []

private abbrev ready (src out : List Bool) := bank src out emptyCounters

private theorem replaceInput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .input xs = bank xs out ct := by
  funext r; cases r <;> rfl

private theorem replaceOutput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .output xs = bank src xs ct := by
  funext r; cases r <;> rfl

private def readWord (dst : Register) : Program Register :=
  .seq (.push .input true) (readScalarCode dst (fun b => [b]))

private theorem readWord_run (dst : Register) (hi : dst ≠ .input) (hc : dst ≠ .control)
    (word rest acc : List Bool) (ct : Fin 3 → List Bool) :
    ∃ c ≤ 7*(word.length+1)+1, ExactQuantumFactoring.BitStackProgram.Runs (readWord dst) (bank (codeWord word++rest) acc ct)
      (Function.update (bank rest acc ct) dst (word.reverse++bank rest acc ct dst)) c := by
  let start := bank (codeWord word++rest) acc ct
  have first := ExactQuantumFactoring.BitStackProgram.Runs.push start Register.input true
  change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update start .input (true::(codeWord word++rest))) 1 at first
  rw [replaceInput] at first
  obtain ⟨t,ht,run⟩ := readScalarCode_runs (bank (true::(codeWord word++rest)) acc ct) dst hi hc
    (fun b => [b]) word rest rfl rfl
  rw [replaceInput] at run
  have same : bank (true::(codeWord word++rest)) acc ct dst = bank rest acc ct dst := by
    cases dst <;> simp_all [bank]
  have singleton (xs : List Bool) : (xs.flatMap (fun b => [b])) = xs := by
    induction xs with | nil => rfl | cons b xs ih => simp [ih]
  rw [singleton,same] at run
  exact ⟨t+1,by simpa using Nat.add_le_add_right ht 1,ExactQuantumFactoring.BitStackProgram.Runs.seq first run⟩

private def zeros : Program Register := .loop (.counter 0) (.push .output false) (.push .output false)

private theorem zeros_run (n : ℕ) (src acc : List Bool) :
    ExactQuantumFactoring.BitStackProgram.Runs zeros (bank src acc (Function.update emptyCounters 0 (List.replicate n true)))
      (ready src (List.replicate n false++acc)) (2*n+1) := by
  induction n generalizing acc with
  | zero =>
    simpa only [zeros,Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append,show Function.update emptyCounters 0 []=emptyCounters from
      Function.update_eq_self ..] using (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (p:=.push Register.output false) (q:=.push Register.output false)
      (show ready src acc (.counter 0)=[] from rfl))
  | succ n ih =>
    let ct := Function.update emptyCounters 0 (List.replicate n true)
    let start := bank src acc (Function.update emptyCounters 0 (List.replicate (n+1) true))
    have hs : start (.counter 0)=true::List.replicate n true := by simp [start,bank,List.replicate_succ]
    have ht : Function.update start (.counter 0) (List.replicate n true) = bank src acc ct := by
      funext r
      cases r <;> simp [start,bank,ct,Function.update]
      split <;> simp_all
    have pushed := ExactQuantumFactoring.BitStackProgram.Runs.push (bank src acc ct) Register.output false
    rw [show false::bank src acc ct .output=false::acc from rfl,replaceOutput] at pushed
    have next := ih (false::acc)
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=.push Register.output false) hs (ht.symm ▸ pushed) next
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
    simpa only [zeros,start,List.replicate_succ',List.append_assoc,List.singleton_append] using loop

/-- Consume the framed binary gap and append that many zero bits to the private
reversed dense bank. Its work may depend on the restored size. -/
def gap : Program Register := .seq (readWord .digits) (.seq (countCode 0) zeros)

theorem gap_run (n : ℕ) (rest acc : List Bool) :
    ∃ t ≤ 32*(n+1)^2, ExactQuantumFactoring.BitStackProgram.Runs gap (ready (codeWord n.bits++rest) acc)
      (ready rest (List.replicate n false++acc)) t := by
  obtain ⟨c,hc,read⟩ := readWord_run .digits (by decide) (by decide) n.bits rest acc emptyCounters
  simp only [bank,List.append_nil] at read
  obtain ⟨t,ht,ct⟩ := countCode_runs 0 n rest acc emptyCounters rfl
  have run := ExactQuantumFactoring.BitStackProgram.Runs.seq read (ExactQuantumFactoring.BitStackProgram.Runs.seq ct (zeros_run n rest acc))
  have size : n.bits.length ≤ n := (value_bits n).2
  exact ⟨_,by nlinarith only [hc,ht,size,Nat.zero_le (n^2)],run⟩

private def live : Program Register := .seq gap (readWord .output)
private def last : Program Register := .seq gap (reverseMove .input .output)

/-- Consume live fragments until the final trailing-zero marker. The remaining
raw report suffix is moved verbatim, and all temporary counters are cleared. -/
def scan : Program Register := .loop .input last live

/-- Actual private cost allowance, including the final raw-report move. -/
def cost (width : ℕ) (tail : List Bool) : ℕ → List Span → ℕ
  | pos,[] => 32*((width-pos)+1)^2+2*tail.length+3
  | pos,s::ss => 32*((s.start-pos)+1)^2+7*(s.bits.length+1)+2+cost width tail s.stop ss

/-- Exact returned stack for every legitimate sparse input. Each code word is
parsed in sequence. No private data or checked multiplicity is guessed here. -/
theorem scan_run (width : ℕ) (tail : List Bool) (ss : List Span) (pos : ℕ) (acc : List Bool) :
    ∃ t ≤ cost width tail pos ss, ExactQuantumFactoring.BitStackProgram.Runs scan (ready (encode width tail pos ss) acc)
      (ready [] ((expand width tail pos ss).reverse++acc)) t := by
  induction ss generalizing pos acc with
  | nil =>
    obtain ⟨c,hc,r⟩ := gap_run (width-pos) tail acc
    let acc' := List.replicate (width-pos) false++acc
    have rev := reverseMove_runs Register.input Register.output (by decide) (ready tail acc')
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (Function.update (ready tail acc') .input []) .output (tail.reverse++acc'))
      (2*tail.length+1) at rev
    rw [replaceInput,replaceOutput] at rev
    have rlast := ExactQuantumFactoring.BitStackProgram.Runs.seq r rev
    let rest := codeWord (width-pos).bits++tail
    have popped : Function.update (ready (encode width tail pos []) acc) .input rest = ready rest acc := replaceInput ..
    have body : ExactQuantumFactoring.BitStackProgram.Runs last
        (Function.update (ready (encode width tail pos []) acc) .input rest) (ready [] (tail.reverse++acc')) (2*tail.length+1+c) := by
      rw [popped]; exact rlast
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_false (q:=live)
      (show ready (encode width tail pos []) acc .input=false::rest from rfl)
      body (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (show ready [] (tail.reverse++acc') .input=[] from rfl))
    refine ⟨1+(2*tail.length+1+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,last,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,acc'] using loop
  | cons s ss ih =>
    let rem := encode width tail s.stop ss
    let a' := List.replicate (s.start-pos) false++acc
    obtain ⟨c,hc,r⟩ := gap_run (s.start-pos) (codeWord s.bits++rem) acc
    obtain ⟨u,hu,copy⟩ := readWord_run .output (by decide) (by decide) s.bits rem a' emptyCounters
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (ready rem a') .output (s.bits.reverse++a')) u at copy
    rw [replaceOutput] at copy
    obtain ⟨v,hv,again⟩ := ih s.stop (s.bits.reverse++a')
    let rest := codeWord (s.start-pos).bits++(codeWord s.bits++rem)
    have popped : Function.update (ready (encode width tail pos (s::ss)) acc) .input rest = ready rest acc :=
      replaceInput ..
    have begin : ready (encode width tail pos (s::ss)) acc .input = true::rest := by simp [encode,rem,rest,List.append_assoc,ready,bank]
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=last) begin (popped.symm ▸ ExactQuantumFactoring.BitStackProgram.Runs.seq r copy) again
    refine ⟨v+(u+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,live,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,a'] using loop

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFinishPack
section
/-! # Packing the completed sparse envelope on the physical RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The unframed external suffix follows the self-delimiting command packet. -/
def envelope (p ext : List Bool) := codeWord p ++ ext

/-- Splitting the scratch interval at the cursor reached by the chunk loop. -/
theorem envelope_eq (p ext : List Bool) : envelope p ext = pairWord p ++ ([true]++ext) := by
  simp only [envelope,codeWord_pair,List.append_assoc]

/-- Scratch cells occupied by the marker and external assignments after the chunk loop. -/
def suffixMemory (m : Memory w) (cursor : ℕ) (ext : List Bool) : Memory w :=
  putWords m cursor (([true]++ext).map fun b => DiagonalResidueRAM.word w b.toNat)

/-- Join an already initialized bit interval to the chronological suffix stores. -/
theorem source_append_stores {m m' : Memory w} (src : ℕ) (xs ys : List Bool)
    (left : CompactWrite.Source m src xs)
    (right : readings m' = putDigits (readings m) (src+xs.length) ys) :
    CompactWrite.Source m' src (xs++ys) := by
  intro i hi
  change readings m' (src+i) = _
  rw [right]
  by_cases h : i < xs.length
  · rw [putDigits_outside _ _ _ _ (Or.inl (by omega)),List.getElem_append_left h]
    exact left i h
  · have hi' : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    rw [show src+i = src+xs.length+(i-xs.length) by omega, List.getElem_append_right (by omega)]
    exact putDigits_read _ _ _ ⟨i-xs.length,hi'⟩

/-- Fill the four compact-writer input registers from the enclosing packet controls. -/
def packSetup : Code := .block [.copy 2 8, .copy 3 6, .binary .sub 4 20 6, .copy 5 7]

private theorem packSetup_run (s : Bank w) (m : Memory w) (src dst n : ℕ)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+n) :
    BoundedRun pub macros packSetup s m 4 (fun z =>
      z.reg 2 = w ∧ z.reg 3 = src ∧ z.reg 4 = n ∧ z.reg 5 = dst ∧ z.mem = readings m) := by
  have safe : packSetup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [packSetup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat, Code.safeReadOnly, addressOpFits, NatState.ofWords, source, cursor]
  apply (packSetup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [packSetup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords, width,source,destination,cursor]

/-- The native packed-word writer retains the width, payload size and final burst base. -/
theorem pack_run (s : Bank w) (m : Memory w) (src dst : ℕ) (bs : List Bool) (hw : 0 < w)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+bs.length) (digits : CompactWrite.Source m src bs)
    (apart : CompactWrite.Disjoint src bs.length dst (CompactFrame.pack w bs).length)
    (srcFit : src+bs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bs).length ≤ 2^w) :
    BoundedRun pub macros (.seq packSetup CompactWrite.writer) s m
      (4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bs.length+2)) (fun z =>
        z.reg 2 = w ∧ z.reg 4 = bs.length ∧ z.reg 5 = dst ∧
        z.mem = readings (putWords m dst (CompactFrame.pack w bs))) := by
  apply (packSetup_run (pub := pub) (macros := macros) s m src dst bs.length width source destination cursor).seq
  rintro t mt ⟨h2,h3,h4,h5,hm⟩
  have memory : mt = m := funext fun i => Fin.ext (congrFun hm i)
  subst mt
  obtain ⟨es,v,r,cost⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) t m bs hw
    h2 h3 h4 h5 digits apart srcFit dstFit
  exact ⟨es,v,_,r,cost,(congrArg Fin.val (r.keepsReg (k := 2) (by decide))).trans h2,
    (congrArg Fin.val (r.keepsReg (k := 4) (by decide))).trans h4,
    (congrArg Fin.val (r.keepsReg (k := 5) (by decide))).trans h5,rfl⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFinish
section
/-! # Exact packed argument and length for a native private-cell call

The chunk loop has written the tagged packet bits up to its cursor. This final
code appends the field terminator and external input, packs the complete payload,
and returns its actual word address and count in registers 5 and 15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Final native instructions for a packed private call. -/
def finish : Code := .seq writeSuffix (.seq (.seq packSetup CompactWrite.writer) countBurst)

/-- Registers above the two source and destination workspaces survive the complete
finishing pass, so the enclosing cell traversal may keep its counters there. -/
theorem finish_keeps_upper : ∀ i : Reg, 21 ≤ i.val → finish.keeps i = true := by decide

/-- Tick allowance for suffix stores, packing, and returning the word count. -/
def finishCost (p ext : List Bool) : ℕ :=
  7*ext.length+5 + ((4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*(envelope p ext).length+2))+9)

/-- The complete finishing pass is linear in the true packet and external-bit lengths. -/
theorem finishCost_le (p ext : List Bool) : finishCost p ext ≤ 100*(p.length+ext.length+1) := by
  have s : CompactWrite.setup.slots = 7 := by decide
  have t : CompactWrite.step.slots ≤ 45 := by decide
  unfold finishCost
  simp only [s,envelope,List.length_append,codeWord_length]
  nlinarith only [Nat.mul_le_mul_left (2*p.length+1+ext.length) t]

/-- Memory and returned burst registers after completing the scratch payload. -/
theorem finish_run (s : Bank w) (m : Memory w) (p ext : List Bool) (extBase scratch burst : ℕ)
    (hw : 0 < w) (c : Constants (readings s))
    (h4 : readings s 4 = extBase) (h5 : readings s 5 = ext.length) (h6 : readings s 6 = scratch)
    (h7 : readings s 7 = burst) (h8 : readings s 8 = w)
    (h20 : readings s 20 = scratch+(pairWord p).length)
    (prefixBits : CompactWrite.Source m scratch (pairWord p))
    (extBits : CompactWrite.Source m extBase ext)
    (suffixApart : CompactWrite.Disjoint extBase ext.length (scratch+(pairWord p).length) ([true]++ext).length)
    (burstApart : CompactWrite.Disjoint scratch (envelope p ext).length burst (CompactFrame.pack w (envelope p ext)).length)
    (srcFit : extBase+ext.length < 2^w) (scratchFit : scratch+(envelope p ext).length < 2^w)
    (burstFit : burst+(CompactFrame.pack w (envelope p ext)).length ≤ 2^w)
    (countFit : (CompactFrame.pack w (envelope p ext)).length < 2^w) :
    BoundedRun pub macros finish s m (finishCost p ext) (fun z =>
      z.reg 5 = burst ∧ z.reg 15 = (CompactFrame.pack w (envelope p ext)).length ∧
      z.mem = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
        burst (CompactFrame.pack w (envelope p ext)))) := by
  let cursor := scratch+(pairWord p).length
  have length : cursor+([true]++ext).length = scratch+(envelope p ext).length := by
    simp only [cursor,envelope_eq,List.length_append,Nat.add_assoc]
  have suffix := writeSuffix_run (pub := pub) (macros := macros) s m ext extBase cursor c h4 h5 h20 extBits
    suffixApart srcFit (length ▸ scratchFit)
  apply suffix.seq
  rintro t mt ⟨regs,cur,hm⟩
  have filled : mt = suffixMemory m cursor ext := by
    apply funext
    intro i
    apply Fin.ext
    exact congrFun (hm.trans (putDigits_eq_putWords m cursor ([true]++ext) hw)) i
  have src : CompactWrite.Source mt scratch (envelope p ext) := by
    rw [envelope_eq]
    exact source_append_stores scratch (pairWord p) ([true]++ext) prefixBits hm
  have packed := pack_run (pub := pub) (macros := macros) t mt scratch burst (envelope p ext) hw
    ((regs 8 (by decide)).trans h8) ((regs 6 (by decide)).trans h6) ((regs 7 (by decide)).trans h7)
    (cur.trans length) src burstApart scratchFit.le burstFit
  apply packed.seq
  rintro u mu ⟨width,len,base,mem⟩
  apply (countBurst_run (pub := pub) (macros := macros) u mu (envelope p ext) hw width len countFit).mono le_rfl
  rintro z ⟨n,b,memory⟩
  exact ⟨b.trans base,n,memory.trans (filled ▸ mem)⟩

/-- A private call through the returned registers reads exactly the canonical packed payload. -/
theorem finish_burst {s : Bank w} {mt m : Memory w} (p ext : List Bool) (scratch burst : ℕ)
    (base : readings s 5 = burst) (count : readings s 15 = (CompactFrame.pack w (envelope p ext)).length)
    (mem : readings mt = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
      burst (CompactFrame.pack w (envelope p ext)))) :
    TeamRAM.previous mt (.burst (s 5).val (s 15).val) = CompactFrame.pack w (envelope p ext) := by
  have h : mt = _ := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous mt (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,h,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end
