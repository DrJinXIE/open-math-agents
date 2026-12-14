-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.RoutingISACompactWriteLoop
import OAI.Fused.B0233x0
import OAI.Fused.B0221
import OAI.Fused.B0235x1

-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWrite
section
/-!
# Native compact descriptor writer

The counted loop packs the payload into consecutive little-endian words. One
final store supplies the zero terminator and padding, including the case where
the payload ends exactly on a word boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM Packing.Directory.ISA

variable {w src dst : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem setup_run (s : Bank w) (m : Memory w) (N : ℕ) (words : ℕ → ℕ)
    (hw : 0 < w) (width : readings s 2 = w) (source : readings s 3 = src)
    (length : readings s 4 = N) (destination : readings s 5 = dst) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      Ready w src N dst 0 z ∧ At w dst words (readings m) 0 z) := by
  have one : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor <;> constructor <;>
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, width, source, length, destination]
  · omega
  · funext a
    simp [image]

private theorem image_eq_putWords (m : Memory w) (xs : List (Word w)) (dst : ℕ) :
    image (fun i => (xs[i]?.getD 0).val) (readings m) dst xs.length =
      readings (putWords m dst xs) := by
  funext a
  by_cases ha : dst ≤ a ∧ a-dst < xs.length
  · let i : Fin xs.length := ⟨a-dst, ha.2⟩
    have eq : dst + i.val = a := Nat.add_sub_of_le ha.1
    have hv := putWords_read m dst xs i
    rw [eq] at hv
    simp [image, readings, ha, hv, i]
  · simp [image, ha, readings, putWords_outside m dst a xs (by omega)]

private theorem finish_run (xs : List Bool) (original : Memory w) (hw : 0 < w)
    (s : Bank w) (m : Memory w)
    (h : At w dst (targetWords w xs) (readings original) (2*xs.length) (.ofWords s m)) :
    BoundedRun pub macros (.store 7 9) s m 1
      (fun z => z.mem = readings (putWords original dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let j := 2*xs.length
  have full : targetWords w xs (j/w) % 2^(j%w) = targetWords w xs (j/w) :=
    CompactFrame.last_partial hw xs
  have len : j/w+1 = (CompactFrame.pack w xs).length := by
    rw [CompactFrame.length_pack, ← CompactFrame.wordCount, CompactFrame.wordCount_terminator hw]
  apply ((Code.store 7 9).runFixed pub macros s m trivial).mono le_rfl
  rintro _ rfl
  refine ⟨?_,h.address⟩
  change Function.update (NatState.ofWords s m).mem ((NatState.ofWords s m).reg 7)
    ((NatState.ofWords s m).reg 9) = _
  rw [h.memory, h.address, h.value, full, image_succ, len]
  exact image_eq_putWords ..

/-- Starting from the four caller registers, the complete physical program writes
the exact packed descriptor and preserves every other address. -/
theorem writer_run_cursor (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let I (i : ℕ) (z : NatState) :=
    Ready w src xs.length dst i z ∧ At w dst (targetWords w xs) (readings m) (2*i) z
  have start : BoundedRun pub macros setup s m setup.slots (I 0) := by
    simpa only [I, Nat.mul_zero] using
      setup_run (pub := pub) (macros := macros) s m xs.length (targetWords w xs) hw width base length destination
  have each (i : ℕ) (hi : i < xs.length) (u : Bank w) (mu : Memory w) (h : I i (.ofWords u mu)) :=
    step_run (pub := pub) (macros := macros) xs m hw hi source separate srcFit dstFit h.1 h.2
  have loop (u : Bank w) (mu : Memory w) (h : I 0 (.ofWords u mu)) :=
    run_counted_loop pub macros 6 4 step xs.length step.slots I
      (fun _ _ h => ⟨h.1.index,h.1.length⟩) each 0 (Nat.zero_le _) u mu h
  have run := start.seq fun u mu h => (loop u mu h).seq fun t mt ht =>
    finish_run xs m hw t mt ht.2
  exact run.mono (by rw [Nat.sub_zero, Nat.mul_comm xs.length]; omega) (fun _ h => h)

/-- The packed-word memory after running the complete physical writer. -/
theorem writer_run (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs))) := by
  exact (writer_run_cursor s m xs hw width base length destination source separate srcFit dstFit).mono le_rfl
    (fun _ h => h.1)

/-- The actual returned word memory is the chronological store of the packed array. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    ∃ es t, Runs pub macros writer s m es t (putWords m dst (CompactFrame.pack w xs)) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 := by
  obtain ⟨es,t,mt,run,cost,mem⟩ :=
    writer_run (pub := pub) (macros := macros) s m xs hw width base length destination source separate srcFit dstFit
  have exactMemory : mt = putWords m dst (CompactFrame.pack w xs) :=
    funext fun i => Fin.ext (congrFun mem i)
  exact ⟨es,t,exactMemory ▸ run,cost⟩

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWriteBurst
section
/-! # Fetching the packed descriptor written by the outer RAM

A directory entry names the first written word and the actual compact word count.
When its pointer and length fields are separate from the output interval, both
survive the stores and the native burst delivers exactly the new descriptor words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM CellDispatch Packing.Directory.ISA

variable {w : ℕ}

/-- A contiguous native read of a word interval recovers the data written into that interval. -/
theorem previous_putWords (m : Memory w) (dst : ℕ) (xs : List (Word w)) :
    TeamRAM.previous (putWords m dst xs) (.burst dst xs.length) = xs := by
  change List.ofFn (fun j : Fin xs.length => putWords m dst xs (dst+j.val)) = xs
  simp_rw [putWords_read]
  exact List.ofFn_getElem ..

/-- The actual physical argument read of the specified directory row yields the canonical
packed payload. Only the pointer and word count need to be outside the write interval. -/
theorem row_burst_written (f : Frame) (m : Memory w) (i dst : ℕ) (xs : List Bool)
    (pointer : (m (f.address i+1)).val = dst)
    (count : (m (f.address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [f.address i+1, f.address i+2], a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    let mt := putWords m dst (CompactFrame.pack w xs)
    TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w xs := by
  dsimp only
  rw [Frame.burst, putWords_outside _ _ _ _ (apart _ (by simp)),
    putWords_outside _ _ _ _ (apart _ (by simp)), pointer, count, previous_putWords]

/-- A live writer execution prepares the argument consumed by the actual indexed cell
call, keeping the public frame and the row's recorded owner intact. -/
theorem writer_row {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {src dst : ℕ}
    (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w)
    (i : ℕ) (pointer : (m ((Frame.ofMemory pub m).address i+1)).val = dst)
    (count : (m ((Frame.ofMemory pub m).address i+2)).val = (CompactFrame.pack w xs).length)
    (apart : ∀ a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,(Frame.ofMemory pub m).address i,
      (Frame.ofMemory pub m).address i+1,(Frame.ofMemory pub m).address i+2],
      a < dst ∨ dst+(CompactFrame.pack w xs).length ≤ a) :
    ∃ es t mt, Runs pub macros writer s m es t mt ∧
      traceCost es ≤ setup.slots+(step.slots+1)*xs.length+2 ∧
      Frame.ofMemory pub mt = Frame.ofMemory pub m ∧
      mt ((Frame.ofMemory pub mt).address i) = m ((Frame.ofMemory pub m).address i) ∧
      TeamRAM.previous mt ((Frame.ofMemory pub mt).burst mt i) = CompactFrame.pack w xs := by
  let f := Frame.ofMemory pub m
  let mt := putWords m dst (CompactFrame.pack w xs)
  have stay (a : ℕ) (ha : a ∈ [(pub 0).val,(pub 0).val+14,(pub 0).val+15,
      f.address i,f.address i+1,f.address i+2]) : mt a = m a :=
    putWords_outside _ _ _ _ (apart a ha)
  have frame : Frame.ofMemory pub mt = f := by
    unfold f Frame.ofMemory
    rw [stay _ (by simp), stay _ (by simp), stay _ (by simp)]
  obtain ⟨es,t,run,cost⟩ := writer_runs (pub := pub) (macros := macros) s m xs hw width
    base length destination source separate srcFit dstFit
  refine ⟨es,t,mt,run,cost,frame,?_,?_⟩
  · rw [frame]
    exact stay _ (by simp)
  · rw [frame]
    apply row_burst_written f m i dst xs pointer count
    intro a ha
    exact apart a (by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using
      (Or.inr (Or.inr (Or.inr (Or.inr ha)))))

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeModel
section
/-! # Native encoding of the natural-word sparse directory

The source is a consecutive interval of machine words. Register 14 addresses the next
source word, 15 is its exclusive end, and 20 addresses the next output digit. The
generator reads a one record marker, zero-tagged little-endian digits, and a one
terminator per word. The optional enclosing word adds a zero tag to every emitted
packet bit. All loops and memory operations are physical team instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open RationalHitting.StackLanguage

/-- Sparse bitstream consumed by the generator's record scanner. -/
def packet (words : List ℕ) : List Bool := CellMacro.Generator.records (words.map Nat.bits)

/-- An enclosing self-delimiting field inserts a zero before every payload bit. -/
def tags (enclosed : Bool) (bs : List Bool) : List Bool :=
  if enclosed then pairWord bs else bs

@[simp] theorem tags_nil (enclosed : Bool) : tags enclosed [] = [] := by cases enclosed <;> rfl

@[simp] theorem tags_append (enclosed : Bool) (xs ys : List Bool) :
    tags enclosed (xs ++ ys) = tags enclosed xs ++ tags enclosed ys := by cases enclosed <;> simp [tags]

/-- The optional outer framing multiplies the number of scratch cells by at most two. -/
theorem tags_length (enclosed : Bool) (bs : List Bool) :
    (tags enclosed bs).length = (if enclosed then 2 else 1)*bs.length := by
  cases enclosed
  · simp [tags]
  · have h := codeWord_length bs
    rw [codeWord_pair, List.length_append] at h
    simp only [tags, ite_true]
    simpa using (by simp at h; omega : (pairWord bs).length = 2*bs.length)

/-- One complete sparse record consists of its iteration marker and framed scalar. -/
theorem packet_cons (a : ℕ) (rest : List ℕ) :
    packet (a::rest) = [true] ++ pairWord a.bits ++ [true] ++ packet rest := by
  simp [packet, CellMacro.Generator.records, codeWord_pair]

/-- Each scalar in a physical source occupies at most twice the machine width plus two bits. -/
theorem packet_length_le {w : ℕ} (xs : List ℕ) (h : ∀ a ∈ xs, a < 2^w) :
    (packet xs).length ≤ xs.length*(2*w+2) := by
  induction xs with
  | nil => simp [packet, CellMacro.Generator.records]
  | cons a xs ih =>
    have ha := Nat.size_le.mpr (h a List.mem_cons_self)
    rw [← Nat.size_eq_bits_len] at ha
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change (true :: (codeWord a.bits ++ packet xs)).length ≤ _
    simp only [List.length_cons, List.length_append, codeWord_length]
    rw [Nat.add_mul, one_mul]
    omega

/-- Chronological stores of Boolean-valued machine words in shared memory. -/
def putDigits (m : ℕ → ℕ) (dst : ℕ) : List Bool → ℕ → ℕ
  | [] => m
  | b :: bs => putDigits (Function.update m dst b.toNat) (dst+1) bs

/-- Consecutive runs of the writer concatenate their bitstreams. -/
theorem putDigits_append (m : ℕ → ℕ) (dst : ℕ) (xs ys : List Bool) :
    putDigits m dst (xs++ys) = putDigits (putDigits m dst xs) (dst+xs.length) ys := by
  induction xs generalizing m dst with
  | nil => simp [putDigits]
  | cons b xs ih => simp only [List.cons_append, putDigits, List.length_cons, ih]; congr 1; omega

/-- The encoder preserves every address outside its output interval. -/
theorem putDigits_outside (m : ℕ → ℕ) (dst j : ℕ) (bs : List Bool)
    (outside : j < dst ∨ dst+bs.length ≤ j) : putDigits m dst bs j = m j := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at outside
    rw [putDigits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ dst)]

/-- The output interval reads back the original Boolean digits in order. -/
theorem putDigits_read (m : ℕ → ℕ) (dst : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putDigits m dst bs (dst+i) = bs[i].toNat := by
  induction bs generalizing m dst with
  | nil => exact i.elim0
  | cons b bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putDigits]
      rw [putDigits_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putDigits]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m dst b.toNat) (dst+1) k

/-- The source, temporary quotient and remainder, and destination cursors are the only
registers changed after the constants have been initialized. -/
def Fixed (start finish : Reg → ℕ) : Prop :=
  ∀ j, j ≠ 14 → j ≠ 16 → j ≠ 17 → j ≠ 20 → finish j = start j

/-- Values of the three arithmetic constants used in the loop. -/
def Constants (r : Reg → ℕ) : Prop := r 0 = 0 ∧ r 1 = 1 ∧ r 18 = 2

/-- Protected constants survive one or more writer steps. -/
theorem Fixed.constants {r t : Reg → ℕ} (h : Fixed r t) (c : Constants r) : Constants t :=
  ⟨(h 0 (by decide) (by decide) (by decide) (by decide)).trans c.1,
    (h 1 (by decide) (by decide) (by decide) (by decide)).trans c.2.1,
    (h 18 (by decide) (by decide) (by decide) (by decide)).trans c.2.2⟩

/-- Register preservation across successive native code fragments. -/
theorem Fixed.trans {r t u : Reg → ℕ} (h : Fixed r t) (g : Fixed t u) : Fixed r u :=
  fun j a b c d => (g j a b c d).trans (h j a b c d)

/-- Emit one bit into the unpacked scratch interval, optionally prefixing a zero tag. -/
def emit (enclosed : Bool) (r : Reg) : Code :=
  let write (v : Reg) : Code := .seq (.store 20 v) (.binary .add 20 20 1)
  if enclosed then .seq (write 0) (write r) else write r

/-- One native binary division and two writes of a tagged little-endian digit. -/
def digit (enclosed : Bool) : Code := .seq (.block [.binary .mod 17 16 18, .binary .div 16 16 18])
  (.seq (emit enclosed 0) (emit enclosed 17))

/-- Consume one source word and surround its tagged digits with the generator's two markers. -/
def record (enclosed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (.seq (emit enclosed 1)
    (.seq (.whileLt 0 16 (digit enclosed)) (emit enclosed 1)))

/-- Stream the entire source interval using a fixed finite instruction sequence. -/
def encoder (enclosed : Bool) : Code := .whileLt 14 15 (record enclosed)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketChunk
section
/-!
# Public address descriptors for sparse private-cell packets

A public descriptor carries a source address and a length field. For public natural
words this is a word count. For a private site the length field is the fixed width of
the binary length header in the delivered opaque slice. Only the physical payload tells
the team how many private bits to copy. Copy multiplicities stay inside the private
packet's strided records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open CellPacketEncode

/-- One compact packet source and its mathematical interpretation. The public directory
contains `descriptor`, which omits the private body and its length. -/
inductive Chunk
  | words (base : ℕ) (xs : List ℕ)
  | box (base headerWidth : ℕ) (payload : List Bool)

/-- The sparse packet bits contributed by a single input range. -/
def Chunk.bits : Chunk → List Bool
  | .words _ xs => packet xs
  | .box _ _ bs => bs

/-- A fixed three-word public descriptor. Private payload size is read from the opaque
header at runtime. -/
def Chunk.descriptor : Chunk → List ℕ
  | .words a xs => [0,a,xs.length]
  | .box a h _ => [1,a,h]

/-- Actual source representation in shared memory, independently of any destination
or other packet fields. An opaque box begins with its little-endian length header. -/
def Chunk.Stored (mem : ℕ → ℕ) : Chunk → Prop
  | .words a xs => ∀ i : Fin xs.length, mem (a+i.val) = xs[i.val]
  | .box a h bs => bs.length < 2^h ∧
      (∀ i : Fin h, mem (a+i.val) = (bs.length.testBit i.val).toNat) ∧
      ∀ i : Fin bs.length, mem (a+h+i.val) = bs[i].toNat

/-- Exclusive end of all physically consumed input data for a chunk. -/
def Chunk.endSource : Chunk → ℕ
  | .words a xs => a+xs.length
  | .box a h bs => a+h+bs.length

/-- Charge in the sparse loop, depending on actual public word count and private bytes
but independent of every represented repetition count. -/
def Chunk.work (w : ℕ) : Chunk → ℕ
  | .words _ xs => 60*(xs.length+1)*(w+1)
  | .box _ h bs => 60*(h+bs.length+1)

/-- Words for the array scanned by the outer fixed program. -/
def descriptors (cs : List Chunk) : List ℕ := cs.flatMap Chunk.descriptor

/-- An array of descriptors has three words for each sparse chunk. -/
theorem descriptors_length (cs : List Chunk) : (descriptors cs).length = 3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [descriptors, Chunk.descriptor] at ih ⊢ <;> omega

/-- A contiguous list of natural words at its actual shared-memory addresses. -/
def WordsAt (mem : ℕ → ℕ) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ i : Fin xs.length, mem (base+i.val) = xs[i.val]

/-- Reading the leading portion of a contiguous array of actual words. -/
theorem WordsAt.left {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem a xs := by
  intro i
  simpa only [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩

/-- The remaining words begin immediately after the leading portion. -/
theorem WordsAt.right {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem (a+xs.length) ys := by
  intro i
  simpa only [Nat.add_assoc, List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left] using h ⟨xs.length+i.val, by simp⟩

/-- Writing scratch bits after a reserved source range leaves the entire chunk readable. -/
theorem Chunk.Stored.putDigits {m : ℕ → ℕ} {c : Chunk} (h : c.Stored m)
    {a : ℕ} (apart : c.endSource ≤ a) (bs : List Bool) : c.Stored (putDigits m a bs) := by
  cases c with
  | words x xs =>
    intro i
    rw [putDigits_outside _ _ _ _ (Or.inl (by change x+xs.length ≤ a at apart; have := i.isLt; omega))]
    exact h i
  | box x hd ys =>
    change x+hd+ys.length ≤ a at apart
    refine ⟨h.1, fun i => ?_, fun i => ?_⟩
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.1 i
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.2 i

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeDigit
section
/-! # Physical execution of the sparse integer digit writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The digit writer changes only register 20 and fills consecutive scratch addresses. -/
structure Written (start : NatState) (bs : List Bool) (finish : NatState) : Prop where
  /-- Every other register is preserved. -/
  regs : ∀ j, j ≠ 20 → finish.reg j = start.reg j
  /-- Cursor immediately past the encoded digits. -/
  cursor : finish.reg 20 = start.reg 20 + bs.length
  /-- Chronological writes of the digits. -/
  mem : finish.mem = putDigits start.mem (start.reg 20) bs

/-- Consecutive digit writes preserve all other registers and concatenate their outputs. -/
theorem Written.append {s t z : NatState} {xs ys : List Bool}
    (a : Written s xs t) (b : Written t ys z) : Written s (xs++ys) z :=
  ⟨fun j hj => (b.regs j hj).trans (a.regs j hj),
    by rw [b.cursor,a.cursor,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← a.mem, ← a.cursor, b.mem]⟩

private theorem single_run (s : Bank w) (m : Memory w) (r : Reg) (b : Bool)
    (value : readings s r = b.toNat) (one : readings s 1 = 1)
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros (emit false r) s m 2 (Written (.ofWords s m) [b]) := by
  let z := NatState.ofWords s m
  have safe : (emit false r).fixedSafe w (readings pub) z := by
    simpa [emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits, z, NatState.ofWords,
      one] using fit
  apply ((emit false r).runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_,?_,?_⟩ <;>
    simp_all [emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits]

/-- Each emitted logical digit has either one or two actual stores. -/
theorem emit_run (e : Bool) (s : Bank w) (m : Memory w) (r : Reg) (hr : r ≠ 20) (b : Bool)
    (value : readings s r = b.toNat) (c : Constants (readings s))
    (fit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (emit e r) s m 4 (Written (.ofWords s m) (tags e [b])) := by
  cases e with
  | false =>
    exact (single_run s m r b value c.2.1 fit).mono (by decide) fun _ h => h
  | true =>
    change readings s 20 + 2 < 2^w at fit
    have first := single_run (pub := pub) (macros := macros) s m 0 false c.1 c.2.1 (by omega)
    apply first.seq (b := emit false r) (t := 2)
    intro t mt h
    have cursor : readings t 20 = readings s 20+1 := h.cursor
    have next := single_run (pub := pub) (macros := macros) t mt r b
      ((h.regs r hr).trans value) ((h.regs 1 (by decide)).trans c.2.1) (by omega)
    exact next.mono le_rfl fun _ h' => h.append h'

private theorem divide_run (s : Bank w) (m : Memory w) (a : ℕ) (hv : readings s 16 = a)
    (two : readings s 18 = 2) :
    BoundedRun pub macros (.block [.binary .mod 17 16 18, .binary .div 16 16 18]) s m 2
      (fun z => z.reg 16 = a/2 ∧ z.reg 17 = a.bodd.toNat ∧
        (∀ j, j ≠ 16 → j ≠ 17 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let block := Code.block [.binary .mod 17 16 18, .binary .div 16 16 18]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, two]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    NatState.ofWords, hv, two, Nat.mod_two_of_bodd]
  intro j h16 h17
  simp [h16,h17]

/-- One native division step emits a zero tag and the least significant bit. -/
theorem digit_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e [false,a.bodd]).length < 2^w) :
    BoundedRun pub macros (digit e) s m 10 (fun z =>
      z.reg 16 = a/2 ∧ (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e [false,a.bodd]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [false,a.bodd])) := by
  rw [show [false,a.bodd] = [false] ++ [a.bodd] by rfl, tags_append, List.length_append] at fit
  apply (divide_run (pub := pub) (macros := macros) s m a hv c.2.2).seq (b := .seq (emit e 0) (emit e 17)) (t := 8)
  rintro t mt ⟨quotient,remainder,regs,mem⟩
  have ct : Constants (readings t) :=
    ⟨(regs 0 (by decide) (by decide)).trans c.1, (regs 1 (by decide) (by decide)).trans c.2.1,
      (regs 18 (by decide) (by decide)).trans c.2.2⟩
  have cursor : readings t 20 = readings s 20 := regs 20 (by decide) (by decide)
  apply (emit_run (pub := pub) (macros := macros) e t mt 0 (by decide) false ct.1 ct (by omega)).seq (b := emit e 17) (t := 4)
  intro u mu h
  have cu := Fixed.constants (fun j _ _ _ hj => h.regs j hj) ct
  have curu : readings u 20 = readings t 20 + (tags e [false]).length := h.cursor
  apply (emit_run (pub := pub) (macros := macros) e u mu 17 (by decide) a.bodd
    ((h.regs 17 (by decide)).trans remainder) cu (by omega)).mono le_rfl
  intro z g
  have total := h.append g
  rw [← tags_append] at total
  exact ⟨(total.regs 16 (by decide)).trans quotient,
    fun j ha hb hc => (total.regs j hc).trans (regs j ha hb),
    total.cursor.trans (congrArg (· + _) cursor),
    total.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [cursor]; exact congrArg (fun f => putDigits f _ _) mem)⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketCopy
section
/-! # Native copies of bit slices into the private-call packet

The opaque-field mode writes a zero tag before every bit. The external-input mode
writes the bits themselves. The enclosing encoder appends the opaque-field terminator
using the same destination cursor. Source and output may occur in either address order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- Load and advance the input cursor, then write one raw or zero-prefixed bit. -/
def step (framed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (emit framed 16)

/-- Scan the half-open interval in registers 14 and 15. -/
def copy (framed : Bool) : Code := .whileLt 14 15 (step framed)

/-- End marker for an opaque field, emitted at the same cursor as its data. -/
def appendOne : Code := emit false 1

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Append the one-bit terminator in two ordinary instructions. -/
theorem appendOne_run (s : Bank w) (m : Memory w) (c : Constants (readings s))
    (fit : readings s 20 + 1 < 2^w) :
    BoundedRun pub macros appendOne s m 2 (Written (.ofWords s m) [true]) := by
  have safe : appendOne.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa [appendOne, emit, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, addressOpFits,
      NatState.ofWords, c.2.1] using fit
  apply (appendOne.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j hj => ?_, ?_, ?_⟩ <;>
    simp_all [appendOne, emit, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, putDigits, c.2.1]

private theorem step_run (e : Bool) (s : Bank w) (m : Memory w) (b : Bool)
    (c : Constants (readings s)) (value : readings m (readings s 14) = b.toNat)
    (srcFit : readings s 14 + 1 < 2^w) (dstFit : readings s 20 + (tags e [b]).length < 2^w) :
    BoundedRun pub macros (step e) s m 6 (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 14 + 1 ∧ z.reg 20 = readings s 20 + (tags e [b]).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e [b])) := by
  let fetch := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : fetch.fixedSafe w (readings pub) (.ofWords s m) := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1] using srcFit
  apply (fetch.runFixed pub macros s m safe).seq (t := 4)
  intro t mt he
  have ht := congrArg NatState.reg he
  have hmem := congrArg NatState.mem he
  change readings mt = readings m at hmem
  have regs (j : Reg) (ha : j ≠ 14) (hb : j ≠ 16) : readings t j = readings s j := by
    simpa [fetch, Code.block, Code.fixedEval, Code.evalNat, ha, hb, NatState.ofWords] using congrFun ht j
  have hs : readings t 14 = readings s 14 + 1 := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, c.2.1] using congrFun ht 14
  have hb : readings t 16 = b.toNat := by
    simpa (config := {decide := true}) [fetch, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value] using congrFun ht 16
  have hd := regs 20 (by decide) (by decide)
  have hfixed : Fixed (readings s) (readings t) := fun j a b _ _ => regs j a b
  apply (emit_run (pub := pub) (macros := macros) e t mt 16 (by decide) b hb
    (hfixed.constants c) (by rwa [hd])).mono le_rfl
  intro z hz
  exact ⟨fun j a b _ d => (hz.regs j d).trans (regs j a b),
    (hz.regs 14 (by decide)).trans hs, hz.cursor.trans (congrArg (· + _) hd),
    hz.mem.trans (by change putDigits (readings mt) (readings t 20) _ = _; rw [hd,hmem])⟩

/-- The actual copy fills its entire output interval with the requested digits, advances both
cursors to their exclusive ends, and preserves the protected register bank. -/
theorem copy_run (e : Bool) (s : Bank w) (m : Memory w) (xs : List Bool)
    (c : Constants (readings s)) (stop : readings s 15 = readings s 14 + xs.length)
    (source : ∀ i : Fin xs.length, readings m (readings s 14 + i.val) = xs[i].toNat)
    (apart : readings s 14 + xs.length ≤ readings s 20 ∨ readings s 20 + (tags e xs).length ≤ readings s 14)
    (fit : readings s 20 + (tags e xs).length < 2^w) :
    BoundedRun pub macros (copy e) s m (7*xs.length+1) (fun z => Fixed (readings s) z.reg ∧
      z.reg 14 = readings s 15 ∧ z.reg 20 = readings s 20 + (tags e xs).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e xs)) := by
  induction xs generalizing s m with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at stop
    refine ⟨_,s,m,.whileDone (show ¬ (s 14).val < (s 15).val from not_lt_of_ge stop.le),le_rfl,
      fun _ _ _ _ _ => rfl, stop.symm, ?_, ?_⟩ <;> simp [NatState.ofWords, putDigits]
  | cons b xs ih =>
    have splitTags : tags e (b::xs) = tags e [b] ++ tags e xs := tags_append e [b] xs
    simp only [splitTags, List.length_append] at fit apart ⊢
    simp only [List.length_cons] at stop apart
    have srcBound : readings s 15 < 2^w := (s 15).isLt
    have head : readings m (readings s 14) = b.toNat := by simpa using source ⟨0,by simp⟩
    obtain ⟨es,t,mt,first,hcost,fixed,hs,hd,hm⟩ :=
      step_run (pub := pub) (macros := macros) e s m b c head (by omega) (by omega)
    change readings t 14 = readings s 14 + 1 at hs
    change readings t 20 = readings s 20 + (tags e [b]).length at hd
    change readings mt = putDigits (readings m) (readings s 20) (tags e [b]) at hm
    have he : readings t 15 = readings s 15 := fixed 15 (by decide) (by decide) (by decide) (by decide)
    have tail (i : Fin xs.length) : readings mt (readings t 14 + i.val) = xs[i].toNat := by
      have hi := i.isLt
      rw [hm, putDigits_outside _ _ _ _ (by rcases apart with h|h <;> omega), hs,
        Nat.add_assoc, Nat.add_comm 1 i.val]
      exact source i.succ
    obtain ⟨fs,z,mz,last,hcost',fixed',hs',hd',hm'⟩ := ih t mt (fixed.constants c)
      (by omega) tail (by rcases apart with h|h <;> omega) (by omega)
    refine ⟨_,z,mz,.whileStep (show (s 14).val < (s 15).val from (show readings s 14 < readings s 15 by omega))
      first last, ?_, fixed.trans fixed', hs'.trans he, ?_, ?_⟩
    · change 1 + traceCost (es ++ fs) ≤ 7*(xs.length+1)+1
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · change readings z 20 = readings t 20 + (tags e xs).length at hd'
      change readings z 20 = _
      omega
    · rw [putDigits_append, ← hd, ← hm]; exact hm'

/-- The natural-state postcondition is also an exact equality of physical word memories. -/
theorem putWords_of_putDigits {m m' : Memory w} (dst : ℕ) (bs : List Bool) (positive : 1 < 2^w)
    (h : readings m' = putDigits (readings m) dst bs) :
    m' = Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat) := by
  suffices aux : ∀ (m : Memory w) (dst : ℕ),
      readings (Packing.Directory.ISA.putWords m dst (bs.map fun b => DiagonalResidueRAM.word w b.toNat)) =
      putDigits (readings m) dst bs by
    funext j; exact Fin.ext (congrFun (h.trans (aux m dst).symm) j)
  clear h m m' dst
  induction bs with
  | nil => exact fun _ _ => rfl
  | cons b bs ih =>
    intro m dst
    simp only [List.map_cons, Packing.Directory.ISA.putWords, putDigits, ih]
    congr 1
    funext j
    by_cases hj : j = dst
    · subst j; simp only [readings, Function.update_self]
      exact DiagonalResidueRAM.word_val _ _ (by cases b <;> simp_all)
    · simp [readings, hj]

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeInner
section
/-! # Binary length and physical loop execution for one sparse integer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A false native loop guard accounts for exactly one tick and preserves the state. -/
theorem loop_done {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {P : NatState → Prop}
    (guard : ¬ s x < s y) (h : P (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m 1 P :=
  ⟨_,s,m,Runs.whileDone guard,le_rfl,h⟩

/-- A true guard adds one tick to the body and remaining loop execution. -/
theorem loop_step {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {d f : ℕ}
    {P Q : NatState → Prop} (guard : s x < s y) (first : BoundedRun pub macros body s m d P)
    (rest : ∀ t mt, P (.ofWords t mt) → BoundedRun pub macros (.whileLt x y body) t mt f Q) :
    BoundedRun pub macros (.whileLt x y body) s m (1+d+f) Q := by
  obtain ⟨es,t,mt,r,hr,h⟩ := first
  obtain ⟨fs,u,mu,g,hg,k⟩ := rest t mt h
  refine ⟨_,u,mu,Runs.whileStep guard r g,?_,k⟩
  change 1+traceCost (es++fs) ≤ _
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- Execution of the inner loop consumes precisely the canonical little-endian binary
expansion. In particular zero emits no digits. -/
theorem inner_run (e : Bool) (a : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e (pairWord a.bits)).length < 2^w) :
    BoundedRun pub macros (.whileLt 0 16 (digit e)) s m (11*a.bits.length+1) (fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e (pairWord a.bits)).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e (pairWord a.bits))) := by
  induction a using Nat.binaryRec' generalizing s m with
  | zero =>
    simp only [Nat.zero_bits, List.length_nil, Nat.mul_zero, Nat.zero_add,
      pairWord_nil, tags_nil, Nat.add_zero, putDigits]
    exact loop_done (show ¬readings s 0 < readings s 16 by rw [c.1,hv]; omega)
      ⟨fun _ _ _ _ => rfl,rfl,rfl⟩
  | bit b a normal ih =>
    let first := tags e [false,b]
    let tail := tags e (pairWord a.bits)
    have bits := Nat.bits_append_bit a b normal
    have split : tags e (pairWord (Nat.bit b a).bits) = first++tail := by
      rw [bits, pairWord_cons, show false :: b :: pairWord a.bits = [false,b] ++ pairWord a.bits by rfl,
        tags_append]
    have pos : 0 < Nat.bit b a := by
      cases b <;> simp [Nat.bit_val] at normal ⊢; omega
    have guard : s 0 < s 16 := show readings s 0 < readings s 16 by rw [c.1,hv]; exact pos
    rw [split, List.length_append] at fit
    have d := digit_run (pub := pub) (macros := macros) e s m (Nat.bit b a) c hv
      (by rw [Nat.bodd_bit]; change readings s 20+first.length < 2^w; omega)
    rw [Nat.bodd_bit, Nat.bit_div_two] at d
    have tailRun (t : Bank w) (mt : Memory w) (hq : readings t 16 = a)
        (hr : ∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → readings t j = readings s j)
        (hc : readings t 20 = readings s 20+first.length)
        (hm : readings mt = putDigits (readings m) (readings s 20) first) :=
      ih t mt ((show Fixed (readings s) (readings t) from fun j _ => hr j).constants c) hq
        (by change readings t 20 + tail.length < 2^w; omega)
    apply (loop_step (f := 11*a.bits.length+1) guard d (Q := fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (first++tail).length ∧
      z.mem = putDigits (readings m) (readings s 20) (first++tail)) ?_).mono
    · rw [bits,List.length_cons,Nat.mul_add]; omega
    · intro z h
      simpa only [split] using h
    · rintro t mt ⟨hq,hr,hc,hm⟩
      apply (tailRun t mt hq hr hc hm).mono le_rfl
      rintro z ⟨regs,cursor,mem⟩
      change readings t 20 = readings s 20+first.length at hc
      change readings mt = putDigits (readings m) (readings s 20) first at hm
      exact ⟨fun j a' b' c' => (regs j a' b' c').trans (hr j a' b' c'),
        by rw [cursor,hc,List.length_append,Nat.add_assoc],
        by rw [putDigits_append, ← hm, ← hc, mem]⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketEncodeRecord
section
/-! # One physical source load and one complete generator record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Observable effect of consuming a number of source words and emitting their digits. -/
structure Effect (start : NatState) (count : ℕ) (bits : List Bool) (finish : NatState) : Prop where
  /-- Scratch and cursor registers alone can change. -/
  fixed : Fixed start.reg finish.reg
  /-- Number of source words consumed. -/
  source : finish.reg 14 = start.reg 14 + count
  /-- Output cursor after the encoded digits. -/
  destination : finish.reg 20 = start.reg 20 + bits.length
  /-- Full output memory image. -/
  memory : finish.mem = putDigits start.mem (start.reg 20) bits

/-- Word consumption and digit writes compose in their chronological order. -/
theorem Effect.append {s t z : NatState} {a b : ℕ} {xs ys : List Bool}
    (f : Effect s a xs t) (g : Effect t b ys z) : Effect s (a+b) (xs++ys) z :=
  ⟨f.fixed.trans g.fixed, by rw [g.source,f.source,Nat.add_assoc],
    by rw [g.destination,f.destination,List.length_append,Nat.add_assoc],
    by rw [putDigits_append, ← f.memory, ← f.destination, g.memory]⟩

/-- Writing a bit does not consume a source word. -/
theorem Written.effect {s t : NatState} {xs : List Bool} (h : Written s xs t) : Effect s 0 xs t :=
  ⟨fun j _ _ _ d => h.regs j d, (h.regs 14 (by decide)).trans (Nat.add_zero _).symm,
    h.cursor,h.mem⟩

private theorem load_run (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (fit : readings s 14 + 1 < 2^w) :
    BoundedRun pub macros (.block [.load 16 14, .binary .add 14 14 1]) s m 2
      (fun z => Effect (.ofWords s m) 1 [] z ∧ z.reg 16 = a) := by
  let block := Code.block [.load 16 14, .binary .add 14 14 1]
  have safe : block.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [block, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, NatState.ofWords, c.2.1, fit]
  apply (block.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    · intro j a' b' _ _
      simp [block, Code.block, Code.fixedEval, Code.evalNat, a',b']
    all_goals simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, putDigits,c.2.1]
  · simp (config := {decide := true}) [block, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, src]

/-- Exact output of a single record, including its iteration marker and scalar terminator. -/
def recordBits (e : Bool) (a : ℕ) := tags e [true] ++ tags e (pairWord a.bits) ++ tags e [true]

/-- The list scanner concatenates precisely the chunks emitted by this loop. -/
theorem packet_chunk (e : Bool) (a : ℕ) (xs : List ℕ) :
    tags e (packet (a::xs)) = recordBits e a ++ tags e (packet xs) := by
  simp only [packet_cons, tags_append, recordBits]

/-- The complete word body, including its shared-memory source load, fits the linear bit budget. -/
theorem record_run (e : Bool) (s : Bank w) (m : Memory w) (a : ℕ)
    (src : readings m (readings s 14) = a) (c : Constants (readings s))
    (srcFit : readings s 14 + 1 < 2^w)
    (dstFit : readings s 20 + (recordBits e a).length < 2^w) :
    BoundedRun pub macros (record e) s m (11*a.bits.length+11)
      (Effect (.ofWords s m) 1 (recordBits e a)) := by
  let marker := tags e [true]
  let body := tags e (pairWord a.bits)
  let count := 11*a.bits.length+1
  change readings s 20 + ((marker ++ body) ++ marker).length < 2^w at dstFit
  simp only [List.length_append] at dstFit
  have load := load_run (pub := pub) (macros := macros) s m a src c srcFit
  have run := load.seq (b := .seq (emit e 1) (.seq (.whileLt 0 16 (digit e)) (emit e 1)))
    (t := 4+(count+4)) (Q := Effect (.ofWords s m) 1 (recordBits e a)) (by
      rintro t mt ⟨f,hv⟩
      have ct := f.fixed.constants c
      have cur : readings t 20 = readings s 20 := by simpa [NatState.ofWords] using f.destination
      apply (emit_run (pub := pub) (macros := macros) e t mt 1 (by decide) true ct.2.1 ct
        (by change readings t 20 + marker.length < 2^w; omega)).seq
        (b := .seq (.whileLt 0 16 (digit e)) (emit e 1)) (t := count+4)
      intro u mu head
      have cu := head.effect.fixed.constants ct
      have cur' : readings u 20 = readings t 20+marker.length := head.cursor
      apply (inner_run (pub := pub) (macros := macros) e a u mu cu ((head.regs 16 (by decide)).trans hv)
        (by change readings u 20+body.length < 2^w; omega)).seq (b := emit e 1) (t := 4)
      rintro v mv ⟨regs,cv,memory⟩
      have inner : Effect (.ofWords u mu) 0 body (.ofWords v mv) :=
        ⟨fun j _ => regs j, (regs 14 (by decide) (by decide) (by decide)).trans (Nat.add_zero _).symm,cv,memory⟩
      have c' := inner.fixed.constants cu
      change readings v 20 = readings u 20 + body.length at cv
      apply (emit_run (pub := pub) (macros := macros) e v mv 1 (by decide) true c'.2.1 c'
        (by change readings v 20 + marker.length < 2^w; omega)).mono le_rfl
      intro z final
      simpa only [List.nil_append, Nat.add_zero, recordBits] using
        (((f.append head.effect).append inner).append final.effect))
  exact run.mono (by dsimp [count]; omega) (fun _ h => h)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI
end
