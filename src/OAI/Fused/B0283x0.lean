-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0265
import OAI.Fused.B0208
import OAI.Fused.B0232
import OAI.Fused.B0233x2
import Mathlib.Data.List.SplitLengths
import OAI.Fused.B0269x1
import OAI.Fused.B0248x2
import OAI.Fused.B0076x4
import OAI.Fused.B0221
import OAI.Fused.B0115

-- SOURCE OAI.Computability.BorderVNP.GeometryOutputLoad
section
/-! # Load the output references of the geometry circuit

Five shared frame words locate the reference stream, temporary bit array,
packed result array, word count, and width. The first reference names the
validity bit. Remaining references are supplied in low-to-high bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Shared output-frame operands, with the source pointer addressing the validity reference. -/
structure Layout where
  /-- Address of the validity reference followed by all word-bit references. -/
  refs : ℕ
  /-- Address of the temporary bit stream. -/
  temp : ℕ
  /-- First address of the result word array. -/
  dest : ℕ
  /-- Number of result words. -/
  count : ℕ
  /-- Number of significant bits in each result word. -/
  width : ℕ

/-- The five addresses and sizes are read from the public geometry frame. -/
def Layout.loaded {w : ℕ} (l : Layout) (pub : Arg → Word w) (m : Memory w) : Prop :=
  let b := (pub 0).val
  m (b+104) = word w l.refs ∧ m (b+105) = word w l.temp ∧
    m (b+106) = word w l.dest ∧ m (b+107) = word w l.count ∧ m (b+108) = word w l.width

/-- The gather loop's persistent registers also retain the operands for packing. -/
def Layout.gatherFrame (l : Layout) (valid : Bool) : Frame :=
  ⟨l.temp,l.count,l.width,l.dest,valid.toNat,l.count*l.width⟩

/-- Read the fields and dereference the validity wire, then advance past it. -/
def loadFields : Code := .block [
  readField 42 104, readField 32 105, readField 35 106, readField 33 107, readField 34 108,
  .constant 38 1, .constant 39 0, .copy 40 32, .copy 41 39,
  .binary .mul 37 33 34, .load 43 42, .load 36 43, .binary .add 42 42 38]

/-- Find the shared frame and load the output-stage operands. -/
def loadOutput : Code := .seq (.publicWord 47 0) loadFields

variable {w : ℕ}

/-- Native effects of the header reads, including a constant, input, or gate
selected by the first reference. The initial bank may be arbitrary. -/
theorem loadOutput_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (a : ℕ) (valid : Bool)
    (h : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : a < 2^w)
    (href : m l.refs = word w a) (hv : m a = wordBit w valid) :
    ∃ z, Exact pub mac loadOutput s m [] 24 z m ∧
      (l.gatherFrame valid).stable z ∧ z 40 = word w l.temp ∧ z 41 = 0 ∧
      z 42 = word w (l.refs+1) := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m loadFields
  have first : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep m rfl rfl, by simp [TraceOK,tick]⟩
  have rest : Exact pub mac loadFields t m [] 23 e.bank m :=
    ⟨_,effect_runs pub mac false t m loadFields (by decide),
      by simp [loadFields,readField,Code.block,effect,TraceOK,tick]⟩
  refine ⟨e.bank,first.seq rest,?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have val (n : ℕ) (hn : n ≤ 108) : ((pub 0)+word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val _ _ (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [e,loadFields,readField,Code.block,effect,Frame.stable,Frame.loaded,Layout.gatherFrame]
  simp [BinaryOp.eval,t,Function.update]
  change ((m ((pub 0)+word w 105).val = word w l.temp ∧
    m ((pub 0)+word w 107).val = word w l.count ∧
    m ((pub 0)+word w 108).val = word w l.width ∧
    m ((pub 0)+word w 106).val = word w l.dest ∧
    m (m (m ((pub 0)+word w 104).val).val).val = word w valid.toNat ∧
    m ((pub 0)+word w 107).val * m ((pub 0)+word w 108).val = word w (l.count*l.width)) ∧ (1 : Word w) = 1) ∧
    m ((pub 0)+word w 105).val = word w l.temp ∧ m ((pub 0)+word w 104).val + 1 = word w l.refs+1
  rw [val 104 (by decide),val 105 (by decide),val 106 (by decide),val 107 (by decide),
    val 108 (by decide),h₀,h₁,h₂,h₃,h₄,word_val _ _ hr,href,word_val _ _ ha,hv,word_mul]
  simp [wordBit,word]

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryOutput
section
/-! # Scatter a shared Boolean geometry circuit's selected outputs

The interpreter checks the circuit's validity bit, gathers arbitrary wire
references, and packs each word in its allocated result array. Its linear cost
counts both indirect probes per gathered bit. All loops use native ISA guards.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- After gathering, move the persistent header words into the packing ABI. -/
def packOperands : Code := .block [
  .copy 50 32, .copy 51 33, .copy 52 34, .copy 53 35, .copy 63 38]

/-- Scan the advised outputs into the temporary array, then pack the result. -/
def scatter : Code :=
  .seq (.whileLt 41 37 gatherBody) (.seq packOperands DiagonalTallyBits.pack)

/-- The geometry instruction path rejects when its dereferenced validity bit is zero. -/
def code : Code := .seq loadOutput (.ifEq 36 38 scatter .reject)

/-- Exact number of ticks on a valid geometry output. -/
def ticks (count width : ℕ) : ℕ :=
  24 + (7*(count*width)+1 + (5 + DiagonalTallyBits.ticks count width) + 1)

/-- The entire deterministic output pass has linear word-and-bit cost. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 15*count*(width+1)+39 := by
  have := DiagonalTallyBits.ticks_le count width
  unfold ticks
  nlinarith

private theorem bitsAt_of_get (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = bs[i.val].toNat) : BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨by simpa using h ⟨0,by simp⟩,ih (p+1) ?_⟩
    intro i
    simpa [Nat.add_assoc,Nat.add_comm 1] using h ⟨i.val+1,by simp⟩

/-- Coordinate reads of the flattened bit stream supply every consecutive output word. -/
theorem wordsAt_of_get (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = xs.flatten[i.val].toNat) :
    WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bitsAt_of_get _ _ _ (fun i => ?_), ih (p+b.length) ?_⟩
    · simpa [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩
    · intro i
      simpa [Nat.add_assoc,List.getElem_append_right] using h ⟨b.length+i.val, by simpa only [List.flatten_cons,List.length_append,Nat.add_lt_add_iff_left] using i.isLt⟩

/-- The concrete memory image of the bit gather followed by the word stores. -/
def resultMemory (m : Memory w) (l : Layout) (xs : List (List Bool)) : Memory w :=
  outputMemory (putBits m l.temp xs.flatten) l.dest xs

/-- The decoded output word in the specified result array. -/
theorem resultMemory_word (m : Memory w) (l : Layout) (xs : List (List Bool))
    (i : Fin xs.length) : resultMemory m l xs (l.dest+i.val) = word w (VPVNP.TapeWord.value xs[i.val]) :=
  DiagonalTallyBits.outputMemory_word _ _ _ _ i.isLt

/-- Both writes have disjoint explicit footprints. -/
theorem resultMemory_outside (m : Memory w) (l : Layout) (xs : List (List Bool)) (a : ℕ)
    (h₁ : a < l.dest ∨ l.dest+xs.length ≤ a) (h₂ : a < l.temp ∨ l.temp+xs.flatten.length ≤ a) :
    resultMemory m l xs a = m a :=
  (DiagonalTallyBits.outputMemory_outside _ _ _ _ h₁).trans (putBits_outside _ _ _ _ h₂)

/-- Width, address, and non-overlap requirements for the two output loops. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Requested output bits fit one native word. -/
  width : l.width ≤ w
  /-- The source-list sentinel is a valid address. -/
  refsEnd : l.refs+1+l.count*l.width < 2^w
  /-- The temporary output stream precedes the address list. -/
  tempEnd : l.temp+l.count*l.width ≤ l.refs+1
  /-- The result-array sentinel is a valid address. -/
  destEnd : l.dest+l.count < 2^w
  /-- Packing leaves all unread bits intact. -/
  separated : l.temp+l.count*l.width ≤ l.dest ∨ l.dest+l.count ≤ l.temp

private theorem packOperands_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (valid : Bool)
    (hs : (l.gatherFrame valid).stable s) :
    ∃ z, Exact pub mac packOperands s m [] 5 z m ∧ z 50 = word w l.temp ∧
      z 51 = word w l.count ∧ z 52 = word w l.width ∧ z 53 = word w l.dest ∧ z 63 = 1 := by
  let e := effect false s m packOperands
  refine ⟨e.bank,⟨_,effect_runs pub mac false s m packOperands (by decide),?_⟩,?_⟩
  · simp [packOperands,Code.block,effect,TraceOK,tick]
  · simp [e,packOperands,Code.block,effect,Function.update]
    exact ⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,hs.1.2.2.2.1,hs.2.1⟩

/-- A valid gate table supplies the actual source-address stream and the words
at those sources. The fixed machine produces exactly the packed array. -/
theorem code_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (sources : List (ℕ × Bool)) (xs : List (List Bool))
    (hf : l.Fits w) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (ha : validAddr < 2^w) (href : m l.refs = word w validAddr) (hv : m validAddr = wordBit w true)
    (hsrc : sourcesAt m (l.refs+1) sources)
    (hdis : ∀ t ∈ sources, t.1 < l.temp ∨ l.temp+l.count*l.width ≤ t.1)
    (hbits : sources.map Prod.snd = xs.flatten) (hcount : xs.length = l.count)
    (hwords : ∀ b ∈ xs, b.length = l.width) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l xs) := by
  have limit := hf.refsEnd
  have sep := hf.tempEnd
  have dest := hf.destEnd
  have hw : 1 < 2^w := by omega
  have len (ys : List (List Bool)) (hy : ∀ b ∈ ys, b.length = l.width) :
      ys.flatten.length = ys.length*l.width := by
    induction ys with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [hy b (by simp),ih (fun t ht => hy t (by simp [ht])), Nat.add_comm]
  have hlen : sources.length = l.count*l.width := by
    simpa [len xs hwords,hcount] using congrArg List.length hbits
  obtain ⟨u,first,hu,h40,h41,h42⟩ :=
    loadOutput_runs pub mac s m l validAddr true hframe hb (by omega) ha href hv
  obtain ⟨t,gather,ht⟩ := gather_loop pub mac (l.gatherFrame true) u m l.temp (l.refs+1) 0 sources
    hu h40 h41 h42 (by simpa [Layout.gatherFrame] using hlen)
    (by change l.count*l.width < _; omega) hsrc (by omega) (by omega)
    (fun a ha => by simpa only [hlen] using hdis a ha)
  rw [hbits,hlen] at gather
  let mt := putBits m l.temp xs.flatten
  obtain ⟨p,install,hp₀,hp₁,hp₂,hp₃,hp₄⟩ := packOperands_runs pub mac t mt l true ht
  have bits : WordsAt mt l.temp xs := wordsAt_of_get _ _ _ fun i => by
    rw [show mt (l.temp+i.val) = _ from putBits_get m l.temp xs.flatten i,wordBit_val hw]
  obtain ⟨es,z,packed,tr,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac p mt xs
    (p := l.temp) (d := l.dest) (width := l.width)
    (hp₀ ▸ word_val _ _ (by omega)) (hp₃ ▸ word_val _ _ (by omega))
    (by rw [hp₁,word_val _ _ (by omega),hcount])
    (hp₂ ▸ word_val _ _ (hf.width.trans_lt (Nat.lt_pow_self (by decide))))
    (hp₄ ▸ word_val w 1 hw) hf.width hwords (by rw [hcount]; omega)
    (by rw [hcount]; exact dest) (by rw [hcount]; exact hf.separated) bits
  have packRun : Exact pub mac DiagonalTallyBits.pack p mt [] (DiagonalTallyBits.ticks l.count l.width) z
      (resultMemory m l xs) := ⟨es,packed,hcount ▸ tr⟩
  obtain ⟨fs,body,ticksBody⟩ := gather.seq (install.seq packRun)
  have ok : u 36 = u 38 := hu.1.2.2.2.2.1.trans hu.2.1.symm
  have branch : Exact pub mac (.ifEq 36 38 scatter .reject) u m []
      (7*(l.count*l.width)+1 + (5+DiagonalTallyBits.ticks l.count l.width)+1) z (resultMemory m l xs) :=
    ⟨_,.ifEq (by simpa only [ite_eq_left ok,scatter] using body),ticksBody.cons_tick⟩
  exact ⟨z,first.seq branch⟩

/-- A zero validity bit prevents any returning execution on any choice tape. -/
theorem invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : validAddr < 2^w) (href : m l.refs = word w validAddr)
    (hv : m validAddr = wordBit w false) {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨u,⟨ds,first,_⟩,hu,_,_,_⟩ := loadOutput_runs pub mac s m l validAddr false hframe hb hr ha href hv
  have zero : u 36 = 0 := hu.1.2.2.2.2.1
  have ne : u 36 ≠ u 38 := by
    rw [zero,hu.2.1]
    intro h
    have hh := congrArg Fin.val h
    rw [show (1 : Word w).val = 1 from word_val w 1 (by omega)] at hh
    simp at hh
  intro r
  cases r with
  | atom h => cases h
  | seq a b =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) a
    cases b with
    | atom h => cases h
    | ifEq branch =>
      rw [ite_eq_right ne] at branch
      cases branch with
      | atom _ h => cases h

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceLiteral
section
/-! # Installing the shared gate payload in the physical processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A finite, canonical Boolean serialization of the descriptor words in low-bit-first
order, as expected by the ordinary physical word decoder. -/
def serialized {w : ℕ} (xs : List (Word w)) : List Bool := (xs.map wordBits).flatten

/-- Serialization has exactly the native word width times the payload word count. -/
theorem serialized_length {w : ℕ} (xs : List (Word w)) : (serialized xs).length = xs.length*w := by
  induction xs with
  | nil => simp [serialized]
  | cons x xs ih => simp [serialized,wordBits,List.length_cons,Nat.succ_mul] at ih ⊢; omega

/-- Fill the occupied part of a processor's literal stripe, retaining the original
literal outside that part. This permits the validator, public header, residue advice
and the private tail to be chosen independently. -/
def Stripe.literal (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) : List Bool :=
  List.ofFn fun j : Fin old.length =>
    let i := p*a.width+(j.val-a.offset)
    if h : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ i < bits.length then bits[i]'h.2.2 else old[j.val]

/-- Updating the geometry stripe preserves every processor's fixed literal length. -/
theorem Stripe.literal_length (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) :
    (a.literal bits p old).length = old.length := List.length_ofFn

/-- Original bit reads outside the reserved stripe, including the residue advice
in the prefix and the bottom-bundle description in the literal suffix. -/
theorem Stripe.literal_outside (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool)
    (j : Fin old.length) (out : j.val < a.offset ∨ a.offset+a.width ≤ j.val) :
    (a.literal bits p old)[j.val]? = old[j.val]? := by
  have h : ¬ (a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p*a.width+(j.val-a.offset)<bits.length) := by omega
  simp [literal,j.isLt,h]

/-- The physical geometry payload installs a literal of the same size on every actual
processor, preserving the separate exterior and secondary pin fields. -/
def Stripe.install (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L) (bits : List Bool) :
    Pins.ProcessorFields L :=
  { P with literal := fun p => a.literal bits p.val (P.literal p)
           literal_length := fun p => (a.literal_length ..).trans (P.literal_length p) }

/-- Each serialized bit can be read at its precise physical address in the RAM initialized
from the installed processor fields. The final processor may carry a partial stripe. -/
theorem Stripe.installed_bit {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (bits : List Bool) (m : Memory w) (image : (a.install P bits).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal)
    (capacity : bits.length ≤ L.processors*a.width) (i : Fin bits.length) :
    m (a.src L.stride i.val) = DiagonalResidueRAM.word w (bits[i.val].toNat) := by
  let p : Fin L.processors := ⟨i.val/a.width,(Nat.div_lt_iff_lt_mul widthPos).mpr (i.isLt.trans_le capacity)⟩
  have ht := Nat.mod_lt i.val widthPos
  let j : Fin L.literal := ⟨a.offset+i.val%a.width,by omega⟩
  have hp := image.literal p j
  rw [src,Nat.add_assoc]
  change m (p.val*L.stride+j.val) = _
  rw [hp]
  have hj : j.val < (P.literal p).length := (P.literal_length p).symm ▸ j.isLt
  have hindex : p.val*a.width+(j.val-a.offset) = i.val := by
    dsimp only [p,j]
    rw [Nat.add_sub_cancel_left,Nat.div_add_mod']
  have guard : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p.val*a.width+(j.val-a.offset)<bits.length :=
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left ht _,hindex ▸ i.isLt⟩
  simp [TeamTapeInputEmit.headerWord,install,literal,hj,guard,hindex,i.isLt]
  rfl

/-- After the native deinterleaver, the contiguous bit words satisfy the exact
little-endian input relation of the physical payload decoder. -/
theorem Stripe.dense_words {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (xs : List (Word w)) (m : Memory w) (installed : (a.install P (serialized xs)).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal) (count : xs.length = a.words)
    (capacity : a.words*w ≤ L.processors*a.width) (hw : 0<w) :
    DiagonalTallyBits.WordsAt (a.image L.stride m (a.words*w)) a.dense (xs.map wordBits) := by
  apply GeometryOutput.wordsAt_of_get
  intro i
  have size : (serialized xs).length = a.words*w := (serialized_length xs).trans (congrArg (· *w) count)
  have hfit : i.val < a.words*w := size ▸ i.isLt
  rw [a.image_at m hfit]
  have hx := a.installed_bit P (serialized xs) m installed widthPos headRoom (size ▸ capacity) i
  rw [hx]
  apply DiagonalResidueRAM.word_val
  cases (serialized xs)[i.val] <;> simp [Nat.one_lt_two_pow hw.ne']

end GeometryAdvice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdvicePrepareFrame
section
/-! # Physical operands for unpacking a team's geometry circuit

Four public directory words specify the delivered bit array, the packed array,
its full length (including the output-reference directory), and the physical word
width. The packet uses the same six-word circuit header as the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

/-- Geometry advice directory fields for dense bits, packed words, word count and width. -/
def frame98 (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+98) = word w dense ∧ m (b+99) = word w start ∧
    m (b+100) = word w count ∧ m (b+101) = word w w

private def registers : Code := .block [
  readField 50 98, readField 53 99, readField 51 100, readField 52 101,
  .copy 48 53, .constant 63 1]

/-- Load the four geometry-frame operands and retain the header pointer. -/
def beginPack : Code := .seq (.publicWord 47 0) registers

/-- Fixed instruction sequence unpacking the entire payload and gathering the query. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- Evaluate the packed Boolean gate table after its physical operands are ready. -/
def stage : Code := .seq prepare evaluate

/-- Instruction count through header loading and query gathering. -/
def prepareTicks (u count w : ℕ) : ℕ := 15 + DiagonalTallyBits.ticks count w + 12 + 11 + 7*u + 1

/-- Instruction count through the last shared gate and the validity load. -/
def stageTicks (u k count w : ℕ) : ℕ := prepareTicks u count w + (14*k+11)

/-- Memory layout for the whole packet and the gate valuation, including each query source. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (k w count : ℕ) : Prop where
  /-- The gate valuation ends before the packed advice starts. -/
  valuation : gateBase base u 0 + k ≤ start
  /-- One past the packed advice fits in an address word. -/
  packed : start+count < 2^w
  /-- One past the source stream fits in an address word. -/
  denseFit : dense+count*w < 2^w
  /-- Packed stores preserve every unread advice bit. -/
  denseSeparate : dense+count*w ≤ start ∨ start+count ≤ dense
  /-- The public query addresses fit. -/
  sourceFit : ∀ i, src i < 2^w
  /-- Gathering query bits preserves the remaining query sources. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- Unpacking the packet preserves all query sources. -/
  sourcePacked : ∀ i, src i < start ∨ start+count ≤ src i

/-- Reading the geometry directory sets all pack operands, without modifying memory. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : frame98 pub m dense start count)
    (hb : (pub 0).val+101 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m registers
  have rd : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep _ rfl rfl, by simp [TraceOK,tick]⟩
  have tr : TraceOK e.trace [] 14 := by simp [e,registers,readField,Code.block,effect,TraceOK,tick]
  have rs : Exact pub mac registers t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m registers (by decide),tr⟩
  refine ⟨e.bank,rd.seq rs,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 101) : ((pub 0) + word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val w n (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [e,registers,readField,Code.block,effect]
  simp [BinaryOp.eval,t,Function.update]
  change m ((pub 0)+word w 98).val = _ ∧ m ((pub 0)+word w 99).val = _ ∧
    m ((pub 0)+word w 100).val = _ ∧ m ((pub 0)+word w 101).val = _ ∧ _ ∧ _
  rw [val 98 (by decide),val 99 (by decide),val 100 (by decide),val 101 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 99).val = _
  rw [val 99 (by decide)]
  exact h₁

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
section
/-! # Reading the packed geometry header and gathering the input wires

The native gather dereferences the addresses following the gate records.
Its only writes are the constants and the query bits at the valuation base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

private theorem constants_outside (m : Memory w) {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

/-- Memory obtained by setting the two constant cells and gathering the public input. -/
def queryMemory (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Memory w :=
  putBits (setConstants m base) (base+2) (List.ofFn x)

/-- Gathered cells realize the query and both constants, including an empty query. -/
theorem queryMemory_loaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (queryMemory m base x) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [queryMemory, putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa [queryMemory] using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

/-- The writes leave all cells outside the constant/query interval untouched. -/
theorem queryMemory_outside (m : Memory w) (base : ℕ) (x : Fin u → Bool) (a : ℕ)
    (h : a<base ∨ base+2+u ≤ a) : queryMemory m base x a = m a := by
  rw [queryMemory, putBits_outside _ _ _ _ (by simp; omega)]
  exact constants_outside _ (by omega)

/-- The six header probes and indirect input gathers preserve all gate records and the
output-reference suffix. This contract gives the complete post-gather memory. -/
theorem headerGather_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool)
    (hp : s 48 = word w start) (hone : s 63 = 1)
    (hv : gateBase base u 0 + k ≤ start) (hf : start+(6+3*k+u) < 2^w)
    (srcFit : ∀ i, src i < 2^w) (srcQuery : ∀ i, src i < base ∨ base+2+u ≤ src i)
    (hsrc : ∀ i, m (src i) = wordBit w (x i))
    (hwords : Words m start (payload w base start c src)) :
    ∃ z, Exact pub mac (.seq loadHeader gather) s m [] (12+(11+(7*u+1))) z (queryMemory m base x) ∧
      (frame base (start+6) c).loaded z := by
  let d := frame base (start+6) c
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  obtain ⟨head,_,whereAt⟩ := payload_parts hwords
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac s m start d hp hone (by omega) head
  let e := effect false q m gatherSetup
  let m₁ := setConstants m base
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m hload (by change base+1 < _; omega)
  have rs : Exact pub mac gatherSetup q m [] 11 e.bank m₁ := by
    have eqm : (effect false q m gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m _ from constants_outside _ (.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have hsep := srcQuery i
      exact ⟨srcFit i, (constants_outside m (by omega : src i < base ∨ base+2 ≤ src i)).trans (hsrc i)⟩
  obtain ⟨z,rl,hz⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u < _; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := srcQuery i; rw [hxs]; dsimp; omega)
  rw [hb,hxs] at rl
  exact ⟨z,rh.seq (rs.seq rl),hz.1⟩

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdvicePrepare
section
/-! # Full geometry-advice staging and gate valuation on physical RAM

The prefix of the bit stream encodes the ordinary six-word header, shared
AND/NOT program and input-address list. Any remaining words are packed in
the same loop and retained for the output reader. The evaluator makes no
private choices, since all geometry inputs are public.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

/-- Native preparation produces the circuit register frame and query bank, preserves
the entire packed packet, and leaves all memory outside its two write intervals intact. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u (6+3*k+u+suffix.length) w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ base+2+u ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  let words := payload w base start c src ++ suffix
  let data := words.map BurstRAM.wordBits
  let count := 6+3*k+u+suffix.length
  have hlen : data.length = count := by simp [data,words,count,payload_length]
  have hp : start+count < 2^w := L.packed
  have hd : dense+count*w < 2^w := L.denseFit
  have hv : gateBase base u 0+k ≤ start := L.valuation
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start count hframe hpub
  obtain ⟨es,b,rb,tb,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro bits h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp [BurstRAM.wordBits])
    (hlen ▸ hd) (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let packed := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks count w) b packed :=
    ⟨es,rb,hlen ▸ tb⟩
  have allWords : Words packed start words := words_after_pack m start words
  have headWords := (Words.append allWords).1
  have sources (i : Fin u) : packed (src i) = wordBit w (x i) :=
    (DiagonalTallyBits.outputMemory_outside m start _ data (hlen ▸ L.sourcePacked i)).trans (hsrc i)
  obtain ⟨z,rg,hload⟩ := headerGather_runs pub mac b packed base start src c x
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) hv
    (by dsimp [count] at hp; omega) L.sourceFit L.sourceQuery sources headWords
  refine ⟨z, queryMemory packed base x, ?_, hload, queryMemory_loaded .., ?_, ?_⟩
  · have run := rt.seq (packRun.seq rg)
    simpa only [prepare,prepareTicks,count,Nat.add_assoc,List.nil_append] using run
  · intro i
    rw [queryMemory_outside packed base x _ (.inr (by unfold gateBase at hv; omega))]
    exact allWords i
  · intro a hval hpack
    rw [queryMemory_outside packed base x a hval]
    exact DiagonalTallyBits.outputMemory_outside _ _ _ _ (hlen ▸ hpack)

/-- Running the staged geometry evaluator materializes every shared gate and returns
the validity bit. The packed references and all memory outside the valuation and
packed regions survive the whole run. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac stage s m [] (stageTicks u k (6+3*k+u+suffix.length) w) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x Fin.elim0)) ∧ z 38 = 1 ∧
      Knows base x Fin.elim0 (c.program.run (Sum.elim x Fin.elim0)) mz ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ gateBase base u 0+k ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  obtain ⟨t,mt,rp,hload,hx,hw,hkeep⟩ := prepare_runs pub mac s m base start dense src c x suffix
    L hpub hframe hbits hsrc
  have hv := L.valuation
  have hp := L.packed
  have hf : (frame base (start+6) c).fits w := ⟨by change gateBase base u 0+k ≤ start+6; omega,
    by change start+6+3*k < _; omega⟩
  obtain ⟨z,mz,rv,hbit,hone,hknows,hstable⟩ :=
    evaluate_stores_preserves pub mac base (start+6) c x Fin.elim0 t mt hf hload hx
      (payload_parts (Words.append hw).1).2.1
  refine ⟨z,mz,?_,hbit,hone,hknows,?_,?_⟩
  · simpa [stage,stageTicks] using rp.seq rv
  · intro i
    rw [hstable _ (.inr (by omega))]
    exact hw i
  · intro a hval hpack
    rw [hstable a (by unfold gateBase at hval ⊢; omega)]
    exact hkeep a (by unfold gateBase at hval; omega) hpack

/-- Staging and evaluation cost linearly many ticks in the serialized bit count,
the query length, and the number of shared gates. -/
theorem stageTicks_le (u k count w : ℕ) :
    stageTicks u k count w ≤ 8*count*(w+1)+7*u+14*k+58 := by
  have h := DiagonalTallyBits.ticks_le count w
  unfold stageTicks prepareTicks
  omega

/-- An empty private tape in one returning geometry execution fixes the entire
native execution, including the final registers and memory. -/
theorem stage_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz fs t mt n} (run : Runs pub mac stage s m es z mz) (h : TraceOK es [] n)
    (other : Runs pub mac stage s m fs t mt) : es = fs ∧ z = t ∧ mz = mt :=
  unique_returns (c := stage) (by decide) run other
    (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [h.2.1])

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteWideBoot
section
/-! # Deinterleaving the first finite-field startup frame for any batch size

The small-batch proof needs the 81 extended-frame words even when there is
only one processor in a team. Three initialized boot-frame fields suffice to
read the occupied bits in consecutive literal stripes. The width is computed
from the actual bit count and processor count by one division.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of occupied positions per processor, allowing a final partial stripe. -/
def width (count processors : ℕ) := (count-1)/processors + 1

/-- At every positive team size, all bits fit, including the entire frame
on the single processor when the batch size is one. -/
theorem capacity (count processors : ℕ) (hp : 0 < processors) : count ≤ processors * width count processors := by
  have h : (count-1)/processors < width count processors := Nat.lt_succ_self _
  have hh := (Nat.div_lt_iff_lt_mul hp).mp h
  rw [Nat.mul_comm] at hh
  omega

/-- Any interval large enough in aggregate also fits the rounded local stripe. -/
theorem width_le {count processors bound : ℕ} (hc : 0 < count) (hp : 0 < processors)
    (h : count ≤ processors*bound) : width count processors ≤ bound := by
  unfold width
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.mul_comm]
  omega

/-- The literal address, bit count, and dense destination from the original
31-word boot frame. The memory word length fixes the serialized field length. -/
def bootStripe (a : AdviceLayout) (f : BroadcastFrame) (words : ℕ) : Stripe :=
  ⟨a.offset,width a.count f.processors,a.dst,words⟩

/-- Compute the real stripe width, processor stride, and loop bounds solely
from initial frame fields 1–4 and 26–28. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 26,readFrame 12 62 63 27,readFrame 8 62 63 28,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .sub 7 12 1,.binary .div 7 7 3,.binary .add 7 7 1,.copy 13 0]

/-- The fixed all-batch startup loop uses the same native bit-copy table as the
later geometry reader, at its own initialized frame addresses. -/
def readWideLiteralAdvice : Code := .seq setup (.whileLt 13 12 copyStripeBit)

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Actual startup instructions set the bit-copy loop registers. The computation
needs no previously installed extended-frame word. -/
theorem setup_run {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (layout : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (hc : 0 < a.count) (bound : a.dst + a.count < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 1 = 1 ∧ readings t 6 = a.offset ∧ readings t 7 = width a.count f.processors ∧
      readings t 8 = a.dst ∧ readings t 11 = f.stride ∧ readings t 12 = a.count ∧ readings t 13 = 0 := by
  obtain ⟨_,R,procs,lit,link,_,_⟩ := frame
  obtain ⟨o,count,dest⟩ := layout
  have room : readings pub 0 + 31 < 2^w := fit.frame.trans_lt ((Nat.le_add_right f.dst f.header).trans_lt fit.out)
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at room
  have widthFit : (a.count-1)/f.processors + 1 < 2^w := by
    have h := Nat.div_le_self (a.count-1) f.processors
    omega
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,procs,lit,link,count,hw]
    have := fit.three
    have := fit.procs
    omega
  obtain ⟨es,z,run,ct,hz⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,z,run,ct,?_⟩
  rw [hz]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,
    BroadcastFrame.stride,width,R,procs,lit,link,o,dest,count,Nat.mul_comm]

end FiniteBoot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionHeaderFields
section
/-! # The mode bit, auxiliary bits and subtotal fields in a common transmission header

Evaluation carries fixed-width little-endian subtotal claims in row-major order.
The unit branch uses the all-zero header of the same physical length. The copied
words, including a possible zero padding suffix, supply the actual native tally
reader at the address immediately following the mode and auxiliary bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- Evaluation-mode spelling for a candidate list of subtotal fields. -/
def spelling (aux : List Bool) (fields : List (List Bool)) : List Bool :=
  true :: (aux ++ fields.flatten)

/-- Canonical evaluation header carrying each team's actual subtotal words. -/
def evaluation (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) : List Bool :=
  spelling aux (DiagonalTallyRAM.broadcast b claims)

/-- The all-zero unit-mode header occupies the same reserved range. -/
def unit (length : ℕ) : List Bool := List.replicate length false

/-- Append exactly the unused zero bits of a fixed-width transmission header. -/
def padded (header : List Bool) (extra : ℕ) := header ++ List.replicate extra false

/-- The canonical claim bank has exactly one field per team and coordinate. -/
theorem field_count (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).length = R*d := by simp [DiagonalTallyRAM.broadcast]

/-- Every canonical subtotal word has the public field width, including zero-width words. -/
theorem field_width (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    ∀ xs ∈ DiagonalTallyRAM.broadcast b claims, xs.length = b := by
  intro xs h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact length_wordBits _

/-- Number of literal subtotal bits broadcast in row-major order. -/
theorem flat_length (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).flatten.length = R*d*b := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr (field_width claims b),
    List.sum_replicate_nat, field_count]

/-- One mode bit, the auxiliary bit string, and the full common subtotal bank. -/
theorem evaluation_length (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    (evaluation aux b claims).length = 1+aux.length+R*d*b := by
  simp only [evaluation,spelling,List.length_cons,List.length_append,flat_length]; omega

/-- Equal physical lengths of the canonical unit and zero-padded evaluation spellings. -/
theorem unit_length (aux : List Bool) (b extra : ℕ) (claims : Fin R → Fin d → ℕ) :
    (unit (1+aux.length+R*d*b+extra)).length = (padded (evaluation aux b claims) extra).length := by
  simp [unit,padded,evaluation_length]

/-- Every bit occupies one shared-memory word, with its literal Boolean value. -/
def FlatAt (m : Memory w) (base : ℕ) (xs : List Bool) : Prop :=
  ∀ i : Fin xs.length, m (base+i.val) = word w xs[i].toNat

/-- Read the initial segment of a copied physical bit bank. -/
theorem FlatAt.left {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m base xs := by
  intro i
  have hi : i.val < (xs++ys).length := by simp; omega
  have k := h ⟨i.val,hi⟩
  change m (base+i.val) = word w (xs++ys)[i.val].toNat at k
  rwa [List.getElem_append_left i.isLt] at k

/-- Read the suffix at the physical address following the initial segment. -/
theorem FlatAt.right {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m (base+xs.length) ys := by
  intro i
  have hi : xs.length+i.val < (xs++ys).length := by simp
  have k := h ⟨xs.length+i.val,hi⟩
  change m (base+(xs.length+i.val)) = word w (xs++ys)[xs.length+i.val].toNat at k
  change m ((base+xs.length)+i.val) = word w ys[i.val].toNat
  simpa only [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left,Nat.add_assoc] using k

private theorem bitsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List Bool)
    (read : FlatAt m base xs) : DiagonalTallyBits.BitsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    have h := read ⟨0,by simp⟩
    change m (base+0) = word w x.toNat at h
    have fit : x.toNat < 2^w := by have one := Nat.one_lt_two_pow hw.ne'; cases x <;> simp_all
    refine ⟨by rw [Nat.add_zero] at h; rw [h,word_val w _ fit],?_⟩
    exact ih (base+1) (FlatAt.right (xs := [x]) (ys := xs) read)

/-- Turn actual contiguous Boolean words into the nested native reader's per-field input.
At positive machine width both bit values have their ordinary natural readings. -/
theorem fieldsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List (List Bool))
    (read : FlatAt m base xs.flatten) : DiagonalTallyBits.WordsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    change FlatAt m base (x++xs.flatten) at read
    exact ⟨bitsFromFlat hw base x read.left, ih (base+x.length) read.right⟩

/-- The first subtotal field begins immediately after the copied mode bit and auxiliary string. -/
theorem fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (read : FlatAt m copyBase (spelling aux xs)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := by
  have tail : FlatAt m (copyBase+1) (aux++xs.flatten) :=
    FlatAt.right (xs := [true]) (ys := aux++xs.flatten) read
  exact fieldsFromFlat hw _ xs tail.right

/-- The same absolute field addresses are read from a header whose reservation ends in zeros. -/
theorem fieldsAt_padded {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (extra : ℕ) (read : FlatAt m copyBase (padded (spelling aux xs) extra)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := fieldsAt hw copyBase aux xs read.left

/-- Specialization to the exact field values used to construct an evaluation run. -/
theorem evaluation_fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (b : ℕ) (claims : Fin R → Fin d → ℕ) (read : FlatAt m copyBase (evaluation aux b claims)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (DiagonalTallyRAM.broadcast b claims) :=
  fieldsAt hw copyBase aux _ read

/-- The native reader interprets a flat claim bank in consecutive fields of the public width. -/
def splitFields (width count : ℕ) (bits : List Bool) : List (List Bool) :=
  (List.replicate count width).splitLengths bits

/-- Splitting at the public field boundaries consumes all bits of a correctly sized bank. -/
theorem splitFields_flatten (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    (splitFields width count bits).flatten = bits :=
  List.flatten_splitLengths _ _ (by rw [List.sum_replicate_nat,h])

/-- Every interpreted field has the public width, also when that width is zero. -/
theorem splitFields_width (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    ∀ s ∈ splitFields width count bits, s.length = width := by
  have eq := List.map_splitLengths_length bits (List.replicate count width) (by rw [List.sum_replicate_nat,h])
  intro s hs
  have mem := List.mem_map_of_mem (f := List.length) hs
  change s.length ∈ ((List.replicate count width).splitLengths bits).map List.length at mem
  rw [eq] at mem
  exact (List.mem_replicate.mp mem).2

private theorem split_flatten (xs : List (List Bool)) :
    (xs.map List.length).splitLengths xs.flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Reading the canonical flat bit bank restores the exact original subtotal fields. -/
theorem splitFields_broadcast (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    splitFields b (R*d) (DiagonalTallyRAM.broadcast b claims).flatten =
      DiagonalTallyRAM.broadcast b claims := by
  have lengths := List.map_eq_replicate_iff.mpr (field_width claims b)
  rw [field_count] at lengths
  rw [splitFields,← lengths,split_flatten]

/-- An arbitrary correctly sized copied claim string directly supplies the native
reader's consecutive fixed-width fields. -/
theorem splitFieldsAt {m : Memory w} (hw : 0 < w) (copyBase width count : ℕ) (aux raw : List Bool)
    (size : raw.length = count*width) (read : FlatAt m copyBase (true :: (aux++raw))) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (splitFields width count raw) := by
  apply fieldsAt hw copyBase aux
  rwa [spelling,splitFields_flatten width count raw size]

/-- Exactly one literal flat claim string decodes to a given bounded table of counts.
Fixed-width splitting and flattening are inverse even for empty banks or zero-width fields. -/
theorem unique_claim_bits (claims : Fin R → Fin d → ℕ) (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) :
    ∃! raw : List Bool, raw.length = R*d*b ∧
      ∀ i j, DiagonalTallyRAM.fieldWord w (splitFields b (R*d) raw) i j = word w (claims i j) := by
  let fields := DiagonalTallyRAM.broadcast b claims
  refine ⟨fields.flatten,⟨flat_length claims b,?_⟩,?_⟩
  · intro i j
    rw [show splitFields b (R*d) fields.flatten = fields from splitFields_broadcast ..]
    exact DiagonalTallyRAM.fieldWord_broadcast claims fits i j
  · rintro raw ⟨n,h⟩
    have hu := DiagonalTallyRAM.unique_broadcast claims hb fits
    have eq := hu.unique (y₁ := splitFields b (R*d) raw) (y₂ := fields)
      ⟨by simp [splitFields],splitFields_width b (R*d) raw n,h⟩
      ⟨field_count claims b,field_width claims b,DiagonalTallyRAM.fieldWord_broadcast claims fits⟩
    rw [← eq,splitFields_flatten b (R*d) raw n]

/-- Every evaluation header whose interpreted claims pass the actual native tally checks
is the canonical spelling of the checked local counts. The auxiliary bits are fixed here. -/
theorem evaluation_of_complete_runs (aux bits : List Bool) (claims : Fin R → Fin d → ℕ)
    (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) (count : bits.length = R*d*b)
    (f : Fin R → DiagonalTallyRAM.Frame) (pub : Fin R → Arg → Word w)
    (mac : Fin R → TeamOpcode.Macros w 8) (s : Fin R → Bank w) (m : Fin R → Memory w)
    (rs : Fin R → List (ℕ × ℕ)) (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, DiagonalTallyRAM.Input (f i) (pub i) (m i) (rs i) (splitFields b (R*d) bits))
    (localCounts : ∀ i (j : Fin d), DiagonalTallyScatter.after (f i).localBase (rs i) (m i)
      ((f i).localBase+j.val) = word w (claims i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.complete (s i) (m i) es t mt) :
    true :: (aux++bits) = evaluation aux b claims := by
  have eq := DiagonalTallyRAM.broadcast_of_complete_runs claims hb fits (splitFields b (R*d) bits)
    (by simp [splitFields]) (splitFields_width b (R*d) bits count) f pub mac s m rs hf input localCounts accepted
  rw [evaluation,spelling,← eq,splitFields_flatten b (R*d) bits count]

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionImageDirectory
section
/-! # Reading the scheduler's physical directory throughout transmission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open private addFieldVal cursorVal from OAI.Fused.B0269x1

variable {l : TableLayout} {row : ℕ → TableRow} {w : ℕ} {before : ℕ → ℕ} {m : Memory w}

private theorem frame_slot (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) {j : ℕ} (hj : j < 21) :
    (directoryFrame pub m (Fin.ofNat _ j)).val = before (l.frame + j) := by
  have inside := l.contains_offset (a := .frame) hj
  have hfit : l.frame + j < 2^w := al.address inside
  have addr := addFieldVal (pub 0) j (hf ▸ hfit)
  change readings m (pub 0 + Fin.ofNat _ j).val = _
  rw [addr,hf]
  exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
    (al.separate .frame .ordinals _ (by decide) inside)
    (al.separate .frame .offsets _ (by decide) inside) (al.separate .frame .used _ (by decide) inside)

/-- The count read by the transmission setup is the actual scheduler's record count. -/
theorem image_count (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    (directoryFrame pub m 13).val = l.count :=
  (frame_slot image al pub hf (j := 13) (by decide)).trans loaded.2.2.1

/-- The descriptor cursor starts at the base of the allocated seven-word records. -/
theorem image_records (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 12 = Fin.ofNat _ l.records := by
  have h : (directoryFrame pub m 12).val = l.records :=
    (frame_slot image al pub hf (j := 12) (by decide)).trans loaded.2.1
  rw [← h, Fin.ofNat_val_eq_self]

/-- The separate ordinal cursor starts at its allocated base. -/
theorem image_ordinals (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 20 = Fin.ofNat _ l.ordinals := by
  have h : (directoryFrame pub m 20).val = l.ordinals :=
    (frame_slot image al pub hf (j := 20) (by decide)).trans loaded.2.2.2.2.2.2
  rw [← h, Fin.ofNat_val_eq_self]

/-- Each local destination interval fits a machine word and excludes the descriptor
and ordinal arrays. A pure sender has no destination to check. -/
def Range.directorySeparated (r : Range w) (self : Word w) (l : TableLayout) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧ ∀ a, l.contains .records a ∨ l.contains .ordinals a →
      a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

private theorem prefix_at (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (bits : ℕ → ℕ → Bool) (k : ℕ) (a : ℕ) (inside : l.contains .records a ∨ l.contains .ordinals a)
    (sep : ∀ i < k, (rows i).directorySeparated self l) :
    tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tableMemory,Range.apply]
    have prior := ih (fun i hi => sep i (hi.trans k.lt_succ_self))
    cases sel : (rows k).selected self with
    | none => exact prior
    | some role =>
      cases role with
      | none => exact prior
      | some mode =>
        let r := rows k
        have h := sep k k.lt_succ_self mode sel
        exact (rangeMemory_eq_of_outside mode pub (r.bank self) _ _ r.width.val a
          (fun d hd => (h d hd).1) (fun d hd => (h d hd).2 a inside)).trans prior

/-- At every iteration the physical load from the current memory reads the original
seven record words and the ordinal installed by the scheduler. -/
theorem image_directory (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (sep : ∀ j < l.count, (tableRange l m j).directorySeparated (directoryFrame pub m 0) l)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (hi : i < (directoryFrame pub m 13).val) :
    rangeAt (tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i)
      (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = tableRange l m i := by
  rw [image_count image al pub hf loaded] at hi
  rw [image_records image al pub hf loaded, image_ordinals image al pub hf loaded]
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  let M := tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i
  have stay (a : ℕ) (h : l.contains .records a ∨ l.contains .ordinals a) : M a = m a :=
    prefix_at _ _ _ bits i a h (fun j hj => sep j (hj.trans hi))
  have fieldAddr (k : Fin 7) : l.contains .records (7*i+l.records+k.val) := l.contains_record hi k.isLt
  have baseVal : base.val = 7*i+l.records := by
    have room := al.address (fieldAddr 0)
    have bound : l.records+i*7 < 2^w := by omega
    exact (cursorVal l.records 7 i bound).trans (by omega)
  have first : M base.val = m base.val := by
    rw [baseVal]
    exact stay _ (Or.inl (by simpa using fieldAddr 0))
  have field (k : Fin 7) : M (base + Fin.ofNat _ k.val).val = m (base + Fin.ofNat _ k.val).val := by
    have addr := fieldAddr k
    have bound := al.address addr
    rw [addFieldVal base k.val (baseVal ▸ bound),baseVal]
    exact stay _ (Or.inl addr)
  have ordinal : M ord.val = m ord.val := by
    have inside := l.contains_offset (a := .ordinals) hi
    have bound : l.ordinals+i*1 < 2^w := by simpa only [TableLayout.base, Nat.mul_one] using al.address inside
    have val : ord.val = l.ordinals+i := (cursorVal l.ordinals 1 i bound).trans (by rw [Nat.mul_one])
    rw [val]
    exact stay _ (Or.inr inside)
  change rangeAt M base ord = rangeAt m base ord
  unfold rangeAt
  congr 1
  · exact field 1
  · exact field 2
  · exact field 3
  · exact field 4
  · exact field 5
  · exact field 6

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionLegCapacity
section
/-! # Capacity of the two-hop schedule of the actual descriptor table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset Filter VPVNP.BurstRAM

/-- Bit width charged to this team's exterior budget by one descriptor. A
co-located pair is processed locally, and hence has zero exterior width. -/
def TableRow.exteriorWidth (r : TableRow) (u : ℕ) : ℕ :=
  if r.first ≠ r.second ∧ (r.first = u ∨ r.second = u) then r.width else 0

private theorem index_injective {R a b c d : ℕ} (hb : b < R) (hd : d < R)
    (h : a*R+b = c*R+d) : a = c ∧ b = d := by
  have smaller {x y p q : ℕ} (hxy : x < y) (hp : p < R) : x*R+p < y*R+q := by
    have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hxy)
    rw [Nat.succ_mul] at h
    omega
  have eq : a = c := by
    rcases lt_trichotomy a c with hlt | eq | hgt
    · exact False.elim ((smaller (q := d) hlt hb).ne h)
    · exact eq
    · exact False.elim ((smaller (q := b) hgt hd).ne h.symm)
  subst c
  exact ⟨rfl,by omega⟩

/-- A valid row-major pair key identifies precisely one unordered pair. -/
theorem TableLayout.pairKey_eq_iff (l : TableLayout) {a b c d : ℕ}
    (ha : a < l.teams) (hb : b < l.teams) (hc : c < l.teams) (hd : d < l.teams) :
    l.pairKey a b = l.pairKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := index_injective (max_lt ha hb) (max_lt hc hd) h
    change min a b = min c d at lo
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [TableLayout.pairKey, min_comm, max_comm]

private theorem demand_rows (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u v : Fin l.teams) :
    Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count,
      if (row i).first ≠ (row i).second ∧
        ((row i).first = u.val ∧ (row i).second = v.val ∨ (row i).first = v.val ∧ (row i).second = u.val)
      then (row i).width else 0 := by
  by_cases e : u = v
  · subst v
    rw [Routing.demand, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro i _
    split
    next h => exact False.elim (h.1 ((h.2.elim id id).1.trans (h.2.elim id id).2.symm))
    next => rfl
  · have mono : Monotone (@Fin.val l.teams) := fun _ _ h => h
    simp only [Routing.demand, ite_eq_right e, TableLayout.widthMatrix, TableLayout.pairWidth,
      mono.map_min, mono.map_max]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := labels i (mem_range.mp hi)
    simp only [← show l.pairKey u.val v.val = min u.val v.val*l.teams+max u.val v.val from rfl,
      l.pairKey_eq_iff ha hb u.isLt v.isLt]

private theorem row_width_sum {R : ℕ} (r : TableRow) (u : Fin R) (ha : r.first < R) (hb : r.second < R) :
    (∑ v : Fin R, if r.first ≠ r.second ∧
      (r.first = u.val ∧ r.second = v.val ∨ r.first = v.val ∧ r.second = u.val)
      then r.width else 0) = r.exteriorWidth u := by
  by_cases eq : r.first = r.second
  · simp [eq, TableRow.exteriorWidth]
  simp only [TableRow.exteriorWidth, ne_eq, eq, not_false_eq_true, true_and]
  by_cases a : r.first = u.val
  · have b : r.second ≠ u.val := fun h => eq (a.trans h.symm)
    let t : Fin R := ⟨r.second,hb⟩
    have partner (v : Fin R) : r.second = v.val ↔ v = t :=
      ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
    simp [a, b, partner]
  · by_cases b : r.second = u.val
    · let t : Fin R := ⟨r.first,ha⟩
      have partner (v : Fin R) : r.first = v.val ↔ v = t :=
        ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
      simp [a, b, partner]
    · simp [a, b]

/-- Summing the table-driven demand over all partners counts every incident
nonlocal descriptor once, with its entire width, and counts local rows zero times. -/
theorem TableLayout.demand_sum_eq (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u : Fin l.teams) :
    ∑ v, Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count, (row i).exteriorWidth u := by
  simp_rw [demand_rows l row labels]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact row_width_sum _ _ (labels i (mem_range.mp hi)).1 (labels i (mem_range.mp hi)).2

/-- At the manuscript's rounded link scale, the actual per-team widths of the
descriptor table guarantee room for the common prefix and both directions of
every physical block. The threshold precedes the team count and table. -/
theorem eventually_table_leg_capacity {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : TableLayout) (row : ℕ → TableRow),
      (∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) → ∀
      (hR : 2 < l.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) → (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) →
      f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      ∀ u v, f.header + Routing.legLoad hR (l.widthMatrix row) u v +
        Routing.legLoad hR (l.widthMatrix row) v u ≤ f.capacity := by
  filter_upwards [Routing.eventually_fit_block hξ gap] with n h
  intro l row labels hR f procs teams header link budget u v
  have widthBudget (x : Fin l.teams) := (l.demand_sum_eq row labels x).le.trans (budget x)
  simpa only [BroadcastFrame.capacity, link, Nat.mul_comm f.processors] using
    h f.processors l.teams f.header hR procs teams header (l.widthMatrix row) widthBudget u v

/-- At every sufficiently large length, the actual memory image supplies the endpoint
schedule, both addresses of the relay traversal, and the fitted span of every native
row. Only the descriptor widths enter the incident exterior budget. -/
theorem eventually_table_schedule {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ) (l : TableLayout) (row : ℕ → TableRow)
      (before : ℕ → ℕ) (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame)
      (teams : f.teams = l.teams),
      l.Image row before (readings m) → l.Allocated w → l.RowsFit w row → l.recordsMatch row before →
      (pub 0).val = l.frame → l.frameFields before → f.At (readings pub) (readings m) →
      f.Fits w (pub 0).val → (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) →
      (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) → f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      Transmission.Schedule f (Transmission.tableWidth l row teams) pub m ∧
      RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) (readings pub) (readings m) f.team ∧
      ∀ i < l.count, Transmission.ScheduledRange f (Transmission.tableWidth l row teams)
        (Transmission.tableRange l m i) := by
  filter_upwards [eventually_table_leg_capacity hξ gap] with n cap
  intro w l row before pub m f teams image al rowsFit initial hf loaded im fit scale head link budget
  have capacity := cap l row (fun i hi => (rowsFit.labels i hi).2) al.teamCount f fit.procs scale head link budget
  exact ⟨Transmission.Schedule.of_table image al pub hf loaded f im fit teams capacity,
    image.relayRooms al (readings pub) hf loaded f im fit capacity,
    fun _ hi => Transmission.ScheduledRange.of_table image al rowsFit initial f teams hi⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionMultiplicity
section
/-! # Multiplicity of the physical transmission program

An assignment consists of exactly one bit for each locally shared slot. Every
permitted assignment gives one returning native history, and every such history
has a permitted assignment. Remote sends are checked against the actual source
word along the memory trajectory of that assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Two chronological streams agree exactly when their assignments agree at every
locally shared slot. There are no spurious choices from padding or other teams. -/
theorem tableChoiceBits_eq_iff_slot_eq (rows : ℕ → Range w) (self : Word w) (a b : ℕ → ℕ → Bool) (k : ℕ) :
    tableChoiceBits rows self a k = tableChoiceBits rows self b k ↔
      ∀ i < k, (rows i).selected self = some (some .sharedHere) →
        ∀ j < (rows i).width.val, a i j = b i j := by
  simp only [tableChoiceBits_eq_iff, Range.choiceBits_eq_iff]

/-- Admitted words have one position per locally shared slot and pass every physical
role check on the actual successive memories. -/
def PermittedWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  {b : Fin (choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val) → Bool //
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val = List.ofFn b}

/-- A native return, retaining the complete chronological trace, final registers and memory. -/
def TableReturn (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros transmitRanges s m z.1 z.2.1 z.2.2}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Every opcode of the entire transmit-ranges traversal is native. -/
theorem transmitRanges_native : ∀ pc, transmitRanges.program.tag pc = .native := by decide

/-- Replaying any admitted representative of a returned choice word gives the actual
final memory, the incident-only cost bound and positive sign at every transmission event. -/
theorem table_return_effects (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
      (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i))
    (r : TableReturn pub macros s m)
    (word : r.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits rows
      (directoryFrame pub m 0) bits (directoryFrame pub m 13).val) :
    r.val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      traceCost r.val.1 ≤ setup.slots + (20 + decision.depth)*(directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 ∧
      ∀ e ∈ r.val.1, e.sign = .plus := by
  obtain ⟨fs,u,canon,cb,cost⟩ := table_runs_bits rows pub macros m s bits table allowed
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = r.val.1.flatMap TeamRAM.Event.choices ++ [] :=
    congrArg (· ++ []) (cb.trans word.symm)
  obtain ⟨et,_,em⟩ := DiagonalResidueRAM.unique_returns transmitRanges_native canon r.property he
  exact ⟨em.symm,et ▸ cost,r.property.positive (by decide)⟩

/-- A guess-preserving bijection between the finite permitted slot assignments and the
actual returning execution histories of the sparse transmission program. -/
theorem table_return_equiv (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (safe : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      (rows i).arithmeticSafe (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i)) :
    ∃ e : PermittedWords rows pub m ≃ TableReturn pub macros s m,
      ∀ b, (e b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val := by
  classical
  have make (b : PermittedWords rows pub m) : ∃ r : TableReturn pub macros s m,
      r.val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val := by
    obtain ⟨bits,ok,h⟩ := b.property
    obtain ⟨es,t,run,stream,_⟩ := table_runs_bits rows pub macros m s bits (table bits) ok
    exact ⟨⟨⟨es,t,_⟩,run⟩,stream.trans h⟩
  choose f hf using make
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, hf⟩
  · intro a b he
    apply Subtype.ext
    exact List.ofFn_injective ((hf a).symm.trans (he ▸ hf b))
  · intro r
    obtain ⟨bits,ok,_,he⟩ := table_sound rows pub macros m s table safe r.property
    let xs := tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val
    let k := choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val
    have hk : xs.length = k := tableChoiceBits_length ..
    let b (j : Fin k) := xs[j.val]'(j.isLt.trans_eq hk.symm)
    have hx : List.ofFn b = xs := by
      apply List.ext_getElem (by simp [hk])
      intro i _ _
      simp [b]
    let a : PermittedWords rows pub m := ⟨b,bits,ok,hx.symm⟩
    refine ⟨a, ?_⟩
    have hstream : (f a).val.1.flatMap TeamRAM.Event.choices ++ [] =
        r.val.1.flatMap TeamRAM.Event.choices ++ [] := by rw [hf, he]; exact congrArg (· ++ []) hx
    obtain ⟨het,heb,hem⟩ := DiagonalResidueRAM.unique_returns transmitRanges_native (f a).property r.property hstream
    exact Subtype.ext (Prod.ext het (Prod.ext heb hem))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATransmissionTicks
section
/-! # Native cost of copying or checking assigned transmission bits

A team scans every public row once. An interval contributes per-bit work only
when the team is an endpoint. This includes co-located shared intervals whose
bits are guessed once, and co-located data copied directly to their cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Finset

variable {w : ℕ}

/-- The payload work of any active mode costs at most 107 native ticks per
bit, including its cursor and loop guard. -/
theorem Range.teamCost_le_roleBits (r : Range w) (self : Word w) :
    r.teamCost self ≤ 107*(if self = r.teamA ∨ self = r.teamB then r.width.val else 0) := by
  by_cases h : self = r.teamA ∨ self = r.teamB
  · rw [ite_eq_left h]
    unfold Range.teamCost
    cases r.selected self with
    | none => simp
    | some role =>
      cases role with
      | none => simp [payloadCost]
      | some mode =>
        change r.width.val*(mode.bitCode.slots+2) ≤ 107*r.width.val
        rw [Nat.mul_comm 107]
        exact Nat.mul_le_mul_left _ (by cases mode <;> decide)
  · obtain ⟨ha,hb⟩ := not_or.mp h
    simp [Range.teamCost,Range.selected,decision,Decision.role,Range.bank,ha,hb,payloadCost]
    split <;> (try split) <;> rfl

/-- Bit charge on the sending and receiving ends can be bounded by the four
actual counters used in the cube allocation. Co-located intervals are charged
at most twice in the upper bound. -/
theorem sum_teamCost_le {N R : ℕ} (rows : ℕ → Range w) (self : Word w) (u : Fin R)
    (src dst : Fin N → Fin R) (data : Fin N → Bool)
    (ends : ∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧
      (self = (rows i).teamB ↔ dst i = u)) :
    ∑ i ∈ range N, (rows i).teamCost self ≤
      107*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u +
        Routing.teamBits src (fun i ↦ (rows i).width.val) data u) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Routing.teamBits, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  apply ((rows i).teamCost_le_roleBits self).trans
  simp only [(ends i).1,(ends i).2]
  apply Nat.mul_le_mul_left
  by_cases ha : src i = u <;> by_cases hb : dst i = u <;> cases data i <;> simp [ha,hb]

/-- With the allocated shared and incoming data widths and the literal-source
budget of §7, the concrete bound for the entire native transmission pass
is linear in the public descriptor count and the exterior budget. -/
theorem eventually_transmitTicks {ξ α : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (r N R : ℕ) (rows : ℕ → Range w) (self : Word w) (u : Fin R)
      (src dst : Fin N → Fin R) (data : Fin N → Bool),
      (∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧ (self = (rows i).teamB ↔ dst i = u)) →
      256*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u) ≤ TeamScales.exterior ξ r n →
      Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤ 3*r*TeamScales.literal α n →
      setup.slots+(20+decision.depth)*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤
        24*(N+1)+TeamScales.exterior ξ r n := by
  filter_upwards [TeamScales.eventually_literals_le gap 768] with n hn
  intro r N R rows self u src dst data ends assigned outgoing
  have large := hn r
  have outer : 256*Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤
      TeamScales.exterior ξ r n := by
    have h := Nat.mul_le_mul_left 256 outgoing
    have eq : 256*(3*r*TeamScales.literal α n) = 768*r*TeamScales.literal α n := by ring
    exact (h.trans_eq eq).trans large
  have cost := sum_teamCost_le rows self u src dst data ends
  change 19+24*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤ _
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
