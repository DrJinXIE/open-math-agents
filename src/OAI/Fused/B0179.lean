-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0135
import OAI.Fused.B0159x0
import OAI.Fused.B0104
import OAI.Fused.B0134
import OAI.Fused.B0137
import Mathlib.Tactic.FinCases
import OAI.Fused.B0074x0
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Fused.B0061x1
import OAI.Fused.B0161
import OAI.Fused.B0131x3
import Mathlib.Data.Fintype.BigOperators
import OAI.Fused.B0076x4
import Mathlib.Algebra.Order.Floor.Ring

-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitWord
section
/-! # Word staging for consecutive time-zero team records

The finite word scanner restores its source and overwrites its destination. Copy, increment,
fixed literals and a left shift with a specified low bit suffice to form the five words of
a read or write half and advance the current address. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape TapeWord

/-- The unread input, the running address, and the physical record buffer. -/
inductive Port where
  | bits | cursor | buffer (p : RecordBuffer.Port)
  deriving DecidableEq, Fintype

/-- A staging scan copies the cursor to a field, or advances it from the last address field. -/
inductive Move where
  | stage (j : Fin 5) | advance

/-- Source of the scan. -/
def Move.src : Move → Port
  | .stage _ => .cursor
  | .advance => .buffer (.field 1)

/-- Destination overwritten by the scan. -/
def Move.dst : Move → Port
  | .stage j => .buffer (.field j)
  | .advance => .cursor

private def ports (m : Move) : ScanPort → Port
  | .left => m.src
  | .right => .buffer .temp
  | .tmp => .buffer .output
  | .out => m.dst

private theorem ports_inj (m : Move) : Function.Injective (ports m) := by
  intro i j h
  cases m <;> cases i <;> cases j <;> simp_all [ports, Move.src, Move.dst]

/-- Word transformations in the two initialization records and the address counter. -/
inductive Op where
  | copy | literal (n : ℕ) | double (phase : Bool) | increment

/-- Numeric interpretation; taking the word residue implements fixed-width arithmetic. -/
def Op.eval (op : Op) (a : ℕ) : ℕ :=
  match op with
  | .copy => a
  | .literal n => n
  | .double p => 2*a+p.toNat
  | .increment => a+1

private def normal {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

private def scan {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A) (a : A) :=
  FiniteRoutine.ofStackCode (Operand.code step) (ports m) (.clear a) normal

private theorem scan_runs {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A)
    (a final : A) (s : Stacks Port) (z : List Bool) {t : ℕ}
    (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = [])
    (h : StackRuns (Operand.code step) t (.clear a) (scanStacks (s m.src) [] [] (s m.dst))
      (.done final) (scanStacks (s m.src) [] [] z)) :
    (scan m step a).Runs t s (Function.update s m.dst z) := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports_inj m) (normal := normal) rfl
    (exit := .done final) rfl (fun q hn => by cases q <;> first | rfl | contradiction) h
  · intro i; cases i <;> first | rfl | exact ht | exact ho
  · intro i
    cases m <;> cases i <;> simp [ports, Move.dst, Move.src, scanStacks, ht, ho]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk .out)) ..

private def delay (prev b : Bool) := (prev, b)
private def inc (carry b : Bool) := (b ^^ carry, b && carry)

private theorem delay_spec (p : Bool) (xs : List Bool) :
    (Operand.emitted delay p xs).1.length = xs.length ∧
    value (Operand.emitted delay p xs).1 + 2^xs.length * (Operand.emitted delay p xs).2.toNat =
      p.toNat + 2*value xs := by
  induction xs generalizing p with
  | nil => simp [Operand.emitted, value]
  | cons b xs ih =>
    obtain ⟨hl, hv⟩ := ih b
    simp only [Operand.emitted, delay, List.length_cons, hl, value, pow_succ]
    constructor
    · trivial
    · rw [show 2^xs.length*2*(Operand.emitted delay b xs).2.toNat =
          2*(2^xs.length*(Operand.emitted delay b xs).2.toNat) by ring]
      omega

private theorem inc_emitted (p : Bool) (xs : List Bool) :
    Operand.emitted inc p xs = UnaryWord.incScan p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => simp [Operand.emitted, UnaryWord.incScan, inc, ih]

/-- Fixed named-stack word table. Its number of control states depends only on the operation. -/
def load (m : Move) : Op → FiniteRoutine Port
  | .copy => scan m Operand.copyBit ()
  | .literal n => scan m (Operand.literalBit n) (Fin.last n)
  | .double p => scan m delay p
  | .increment => scan m inc true

/-- The word scanner performs one pass in each direction and clears the old destination. -/
theorem load_runs {w : ℕ} (m : Move) (op : Op) (s : Stacks Port) (a : Word w)
    (hs : s m.src = wordBits a) (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = []) :
    (load m op).Runs ((s m.dst).length + 7*w+3) s
      (Function.update s m.dst (wordBits (Fin.ofNat (2^w) (op.eval a.val)))) := by
  let xs := wordBits a
  have len : xs.length = w := length_wordBits _
  cases op with
  | copy =>
    have ha : Fin.ofNat (2^w) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [Op.eval, ha]
    apply scan_runs m _ _ () _ _ ht ho
    simpa only [hs, length_wordBits] using Operand.copy_run (wordBits a) (s m.dst)
  | literal n =>
    obtain ⟨z, hr⟩ := Operand.literal_run n a (s m.dst)
    apply scan_runs m _ _ z _ _ ht ho
    simpa only [hs, Op.eval] using hr
  | double p =>
    obtain ⟨hl, hv⟩ := delay_spec p xs
    let z := Operand.emitted delay p xs
    have hlo := value_lt z.1
    rw [show z.1.length = w from hl.trans len] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (2*a.val+p.toNat)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl.trans len)
      rw [value_wordBits, Fin.val_ofNat, Nat.add_comm]
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) hv
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, xs, length_wordBits, Op.eval, ← he] using Operand.run delay p xs (s m.dst)
  | increment =>
    let z := UnaryWord.incScan true xs
    have hl : z.1.length = w := (UnaryWord.incScan_length ..).trans len
    have hlo := value_lt z.1
    rw [hl] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (a.val+1)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl)
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) (UnaryWord.incScan_value true xs)
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits,
        Bool.toNat_true, Fin.val_ofNat] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, inc_emitted, xs, length_wordBits, Op.eval, ← he] using Operand.run inc true xs (s m.dst)

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitRecord
section
/-! # Building the two physical slots for a time-zero team input word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization
open BurstRAM (wordBits)

/-- Width-limited integer written as one tape word. -/
abbrev word (w a : ℕ) : Word w := Fin.ofNat (2^w) a

/-- Physical read or write half of the initialization of one input bit. -/
def half (w a : ℕ) (b phase : Bool) : WordRecord w :=
  ⟨if phase then .write else .read, word w a, word w (phase && b).toNat, 0,
    word w (2*a+phase.toNat)⟩

/-- The corresponding four-word probe, before expansion into two ordered slots. -/
def probe (w a : ℕ) (b : Bool) : TeamRecords.Record (Word w) :=
  ⟨a, 0, 0, word w b.toNat⟩

/-- Both serialized halves are the physical representation of the time-zero probe. -/
theorem halves_eq_wordPair (w a : ℕ) (b : Bool) (h : 2*a+1 < 2^w) :
    [half w a b false, half w a b true] = TeamTapeSorting.wordPair (probe w a b)
      (show TeamTapeSorting.ProbeFits (probe w a b) from ⟨h, Nat.two_pow_pos w⟩) := by
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [WordRecord.ofRecord, WordRecord.record, half, word, probe, TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show a < 2^w by omega),
      Nat.mod_eq_of_lt (show 2*a < 2^w by omega), Nat.mod_eq_of_lt h]

/-- The five field computations in their physical serialization order. -/
def fieldOp (phase b : Bool) : Fin 5 → Op :=
  ![.literal (if phase then 3 else 2), .copy, .literal (phase && b).toNat, .literal 0, .double phase]

private theorem field_value {w a : ℕ} (hw : 2 ≤ w) (ha : a < 2^w) (phase b : Bool) (j : Fin 5) :
    word w ((fieldOp phase b j).eval (word w a).val) =
      (recordFormat hw).words (some (half w a b phase)) j := by
  have small : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^w)) = _; simp [fieldOp, Op.eval, word, half,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 2 < 2^w by omega),
      Nat.mod_eq_of_lt (show 3 < 2^w by omega), recordFormat] <;> rfl)

/-- Between emissions the cursor and unread bits remain in their own ports; staged words
are bounded in length, and the buffer contains precisely the indicated record prefix. -/
structure Ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool)
    (rs : List (WordRecord w)) (s : Stacks Port) : Prop where
  bits : s .bits = bs
  cursor : s .cursor = BurstRAM.wordBits (word w a)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem updateField (ready : Ready hw H a bs rs s) (j : Fin 5) (z : Word w) :
    Ready hw H a bs rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)) := by
  refine ⟨by simpa using ready.bits, by simpa using ready.cursor, ?_, ?_⟩
  · rcases ready.buffer with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private def stage (phase b : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load (.stage j) (fieldOp phase b j)).followedBy (stage phase b js)

private theorem stage_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w) (phase b : Bool)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*w+3)+1 ∧ (stage phase b js).Runs t s out ∧
      Ready hw H a bs rs out ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half w a b phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,by simp⟩
  | cons j js ih =>
    let z := (recordFormat hw).words (some (half w a b phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)
    have run := load_runs (.stage j) (fieldOp phase b j) s (word w a) ready.cursor
      ready.buffer.scratch ready.buffer.output
    simp only [Move.dst, field_value hw ha] at run
    obtain ⟨t,out,ht,hr,hs,hf⟩ := ih (s := mid) (updateField ready j z)
    refine ⟨_, out, ?_, run.followedBy hr, hs, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*w+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid,z]

/-- Stage a complete five-word slot, then append it to the physical reverse buffer. -/
def emitHalf (phase b : Bool) : FiniteRoutine Port :=
  (stage phase b (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emission restores the address and consumes exactly one free slot. Field one keeps the
address available to the subsequent increment even after the final write. -/
theorem emitHalf_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w)
    (free : rs.length < 4*H) (phase b : Bool) :
    ∃ t out, t ≤ 65*w+28 ∧ (emitHalf phase b).Runs t s out ∧
      Ready hw H a bs (rs ++ [half w a b phase]) out ∧
      out (.buffer (.field 1)) = BurstRAM.wordBits (word w a) := by
  obtain ⟨t,mid,ht,hr,hm,hfields⟩ := stage_runs ready ha phase b (List.finRange 5)
  let r := half w a b phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k := installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*w+12) mid out := by
    exact RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ he => Port.buffer.inj he) em (fun _ => rfl) hu
      (fun _ hk => ho hk)
  refine ⟨_,out,?_,hr.followedBy he,?_,?_⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨(ho (by simp)).trans hm.bits, (ho (by simp)).trans hm.cursor, ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]
      exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j
  · rw [hu]
    simpa [small, RecordBuffer.emitted, r, recordFormat, half] using hf 1

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmit
section
/-! # Emitting the team's time-zero input records

One finite named-stack table consumes a consecutive segment of arbitrary input bits. Each
bit contributes the read of a zero followed by the write of its value at the running global
address. The table preserves already buffered records and returns before the next processor
phase. Its deterministic execution bound is linear in the number of input bits times the
physical word width. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- All time-zero probes supplied by this input segment. -/
def probes (w : ℕ) : ℕ → List Bool → List (TeamRecords.Record (Word w))
  | _, [] => []
  | a, b :: bs => probe w a b :: probes w (a+1) bs

/-- Canonical read/write halves in the order emitted. -/
def records (w : ℕ) : ℕ → List Bool → List (WordRecord w)
  | _, [] => []
  | a, b :: bs => half w a b false :: half w a b true :: records w (a+1) bs

/-- Reading back the emitted words recovers exactly the expanded input-initialization
probes at successive addresses. -/
theorem records_decode {w a : ℕ} (bs : List Bool) (hf : 2*(a+bs.length) ≤ 2^w) :
    (records w a bs).map WordRecord.record = (probes w a bs).flatMap TeamRecords.pair := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hf
    have ha : 2*a+1 < 2^w := by omega
    have hp := TeamTapeSorting.wordPair_decode (probe w a b) ⟨ha, Nat.two_pow_pos w⟩
    rw [← halves_eq_wordPair w a b ha] at hp
    have rest := ih (a := a+1) (by omega)
    simpa only [records, probes, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] using congrArg₂ (fun l r : List _ => l ++ r) hp rest

@[simp] theorem length_records (w a : ℕ) (bs : List Bool) :
    (records w a bs).length = 2*bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [records, List.length_cons, ih]; omega

private def step (b : Bool) : FiniteRoutine Port :=
  ((emitHalf false b).followedBy (emitHalf true b)).followedBy (load .advance .increment)

/-- Finite control independent of word width, starting address, and input length. -/
def program : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop Port.bits (fun _ => true) (step false).body (step true).body)

/-- Time allowed for the two staged emissions, one increment, and one input pop per bit. -/
def budget (w count : ℕ) : ℕ := count*(138*w+60)+1

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem popReady {b : Bool} (ready : Ready hw H a (b :: bs) rs s) :
    Ready hw H a bs rs (Function.update s .bits bs) := by
  exact ⟨Function.update_self .., by simpa using ready.cursor, ready.buffer, ready.fields⟩

private theorem step_runs (ready : Ready hw H a bs rs s) (b : Bool)
    (ha : a < 2^w) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 138*w+59 ∧ (step b).Runs t s out ∧
      Ready hw H (a+1) bs (rs ++ [half w a b false,half w a b true]) out := by
  obtain ⟨t₁,mid,h₁,r₁,m,_⟩ := emitHalf_runs ready ha (by omega) false b
  obtain ⟨t₂,next,h₂,r₂,n,hn⟩ := emitHalf_runs m ha (by simp; omega) true b
  have r₃ := load_runs .advance .increment next (word w a) hn n.buffer.scratch n.buffer.output
  rw [Move.dst, n.cursor, length_wordBits, Op.eval, show (word w a).val = a from Nat.mod_eq_of_lt ha] at r₃
  let out := Function.update next .cursor (BurstRAM.wordBits (word w (a+1)))
  have same : (rs ++ [half w a b false]) ++ [half w a b true] =
      rs ++ [half w a b false,half w a b true] := by simp
  rw [same] at n
  exact ⟨_,out,by omega,(r₁.followedBy r₂).followedBy r₃,
    ⟨by simpa [out] using n.bits, Function.update_self .., n.buffer, n.fields⟩⟩

/-- Starting with an arbitrary admitted prefix, the single table appends the two canonical
initialization halves for each input bit and returns its exact stopping cost. -/
theorem runs (ready : Ready hw H a bs rs s)
    (fits : 2*(a+bs.length) ≤ 2^w) (free : rs.length+2*bs.length ≤ 4*H) :
    ∃ t out, t ≤ budget w bs.length ∧ program.Runs t s out ∧
      Ready hw H (a+bs.length) [] (rs ++ records w a bs) out := by
  induction bs generalizing a rs s with
  | nil =>
    exact ⟨1,s,by simp [budget],Routine.Runs.popLoop_empty Port.bits (fun _ => true)
      (step false).body (step true).body ready.bits, by simpa [records] using ready⟩
  | cons b bs ih =>
    simp only [List.length_cons] at fits free
    obtain ⟨n,mid,hn,hr,hm⟩ := step_runs (popReady ready) b (by omega) (by omega)
    obtain ⟨m,out,ht,htail,hout⟩ := ih hm (by omega) (by simp; omega)
    refine ⟨1+n+m,out,?_,?_,?_⟩
    · unfold budget at ht ⊢
      rw [List.length_cons, Nat.succ_mul bs.length (138*w+60)]; omega
    · exact Routine.Runs.popLoop_continue Port.bits (fun _ => true) (step false).body (step true).body
        ready.bits rfl (by cases b <;> exact hr) htail
    · simpa only [records, List.length_cons, List.append_assoc, List.cons_append, List.nil_append,
        show a+1+bs.length = a+(bs.length+1) by omega] using hout

/-- The deterministic run consumes one path and stops on every bit stream, giving the
residual clock and the appended record buffer to the caller. -/
theorem spec (ready : Ready hw H a bs rs s) (fits : 2*(a+bs.length) ≤ 2^w)
    (free : rs.length+2*bs.length ≤ 4*H) (fuel : ℕ) (enough : budget w bs.length ≤ fuel) :
    ∃ t out, t ≤ budget w bs.length ∧ Ready hw H (a+bs.length) [] (rs ++ records w a bs) out ∧
      (∀ c, program.body.count c fuel s = c (fuel-t) out) ∧
      ∀ c, program.body.AllStops c fuel s ↔ c (fuel-t) out := by
  obtain ⟨t,out,ht,run,ho⟩ := runs ready fits free
  have he : fuel-t+t = fuel := by omega
  exact ⟨t,out,ht,ho,fun c => by simpa only [he] using run.count_eq c (fuel-t),
    fun c => by simpa only [he] using run.allStops_iff c (fuel-t)⟩

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitChunks
section
/-! # Reassembling time-zero records across processor input segments

The start address of a processor is the sum of preceding header lengths. Empty
headers contribute no records. Joining the separate read/write buffers in address order
therefore gives exactly the initialization prefix of the global chronological transcript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMSerialization

/-- A split in the bit stream gives a split between whole read/write pairs. -/
theorem records_append (w a : ℕ) (first second : List Bool) :
    records w a (first ++ second) =
      records w a first ++ records w (a+first.length) second := by
  induction first generalizing a with
  | nil => simp [records]
  | cons b bs ih =>
    simp only [List.cons_append, records, List.length_cons, ih]
    rw [show a+1+bs.length = a+(bs.length+1) by omega]

/-- Successive physical record segments, concatenated in processor order. -/
def chunkRecords (w : ℕ) : ℕ → List (List Bool) → List (WordRecord w)
  | _, [] => []
  | a, chunk :: rest => records w a chunk ++ chunkRecords w (a+chunk.length) rest

/-- The local buffers use the same absolute addresses as the unsplit global input. -/
theorem chunkRecords_eq (w a : ℕ) (chunks : List (List Bool)) :
    chunkRecords w a chunks = records w a chunks.flatten := by
  induction chunks generalizing a with
  | nil => rfl
  | cons _ _ ih => simp only [chunkRecords, List.flatten_cons, records_append, ih]

private theorem probes_ofFn (w a n : ℕ) (f : Fin n → Bool) :
    probes w a (List.ofFn f) = List.ofFn (fun i : Fin n => probe w (a+i.val) (f i)) := by
  induction n generalizing a with
  | zero => simp [probes]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [probes, Fin.val_zero, Nat.add_zero, Fin.val_succ, ih]
    apply congrArg (_ :: ·)
    apply congrArg List.ofFn
    funext i
    rw [show a+1+i.val = a+(i.val+1) by omega]

/-- Absolute start of row `i`, after all physically preceding header bits. -/
def rowStart {n : ℕ} (chunks : Fin n → List Bool) (i : Fin n) : ℕ :=
  ((List.ofFn chunks).take i.val).flatten.length

/-- Reassemble the fixed finite site banks using each row's explicit public start address. -/
theorem chunkRecords_ofFn (w a n : ℕ) (chunks : Fin n → List Bool) :
    chunkRecords w a (List.ofFn chunks) =
      (List.ofFn fun i => records w (a+rowStart chunks i) (chunks i)).flatten := by
  induction n generalizing a with
  | zero => simp [chunkRecords]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, chunkRecords, List.flatten_cons, ih]
    simp [rowStart, List.ofFn_succ, Nat.add_assoc]

/-- Memory on time-zero input words, extended by zero past the prescribed header. -/
def headerWord (w : ℕ) (bs : List Bool) (i : ℕ) : Word w :=
  word w (bs[i]?.getD false).toNat

/-- The four-word probes reconstructed from the local header bits are precisely the
records of the paper's time-zero initialization accesses from zero memory. -/
theorem probes_initialization (w : ℕ) (bs : List Bool) :
    probes w 0 bs = TeamRecords.transcript (fun _ => 0)
      (TeamRecords.initialization bs.length (headerWord w bs)) := by
  have h := TeamRecords.transcript_initialization bs.length (headerWord w bs) []
  simp only [List.append_nil, TeamRecords.transcript] at h
  have enumerated := probes_ofFn w 0 bs.length (fun i => bs[i.val])
  rw [List.ofFn_getElem] at enumerated
  rw [h, enumerated]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < bs.length := by simpa using hi
    simp [probe, headerWord, List.getElem?_eq_getElem hi']

/-- Joining independently emitted buffers gives the exact read/write expansion of the
global time-zero initialization. All later instructions may start from this same memory. -/
theorem chunkRecords_decode {w : ℕ} (chunks : List (List Bool))
    (fit : 2*chunks.flatten.length ≤ 2^w) :
    (chunkRecords w 0 chunks).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization chunks.flatten.length
        (headerWord w chunks.flatten))).flatMap TeamRecords.pair := by
  rw [chunkRecords_eq, records_decode _ (by simpa using fit), probes_initialization]

/-- Reading all processor rows in order yields the exact paired initialization records
from the single flattened input header. -/
theorem rows_decode {w n : ℕ} (chunks : Fin n → List Bool)
    (fit : 2*(List.ofFn chunks).flatten.length ≤ 2^w) :
    ((List.ofFn fun i => records w (rowStart chunks i) (chunks i)).flatten).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization (List.ofFn chunks).flatten.length
        (headerWord w (List.ofFn chunks).flatten))).flatMap TeamRecords.pair := by
  have eq := chunkRecords_ofFn w 0 n chunks
  simp only [Nat.zero_add] at eq
  rw [← eq]
  exact chunkRecords_decode _ fit

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEmitSetup
section
/-! # Initializing the team record-buffer stacks from the processor's public fields

The padded binary starting address supplies the width for the zero word. Four scans
of the unary bucket capacity allocate every sorting slot. The header, the address
word, and the public capacity are preserved while the fixed named-stack table prepares
the cursor and buffer. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit.Setup

open VPVNP BurstRAM RAMTape

/-- Public data and named ports of the emitter. -/
inductive Port where
  | start | bucket | emit (p : TeamTapeInputEmit.Port)
  deriving DecidableEq, Fintype

private abbrev scratch := Port.emit (.buffer .temp)
private abbrev zeros := Port.emit (.buffer .zeros)
private abbrev remaining := Port.emit (.buffer .remaining)

private def copyCursor := SuccessorFields.prependCopy Port.start (.emit .cursor) scratch
private def zeroWord := WordCopy.mapWord scratch zeros (fun _ => false) .start
private def addSlots := WordCopy.mapWord scratch remaining (fun _ => true) .bucket

private def slotCopies : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => addSlots.followedBy (slotCopies k)

/-- Copy the starting address, form the zero word and install four free slots per
unit of the public capacity. -/
def setup : FiniteRoutine Port :=
  (copyCursor.followedBy zeroWord).followedBy (slotCopies 4)

/-- Initial public parameters and input bits, with empty scratch and record storage. -/
def input (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .start => wordBits (word w a)
  | .bucket => List.replicate H true
  | .emit .bits => bs
  | _ => []

/-- Public parameters preserved, cursor and empty record buffer installed. -/
def prepared (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .emit .cursor => wordBits (word w a)
  | .emit (.buffer .zeros) => List.replicate w false
  | .emit (.buffer .remaining) => List.replicate (4*H) true
  | p => input w H a bs p

private theorem slotCopies_runs (k H : ℕ) (s : Stacks Port) (hs : s scratch = [])
    (hH : (s .bucket).length = H) :
    (slotCopies k).Runs (k*(5*H+2)+1) s
      (Function.update s remaining (List.replicate (k*H) true ++ s remaining)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let mid := Function.update s remaining (List.replicate H true ++ s remaining)
    have h₁ : addSlots.Runs (5*H+2) s mid := by
      simpa [addSlots, mid, List.map_const', hH] using
        WordCopy.mapWord_run scratch remaining (fun _ => true) (by decide : Port.bucket ≠ scratch)
          (by decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs) (by simpa [mid] using hH)
    have run := h₁.followedBy h₂
    rw [show (k+1)*(5*H+2)+1 = (5*H+2)+(k*(5*H+2)+1) by ring, Nat.succ_mul k H, List.replicate_add]
    simpa only [slotCopies, mid, Function.update_self, Function.update_idem, List.append_assoc] using run

/-- Exact deterministic execution from the parsed layout and header. The table derives the
word width from the address and the free-slot marks from the bucket tally. -/
theorem setup_runs (w H a : ℕ) (bs : List Bool) :
    setup.Runs (10*w+20*H+13) (input w H a bs) (prepared w H a bs) := by
  let s := input w H a bs
  let x := Function.update s (.emit .cursor) (wordBits (word w a))
  let y := Function.update x zeros (List.replicate w false)
  have hx : copyCursor.Runs (5*w+2) s x := by
    simpa [copyCursor, s, x, input] using SuccessorFields.prependCopy_runs Port.start (.emit .cursor)
      scratch (by decide) (by decide) (by decide) s rfl
  have hy : zeroWord.Runs (5*w+2) x y := by
    simpa [zeroWord, x, y, s, input] using WordCopy.zero_template scratch zeros
      (by decide : Port.start ≠ scratch) (by decide) (by decide) x rfl rfl
  have hz := slotCopies_runs 4 H y rfl (by simp [y,x,s,input])
  have hout : Function.update y remaining (List.replicate (4*H) true ++ y remaining) =
      prepared w H a bs := by
    funext p; cases p with
    | start => rfl
    | bucket => rfl
    | emit q =>
      cases q with
      | bits => rfl
      | cursor => rfl
      | buffer r => cases r <;> simp [prepared,y,x,s,input]
  rw [hout] at hz
  simpa only [setup, show 5*w+2+(5*w+2)+(4*(5*H+2)+1) = 10*w+20*H+13 by omega] using
    (hx.followedBy hy).followedBy hz

/-- The prepared bank meets every entry condition of the physical initialization emitter. -/
theorem ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool) :
    Ready hw H a bs [] (prepared w H a bs ∘ Port.emit) :=
  ⟨rfl, rfl, ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩, fun _ => Nat.zero_le _⟩

end TeamTapeInputEmit.Setup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeHandoffCodec
section
/-!
# Physical decoding and serialization of a team successor frame

The status occupies one bit. The finite register count fixes the field order
in the control table. A reusable unary width stack delimits each field, so the
same table handles every word width. Both routines leave the following link
data at the indicated suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Codec

open VPVNP RAMTape BurstRAM

/-- Physical link, unary word width, scratch space, status and individual word stacks. -/
inductive Port (k : ℕ) where
  | wire | width | tmp | tag | field (i : Fin (k + 2))
  deriving DecidableEq, Fintype

variable {w k : ℕ}

private theorem words_length (f : Frame w k) : f.words.length = k + 2 := by
  cases f <;> simp [Frame.words]

/-- The word held on an individual field stack after decoding. -/
def fields (f : Frame w k) (i : Fin (k + 2)) : List Bool :=
  wordBits (f.words.get (Fin.cast (words_length f).symm i))

theorem fields_length (f : Frame w k) (i : Fin (k + 2)) : (fields f i).length = w :=
  length_wordBits _

theorem fields_flatten (f : Frame w k) :
    (List.ofFn (fields f)).flatten = f.words.flatMap wordBits := by
  have h := List.ofFn_congr (words_length f) (fun i => wordBits (f.words.get i))
  unfold fields
  rw [← h, List.ofFn_comp', List.ofFn_get, List.flatMap_def]

/-- The wire before decoding, with the unary width and empty destination stacks. -/
def incoming (k w : ℕ) (raw : List Bool) : Stacks (Port k)
  | .wire => raw
  | .width => List.replicate w true
  | _ => []

/-- Physical status and words of a frame, with subsequent wire bits ready to read. -/
def bank (f : Frame w k) (suffix : List Bool) : Stacks (Port k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tmp => []
  | .tag => [f.halted]
  | .field i => fields f i

private def wordPorts (i : Fin (k + 2)) : SuccessorFields.WordPort → Port k
  | .input => .wire
  | .width => .width
  | .tmp => .tmp
  | .out => .field i

private theorem wordPorts_injective (i : Fin (k + 2)) : Function.Injective (wordPorts i) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private def readWord (i : Fin (k + 2)) : FiniteRoutine (Port k) :=
  .ofStackCode SuccessorFields.wordCode (wordPorts i) .collect (fun q => decide (q = .done))

private theorem readWord_runs (i : Fin (k + 2)) (s : Stacks (Port k)) (data tail : List Bool)
    (hin : s .wire = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) : (readWord i).Runs (6 * data.length + 2) s
      (Function.update (Function.update s .wire tail) (.field i) (data ++ s (.field i))) := by
  let small := s ∘ wordPorts i
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective i)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro j
    cases j <;> simp [wordPorts, small]
  · intro j hj
    have hi : j ≠ .wire := Ne.symm (hj .input)
    have ho : j ≠ .field i := Ne.symm (hj .out)
    simp [hi, ho]

private def readWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (readWord i).followedBy (readWords is)

private def afterRead (s : Stacks (Port k)) (data : Fin (k + 2) → List Bool)
    (is : List (Fin (k + 2))) (tail : List Bool) : Stacks (Port k)
  | .wire => tail
  | .field i => if i ∈ is then data i ++ s (.field i) else s (.field i)
  | p => s p

private theorem readWords_runs (data : Fin (k + 2) → List Bool) (hdata : ∀ i, (data i).length = w)
    (is : List (Fin (k + 2))) (hd : is.Nodup) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = is.flatMap data ++ tail) (hw : s .width = List.replicate w true)
    (ht : s .tmp = []) :
    (readWords is).Runs (is.length * (6 * w + 2) + 1) s (afterRead s data is tail) := by
  induction is generalizing s with
  | nil =>
    have he : afterRead s data [] tail = s := by
      funext p
      cases p <;> simp_all [afterRead]
    rw [he, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap data ++ tail
    let mid := Function.update (Function.update s .wire rest) (.field i) (data i ++ s (.field i))
    have first : (readWord i).Runs (6 * w + 2) s mid := by
      rw [← hdata i]
      exact readWord_runs i s (data i) rest (by simpa [rest, List.append_assoc] using hin)
        (by simpa [hdata] using hw) ht
    obtain ⟨hni, hdis⟩ := List.nodup_cons.mp hd
    have last := ih hdis mid (by simp [mid, rest])
      (by simpa [mid] using hw) (by simpa [mid] using ht)
    have he : afterRead mid data is tail = afterRead s data (i :: is) tail := by
      funext p
      cases p with
      | field j => by_cases hj : j = i <;> simp_all [afterRead, mid]
      | wire | tag | width | tmp => simp [afterRead, mid]
    rw [he] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (6 * w + 2) + (6 * w + 2) + 1 =
        (6 * w + 2) + (is.length * (6 * w + 2) + 1) by omega]
    exact first.followedBy last

private def readTag (k : ℕ) : FiniteRoutine (Port k) :=
  .ofRoutine (Routine.popCase .wire (Routine.halt false)
    (Routine.push .tag false) (Routine.push .tag true))

private theorem readTag_runs (b : Bool) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = b :: tail) :
    (readTag k).Runs 2 s (Function.update (Function.update s .wire tail) .tag (b :: s .tag)) := by
  have push := Routine.runs_push (.tag : Port k) b (Function.update s .wire tail)
  simp only [Function.update_of_ne (show (Port.tag : Port k) ≠ .wire by simp)] at push
  cases b with
  | false => exact Routine.runs_popCase_false _ _ _ _ hin push
  | true => exact Routine.runs_popCase_true _ _ _ _ hin push

/-- Pop the status and then the fixed number of word fields. A missing tag or
premature end in a word reaches a rejecting halt. -/
def decode (k : ℕ) : FiniteRoutine (Port k) :=
  (readTag k).followedBy (readWords (List.finRange (k + 2)))

private theorem field_order (f : Frame w k) :
    (List.finRange (k + 2)).flatMap (fields f) = f.words.flatMap wordBits := by
  rw [List.flatMap_def, ← List.ofFn_eq_map, fields_flatten]

/-- Decode the actual checked link bits, including canonical zero PC and
registers for a halted predecessor. The width stack is restored even at width zero. -/
theorem decode_runs (f : Frame w k) (suffix : List Bool) :
    (decode k).Runs ((k + 2) * (6 * w + 2) + 3)
      (incoming k w (f.bits ++ suffix)) (bank f suffix) := by
  let raw := incoming k w (f.bits ++ suffix)
  let tail := f.words.flatMap wordBits ++ suffix
  let mid := Function.update (Function.update raw .wire tail) .tag [f.halted]
  have first : (readTag k).Runs 2 raw mid := readTag_runs f.halted raw tail rfl
  have last := readWords_runs (fields f) (fields_length f) (List.finRange (k + 2))
    (List.nodup_finRange _) mid suffix (by simp [mid, tail, field_order])
    (by simp [mid, raw, incoming]) (by simp [mid, raw, incoming])
  have he : afterRead mid (fields f) (List.finRange (k + 2)) suffix = bank f suffix := by
    funext p
    cases p <;> simp [afterRead, bank, mid, raw, incoming]
  rw [he, List.length_finRange] at last
  rw [show (k + 2) * (6 * w + 2) + 3 = 2 + ((k + 2) * (6 * w + 2) + 1) by omega]
  exact first.followedBy last

private def prependWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (prependWords is).followedBy (SuccessorFields.prependCopy (.field i) .wire .tmp)

private theorem prependWords_runs (is : List (Fin (k + 2))) (s : Stacks (Port k))
    (ht : s .tmp = []) (hw : ∀ i, (s (.field i)).length = w) :
    (prependWords is).Runs (is.length * (5 * w + 2) + 1) s
      (Function.update s .wire (is.flatMap (fun i => s (.field i)) ++ s .wire)) := by
  induction is with
  | nil =>
    simp only [prependWords, List.length_nil, Nat.zero_mul, Nat.zero_add, List.flatMap_nil,
      List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | cons i is ih =>
    let tail := is.flatMap (fun j => s (.field j)) ++ s .wire
    let mid := Function.update s .wire tail
    have first : (prependWords is).Runs (is.length * (5 * w + 2) + 1) s mid := ih
    have last := SuccessorFields.prependCopy_runs (Port.field i) .wire .tmp
      (by simp) (by simp) (by simp) mid (by simpa [mid] using ht)
    simp only [mid, Function.update_of_ne (show Port.field i ≠ .wire by simp), hw,
      Function.update_self, Function.update_idem] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (5 * w + 2) + (5 * w + 2) + 1 =
        is.length * (5 * w + 2) + 1 + (5 * w + 2) by omega]
    simp only [List.flatMap_cons, List.append_assoc]
    exact first.followedBy last

/-- Restore each source field while serializing onto the outgoing link, then prepend the status. -/
def serialize (k : ℕ) : FiniteRoutine (Port k) :=
  (prependWords (List.finRange (k + 2))).followedBy (SuccessorFields.prependCopy .tag .wire .tmp)

/-- The outgoing wire contains the canonical successor frame followed by its original suffix. -/
theorem serialize_runs (f : Frame w k) (suffix : List Bool) :
    (serialize k).Runs ((k + 2) * (5 * w + 2) + 8) (bank f suffix)
      (Function.update (bank f suffix) .wire (f.bits ++ suffix)) := by
  let mid := Function.update (bank f suffix) .wire (f.words.flatMap wordBits ++ suffix)
  have first : (prependWords (List.finRange (k + 2))).Runs
      ((k + 2) * (5 * w + 2) + 1) (bank f suffix) mid := by
    simpa only [List.length_finRange, bank, field_order, mid] using
      prependWords_runs (List.finRange (k + 2)) (bank f suffix) rfl (fields_length f)
  have last := SuccessorFields.prependCopy_runs (Port.tag : Port k) .wire .tmp
    (by simp) (by simp) (by simp) mid (by simp [mid, bank])
  simpa [serialize, mid, bank, Frame.bits, Nat.add_assoc] using first.followedBy last

end TeamTapeHandoff.Codec

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeHandoffLink
section
/-!
# Physical sender and receiver on a shared team link

The sender builds its message from the local field stacks before comparing it
with the guessed link. At the other endpoint the receiver reads those same
shared bits before the next part of its incident stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Link

open VPVNP.RAMTape

variable {w k : ℕ}

/-- The codec workspace and the independent incoming guess of the outgoing wire. -/
abbrev Port (k : ℕ) := Codec.Port k ⊕ Unit

/-- The fixed states of the sender's word serializer and bit comparison. -/
abbrev State (k : ℕ) := (Codec.serialize k).State ⊕ CompareState

private def afterWrite : Option (Codec.serialize k).State → State k
  | some q => .inl q
  | none => .inr (.left true)

private def comparePort : Bool → Port k
  | false => .inl .wire
  | true => .inr ()

private theorem comparePort_injective : Function.Injective (@comparePort k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The sender serializes the locally computed fields onto its wire workspace,
then compares that stack with the physical candidate until the first end test. -/
def sender (k : ℕ) : StackCode (Port k) (State k)
  | .inl q => ((Codec.serialize k).body.code q).rename Sum.inl afterWrite
  | .inr q => (compareCode q).rename comparePort Sum.inr

/-- Workspace with the local successor fields and the physical guess on a separate stack. -/
def senderBank (f : Frame w k) (raw : List Bool) : Stacks (Port k) :=
  Sum.elim (Codec.bank f []) (fun _ => raw)

/-- Sender execution starts at the entry instruction of the width-independent serializer. -/
def entry (k : ℕ) : State k := .inl (Codec.serialize k).body.entry

/-- Every raw guess, including a truncated or overlong one, reaches the comparison outcome
after the stated number of bit instructions. Only the wire and guess stacks may be consumed. -/
theorem sender_run (f : Frame w k) (raw : List Bool) :
    ∃ out, StackRuns (sender k)
      ((k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2))
      (entry k) (senderBank f raw) (.inr (.done (decide (f.bits = raw)))) out ∧
      ∀ p : Codec.Port k, p ≠ .wire → out (.inl p) = Codec.bank f [] p := by
  let start := senderBank f raw
  let staged := Function.update (Codec.bank f []) .wire f.bits
  let mid : Stacks (Port k) := Sum.elim staged (fun _ => raw)
  have serialize := Codec.serialize_runs f []
  rw [List.append_nil] at serialize
  have first := serialize.lift (target := sender k) Sum.inl Sum.inl_injective
    afterWrite start (fun q h => by cases q <;> first | rfl | contradiction)
  have hstart : installStacks Sum.inl start (Codec.bank f []) = start :=
    installStacks_eq Sum.inl_injective start _ (fun _ => rfl)
  have hmid : installStacks Sum.inl start staged = mid := by
    apply installStacks_frame (target := mid) (small := staged) Sum.inl_injective (fun _ => rfl)
    intro p hp
    cases p with
    | inl p => exact (hp p rfl).elim
    | inr => rfl
  rw [hstart, hmid] at first
  obtain ⟨lastStacks, comparison⟩ := outgoing_checked f raw
  have last := comparison.lift (target := sender k) comparePort comparePort_injective
    Sum.inr mid (fun _ _ => rfl)
  have hcmp := installStacks_eq comparePort_injective mid (streams f.bits raw)
    (fun b => by
      cases b with
      | false => exact Function.update_self .wire f.bits (Codec.bank f [])
      | true => rfl)
  rw [hcmp] at last
  refine ⟨_, first.trans last, ?_⟩
  intro p hp
  have outside : ∀ b, comparePort b ≠ Sum.inl p := by
    intro b
    cases b <;> simp [comparePort, hp.symm]
  rw [installStacks_outside _ _ outside]
  exact Function.update_of_ne hp ..

/-- A physical guess admits an accepting sender execution exactly when it equals
the locally prescribed frame, including the zero PC and registers at a halt. -/
theorem sender_accept_iff (f : Frame w k) (raw : List Bool) :
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      f.bits = raw := by
  obtain ⟨s, run, _⟩ := sender_run f raw
  constructor
  · rintro ⟨t, out, accept⟩
    let bound := (k + 2) * (5 * w + 2) + 8 + (2 * min (1 + (k + 2) * w) raw.length + 2)
    have a := accept.paths (bound + 1)
    have b := run.paths (t + 1)
    rw [show bound + 1 + t = t + 1 + bound by omega, b] at a
    simpa [stackPaths, sender, compareCode, StackOp.rename] using a
  · intro h
    exact ⟨_, s, by simpa only [h, decide_true] using run⟩

/-- The actual accepting sender branch determines every field read by the next endpoint,
leaves its incident suffix available, and allows just one typed interpretation of the guess. -/
theorem receiver_of_accept (f : Frame w k) (raw suffix : List Bool) {t : ℕ}
    {out : Stacks (Port k)} (accept : StackRuns (sender k) t (entry k) (senderBank f raw)
      (.inr (.done true)) out) :
    (Codec.decode k).Runs ((k + 2) * (6 * w + 2) + 3)
        (Codec.incoming k w (raw ++ suffix)) (Codec.bank f suffix) ∧
      ∃! g : Frame w k, g.bits = raw := by
  have he := (sender_accept_iff f raw).mp ⟨t, out, accept⟩
  exact ⟨he ▸ Codec.decode_runs f suffix, unique_frame_on_link raw f he⟩

/-- A raw halt with a separately supplied PC, register file and timestamp passes the
physical sender check exactly for the canonical zeros and the prescribed elapsed time. -/
theorem halted_candidate_iff (pc ticks guessTime : VPVNP.BurstRAM.Word w)
    (regs : Fin k → VPVNP.BurstRAM.Word w) :
    let f : Frame w k := .accepted ticks
    let raw := true :: (Frame.live pc regs guessTime).words.flatMap VPVNP.BurstRAM.wordBits
    (∃ t out, StackRuns (sender k) t (entry k) (senderBank f raw) (.inr (.done true)) out) ↔
      pc = 0 ∧ regs = (fun _ => 0) ∧ guessTime = ticks := by
  intro f raw
  rw [sender_accept_iff]
  constructor
  · intro h
    have he : (Frame.live 0 (fun _ : Fin k => 0) ticks).bits =
        (Frame.live pc regs guessTime).bits := by
      apply congrArg (List.cons false)
      simpa only [f, Frame.words, List.ofFn_const] using (List.cons.inj h).2
    obtain ⟨hpc, hregs, htime⟩ := Frame.live.inj (Frame.bits_injective he)
    exact ⟨hpc.symm, hregs.symm, htime.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp only [f, raw, Frame.bits, Frame.halted, Frame.words, List.ofFn_const]

end TeamTapeHandoff.Link

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamWordAssignments
section
/-! # Overwriting words between the RAM registers and physical probe slots

Clearing the destination and prepending a preserved source copies one complete word in
its original little-endian order. Sequencing the copies leaves the common scratch empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamWords

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Overwrite a separate destination by the complete source word. -/
def assign (src dst tmp : K) : FiniteRoutine K :=
  (clear dst).followedBy (SuccessorFields.prependCopy src dst tmp)

/-- A complete copy is linear in the old destination length and source word width. -/
theorem assign_runs (src dst tmp : K) (hd : src ≠ dst) (ht : src ≠ tmp) (dt : dst ≠ tmp)
    (s : Stacks K) (blank : s tmp = []) :
    (assign src dst tmp).Runs ((s dst).length + 5*(s src).length + 3) s
      (Function.update s dst (s src)) := by
  have a := clear_runs dst s
  have b := SuccessorFields.prependCopy_runs src dst tmp hd ht dt (Function.update s dst [])
    (by simpa [dt.symm] using blank)
  simpa only [assign, Function.update_of_ne hd, Function.update_self, Function.update_idem, List.append_nil,
    show (s dst).length + 1 + (5*(s src).length+2) = (s dst).length+5*(s src).length+3 by omega] using
    a.followedBy b

end TeamWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeGuard
section
/-! # Checking a burst probe against its cap and address space

The controller preserves all three RAM operands. It consumes their temporary copies in
little-endian order, subtracting the requested length from the cap and adding it to
the starting address. A carry out of the address sum is legal precisely when every
lower sum bit was zero, so a half-open interval may end at the address-space boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstGuard

open VPVNP RAMTape BurstRAM TapeWord

/-- Original operands, their disposable copies, the common copy scratch, and the verdict stack. -/
inductive Port
  | address | length | cap | addressCopy | lengthCopy | capCopy | temp | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Three one-bit registers carried from a less significant column to the next. -/
private structure Flags where
  carry : Bool
  nonzero : Bool
  borrow : Bool
  deriving DecidableEq, Fintype

private def initial : Flags := ⟨false, false, false⟩

private def next (f : Flags) (a q c : Bool) : Flags :=
  let digit := addBit f.carry a q
  ⟨digit.2, f.nonzero || digit.1, (subBit f.borrow c q).2⟩

private def ok (f : Flags) : Bool := !f.borrow && !(f.carry && f.nonzero)

private def test (f : Flags) (as qs cs : List Bool) : Prop :=
  value qs + f.borrow.toNat ≤ value cs ∧
    value as + value qs + f.carry.toNat + f.nonzero.toNat ≤ 2^as.length

private instance (f : Flags) (as qs cs : List Bool) : Decidable (test f as qs cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem subtract_column (b q c : Bool) (x y : ℕ) :
    q.toNat + 2*x + b.toNat ≤ c.toNat + 2*y ↔ x + (subBit b c q).2.toNat ≤ y := by
  cases b <;> cases q <;> cases c <;> simp [subBit] <;> omega

private theorem add_column (k z a q : Bool) (x y limit : ℕ) :
    a.toNat + 2*x + (q.toNat + 2*y) + k.toNat + z.toNat ≤ limit*2 ↔
      x + y + (addBit k a q).2.toNat + (z || (addBit k a q).1).toNat ≤ limit := by
  cases k <;> cases z <;> cases a <;> cases q <;> simp [addBit] <;> omega

private theorem test_cons (f : Flags) (a q c : Bool) (as qs cs : List Bool) :
    test f (a :: as) (q :: qs) (c :: cs) ↔ test (next f a q c) as qs cs := by
  simp only [test, next, value, List.length_cons, pow_succ, subtract_column, add_column]

private theorem ok_nil (f : Flags) : ok f = decide (test f [] [] []) := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

private inductive Phase
  | address (f : Flags)
  | length (f : Flags) (a : Bool)
  | cap (f : Flags) (a q : Bool)
  | finish (b : Bool)
  deriving Fintype

private def readCopies : Routine Port Phase where
  entry := .address initial
  code
    | .address f => .pop .addressCopy fun v => some (v.elim (.finish (ok f)) (.length f))
    | .length f a => .pop .lengthCopy fun v => some (v.elim (.finish false) (.cap f a))
    | .cap f a q => .pop .capCopy fun v => some (v.elim (.finish false) (fun c => .address (next f a q c)))
    | .finish b => .push .flag b none

private def frame (s : Stacks Port) (as qs cs flags : List Bool) : Stacks Port
  | .addressCopy => as | .lengthCopy => qs | .capCopy => cs | .flag => flags
  | k => s k

private theorem write_address (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .addressCopy bits = frame s bits qs cs fs := by
  funext i; cases i <;> rfl

private theorem write_length (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .lengthCopy bits = frame s as bits cs fs := by
  funext i; cases i <;> rfl

private theorem write_cap (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .capCopy bits = frame s as qs bits fs := by
  funext i; cases i <;> rfl

private theorem write_flag (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .flag bits = frame s as qs cs bits := by
  funext i; cases i <;> rfl

private theorem read_runs (s : Stacks Port) (flags : List Bool) (f : Flags) (as qs cs : List Bool)
    (hq : as.length = qs.length) (hc : as.length = cs.length) :
    StackRuns readCopies.standalone (3*as.length+2) (some (.address f)) (frame s as qs cs flags)
      none (frame s [] [] [] (decide (test f as qs cs) :: flags)) := by
  induction as generalizing f qs cs with
  | nil =>
    cases qs <;> cases cs <;> simp_all only [List.length_cons, List.length_nil, Nat.zero_ne_add_one]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [frame, write_address, write_flag, List.tail_nil, ok_nil]
    exact .nil ..
  | cons a as ih =>
    cases qs with
    | nil => simp at hq
    | cons q qs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        rw [List.length_cons, show 3*(as.length+1)+2 = ((3*as.length+2)+1)+1+1 by omega]
        refine .cons (.pop rfl) (.cons (.pop rfl) (.cons (.pop rfl) ?_))
        simp only [frame, write_address, write_length, write_cap, List.head?_cons, List.tail_cons, Option.elim_some]
        simpa only [test_cons] using ih (next f a q c) qs cs (Nat.succ.inj hq) (Nat.succ.inj hc)

/-- Fixed finite routine for validating one burst. It pushes one decision bit. -/
def program : FiniteRoutine Port :=
  (((SuccessorFields.prependCopy .address .addressCopy .temp).followedBy
     (SuccessorFields.prependCopy .length .lengthCopy .temp)).followedBy
     (SuccessorFields.prependCopy .cap .capCopy .temp)).followedBy (.ofRoutine readCopies)

/-- Input representation for the guard, including all four initially empty work stacks. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian address. -/
  address : s .address = wordBits a
  /-- Little-endian requested length. -/
  length : s .length = wordBits q
  /-- Little-endian public cap. -/
  cap : s .cap = wordBits c
  /-- No pending address-copy bits. -/
  addressCopy : s .addressCopy = []
  /-- No pending length-copy bits. -/
  lengthCopy : s .lengthCopy = []
  /-- No pending cap-copy bits. -/
  capCopy : s .capCopy = []
  /-- The shared copy scratch is clean. -/
  temp : s .temp = []

/-- The complete physical guard costs exactly eighteen instructions per bit and eight
instructions for empty scans and the verdict. The sole change to the bank is the new flag. -/
theorem runs {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s) :
    program.Runs (18*w+8) s
      (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) := by
  let as := wordBits a
  let qs := wordBits q
  let cs := wordBits c
  let fs := s .flag
  have clean : frame s [] [] [] fs = s := by
    funext i; cases i <;> first | rfl | exact h.addressCopy.symm | exact h.lengthCopy.symm | exact h.capCopy.symm
  have h1 := SuccessorFields.prependCopy_runs Port.address .addressCopy .temp (by decide) (by decide)
    (by decide) (frame s [] [] [] fs) h.temp
  have h2 := SuccessorFields.prependCopy_runs Port.length .lengthCopy .temp (by decide) (by decide)
    (by decide) (frame s as [] [] fs) h.temp
  have h3 := SuccessorFields.prependCopy_runs Port.cap .capCopy .temp (by decide) (by decide)
    (by decide) (frame s as qs [] fs) h.temp
  simp only [frame, write_address, h.address, length_wordBits, List.append_nil] at h1
  simp only [frame, write_length, h.length, length_wordBits, List.append_nil] at h2
  simp only [frame, write_cap, h.cap, length_wordBits, List.append_nil] at h3
  have h4 := read_runs s fs initial as qs cs (by simp [as, qs]) (by simp [as, cs])
  have he : test initial as qs cs ↔ q.val ≤ c.val ∧ a.val+q.val ≤ 2^w := by
    simp [test, initial, as, qs, cs, value_wordBits]
  have h4' : (FiniteRoutine.ofRoutine readCopies).Runs (3*w+2) (frame s as qs cs fs)
      (frame s [] [] [] (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs)) := by
    change StackRuns readCopies.standalone (3*w+2) (some (.address initial)) _ none _
    simpa only [as, length_wordBits, he] using h4
  have all := ((h1.followedBy h2).followedBy h3).followedBy h4'
  rw [← write_flag s [] [] [] fs (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs), clean] at all
  simpa only [program, show 5*w+2+(5*w+2)+(5*w+2)+(3*w+2) = 18*w+8 by omega] using all

/-- Every continuation receives the decision and the exact remaining fuel. -/
theorem allStops {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s)
    (cont : ℕ → Stacks Port → Prop) (fuel : ℕ) :
    program.body.AllStops cont (fuel+(18*w+8)) s ↔
      cont fuel (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) :=
  (runs a q c s h).allStops_iff cont fuel

end TeamBurstGuard

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeIdentity
section
/-!
# Antipodal equality wires as ordinary sums of edge networks

This is Lemma 8.1 of the border circuit manuscript. Each supply label names a
vertex and a coordinate. Thus both orientations of an edge are available. A
selected supply has nonzero width on only its named edge. The spectral comparison
produces an ordinary sum of local linear maps, over the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP VPVNP.MotifBase VPVNP.WireTensor

/-- A directed cube edge. The corresponding equality wire can be used in either orientation. -/
abbrev Edge (a : ℕ) := Vertex a × Fin a

/-- The head of a directed edge at its toggled coordinate. -/
def head {a : ℕ} (e : Edge a) := e.1 + step e.2

/-- The width profile that assigns all its bits to one edge. -/
def onEdge {a : ℕ} (s : ℕ) (e j : Edge a) : ℕ := if j = e then s else 0

private theorem colors_constant {a : ℕ} (c : Vertex a → Fin 2)
    (hedge : ∀ e : Edge a, c e.1 = c (head e)) (i j : Vertex a) : c i = c j := by
  have invariant (w : Vertex a) : ∀ x, c x = c (x+w) := by
    refine Pi.single_induction (fun w : Vertex a ↦ ∀ x, c x = c (x+w)) w ?_ ?_ ?_
    · simp
    · intro w z hw hz x
      exact (hw x).trans (by simpa only [add_assoc] using hz (x+w))
    · intro i v
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) v with rfl | rfl
      · simp
      · intro x; exact hedge (x,i)
  simpa only [add_sub_cancel] using invariant (j-i) i

private theorem strict_on_edge (k : Type*) [Field k] (n b s : ℕ)
    (hs : b * ((2 : ℝ)^n * Real.sqrt (n+1)) < s) :
    StrictAtSpectrum k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) := by
  classical
  intro F
  let d (e : Edge (n+1)) := F.wireDistance e.1 (head e)
  obtain ⟨e, _, he⟩ := Finset.exists_max_image (Finset.univ : Finset (Edge (n+1))) d
    Finset.univ_nonempty
  have hm : 0 < d e := by
    obtain ⟨j, hj⟩ := F.exists_pos_connected_wireDistance Prod.fst head colors_constant
    exact hj.trans_le (he j (Finset.mem_univ _))
  obtain ⟨X, _, hc, f, hdist⟩ := F.catZero_embedding
  have hb := antipodal_distance_le n hc f hm.le (fun x i ↦ by
    rw [hdist]; exact he (x,i) (Finset.mem_univ _))
  simp_rw [hdist] at hb
  refine ⟨e, ?_⟩
  rw [← Finset.mul_sum]
  calc
    _ ≤ (b : ℝ) * (2^n * Real.sqrt (n+1) * d e) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ < (s : ℝ) * d e := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hs hm
    _ = _ := by simp [onEdge, d]

/-- Arbitrarily large block widths admit the cube identity. The term index consists of
one of `K` copies and `h` edges, whose local maps appear in an ordinary sum.
Selector and edge width are bounded separately as in Lemma 8.1. -/
theorem antipodal_wire_identity (k : Type*) [Field k] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h * b ∧ 0 < h * b ∧ 1 ≤ K ∧
      BaseIdentity k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) K h ∧
      (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ) ∧
      ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
        2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ) := by
  classical
  let A := (2 : ℝ)^n * Real.sqrt (n+1)
  have hA : 1 ≤ A := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) _
    exact (Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let s₀ := ⌊A⌋₊ + 1
  have hs₀ : A < (s₀ : ℝ) := by
    simpa only [s₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
  have hupper : (s₀ : ℝ) ≤ 2 * A := by
    simp only [s₀, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hA), hA]
  let width (t : ℕ) := t * (B+1)
  have identities (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧
      (0 < t → ∀ h, BaseIdentity k (@start n) (@stop n) Prod.fst head
        (fun _ ↦ width t) (onEdge (width t * s₀)) K h) := by
    by_cases ht : 0 < t
    · have hw : 0 < width t := Nat.mul_pos ht (by omega)
      have hs : (width t : ℝ) * A < (width t * s₀ : ℕ) := by
        exact_mod_cast (mul_lt_mul_of_pos_left hs₀ (Nat.cast_pos.mpr hw))
      obtain ⟨K, hK, hid⟩ := uniform_base_identity (@start n) (@stop n) Prod.fst head
        (fun _ : Unit ↦ fun _ ↦ width t) (onEdge (width t * s₀))
        (fun _ ↦ strict_on_edge k n _ _ hs)
      exact ⟨K, hK, fun _ ↦ hid ()⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hid using identities
  obtain ⟨t, h, ht, hh, hsel⟩ := MotifWidths.exists_selector_block (B+1)
    (Fintype.card (Edge (n+1))) (by omega) K hη
  have hw : 0 < width t := Nat.mul_pos ht (by omega)
  have hbw : B ≤ width t :=
    (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ ht)
  refine ⟨width t, h, K t, width t * s₀, hbw.trans (Nat.le_mul_of_pos_left _ hh),
    Nat.mul_pos hh hw, hK t, hid t ht h, ?_, ?_⟩
  · change (MotifWidths.selectorBits _ _ _ : ℝ) ≤ η * (h * (t * (B+1)) : ℕ)
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using ((div_lt_iff₀ (by positivity)).mp hsel).le
  · intro σ
    have total : (∑ e, payload (onEdge (width t * s₀)) σ e) = h * (width t * s₀) := by
      unfold payload
      rw [Finset.sum_comm]
      simp [onEdge]
    rw [← Nat.cast_sum, total]
    push_cast
    change (h : ℝ) * ((width t : ℝ) * s₀) ≤ _
    calc
      _ ≤ (h : ℝ) * ((width t : ℝ) * (2 * A)) := by gcongr
      _ = _ := by dsimp [A]; ring

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTableSpecialization
section
/-!
# Integral equations for a fixed cube identity

The local maps in Lemma 8.1 are a finite array of constants. Each input
coefficient of the identity gives one integral polynomial equation in
these constants. Their specialization preserves the chosen widths,
summand counts, and local table positions simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.WireTensor VPVNP.MotifBase MvPolynomial
open scoped BigOperators Classical

/-- The copy and ordered sequence of cube edges selecting an ordinary summand. -/
abbrev Selector (n K h : ℕ) := Fin K × (Fin h → Edge (n+1))

/-- Endpoint words incident to one site of a binary wire topology. -/
abbrev PortWords {I V : Type} (a b : I → V) (w : I → ℕ) (v : V) :=
  ((i : I) → v = a i → Fin (2 ^ w i)) × ((i : I) → v = b i → Fin (2 ^ w i))

/-- The local input basis of the antipodal binary-wire tensor. -/
abbrev DemandBasis (n b h : ℕ) := PortWords (@start n) (@stop n) (fun _ => h*b)

/-- The local basis for the supply edges of one ordinary summand. -/
abbrev SupplyBasis {n K h : ℕ} (s : ℕ) (u : Selector n K h) :=
  PortWords (@Prod.fst (Vertex (n+1)) (Fin (n+1))) head (payload (onEdge s) u.2)

/-- An address in one of the actual local matrices chosen for Lemma 8.1. -/
abbrev TableEntry (n b h K s : ℕ) :=
  Σ u : Selector n K h, Σ v : Vertex (n+1), DemandBasis n b h v × SupplyBasis s u v

/-- All local matrix positions form a fixed finite alphabet of gadget labels. -/
noncomputable instance tableEntryFintype (n b h K s : ℕ) : Fintype (TableEntry n b h K s) := by
  let (v : Vertex (n+1)) : Fintype (DemandBasis n b h v) :=
    (binaryWires (k := ℤ) (@start n) (@stop n) (fun _ => h*b)).finiteBasis v
  let (u : Selector n K h) (v : Vertex (n+1)) : Fintype (SupplyBasis s u v) :=
    (binaryWires (k := ℤ) Prod.fst head (payload (onEdge s) u.2)).finiteBasis v
  unfold TableEntry
  infer_instance

variable {n b h K s : ℕ} {R : Type*} [CommRing R]

/-- The product of all old wire equalities is a zero-one integer tensor. -/
private noncomputable def targetCoeff (a : ∀ v, DemandBasis n b h v) : ℤ :=
  ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then 1 else 0

private theorem targetCoeff_cast (a : ∀ v, DemandBasis n b h v) :
    (Int.castRingHom R) (targetCoeff a) =
      (binaryWires (k := R) (@start n) (@stop n) (fun _ => h*b)).coeff a := by
  rw [targetCoeff, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all

/-- Evaluation of one ordinary summand uses one shared index per supply edge. -/
private noncomputable def term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) : R := by
  letI : DecidableEq (Edge (n+1)) := Classical.decEq _
  exact ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
    ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩

private theorem local_eq_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    @applyLocal R (Vertex (n+1)) _ _ (SupplyBasis s u) (DemandBasis n b h)
      (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).finiteBasis
      (fun v i z => x ⟨u,v,i,z⟩) (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).coeff a = term x u a :=
  applyLocal_wireNetwork Prod.fst head (fun e => Fin (2 ^ payload (onEdge s) u.2 e))
    (C := DemandBasis n b h) (fun v i z => x ⟨u,v,i,z⟩) a

/-- The fixed entry tuple satisfies the base identity coordinate by coordinate. -/
def ValidTables (x : TableEntry n b h K s → R) : Prop :=
  ∀ a : ∀ v, DemandBasis n b h v, (Int.castRingHom R) (targetCoeff a) = ∑ u, term x u a

set_option backward.isDefEq.respectTransparency false in
/-- Naming the tuple loses none of the local-map data in the base identity. -/
theorem exists_validTables_iff :
    (∃ x : TableEntry n b h K s → R, ValidTables x) ↔
      BaseIdentity R (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun u v a z => x ⟨u,v,a,z⟩, ?_⟩
    funext a
    rw [Finset.sum_apply, ← targetCoeff_cast (R := R) (b := b) (h := h) a]
    have heq := hx a
    rw [heq]
    apply Finset.sum_congr _ (fun u _ => (local_eq_term x u a).symm)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)
  · rintro ⟨L,hL⟩
    let x : TableEntry n b h K s → R := fun i => L i.1 i.2.1 i.2.2.1 i.2.2.2
    refine ⟨x, fun a => ?_⟩
    have he := congrFun hL a
    rw [targetCoeff_cast (R := R), he, Finset.sum_apply]
    apply Finset.sum_congr _ (fun u _ => local_eq_term x u a)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)

/-- One integral equation per demand-tensor coordinate. Its variables are the
matrix positions, so even equal-valued entries retain distinct addresses. -/
noncomputable def tableEquation (K s : ℕ) (a : ∀ v, DemandBasis n b h v) :
    MvPolynomial (TableEntry n b h K s) ℤ :=
  C (targetCoeff a) - ∑ u : Selector n K h, term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a

private theorem eval_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    eval₂Hom (Int.castRingHom R) x (term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a) =
      term x u a := by
  simp only [term, map_sum, map_prod, eval₂Hom_X']

/-- The vanishing of the explicit integral equations is equivalent to the exact
ordinary tensor identity over the current coefficient ring. -/
theorem validTables_iff_equations (x : TableEntry n b h K s → R) :
    ValidTables x ↔ ∀ a, eval₂Hom (Int.castRingHom R) x (tableEquation K s a) = 0 := by
  simp only [ValidTables, tableEquation, map_sub, eval₂Hom_C, map_sum, eval_term, sub_eq_zero]

/-- Read the fixed cube matrices using one shared index per supply edge.
The right side tests every original antipodal wire and allows loops to retain
their separate endpoint slots. -/
theorem ValidTables.read {x : TableEntry n b h K s → R} (hx : ValidTables x)
    (a : ∀ v, DemandBasis n b h v) :
    (∑ u : Selector n K h, ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
      ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩) =
      ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then (1 : R) else 0 := by
  calc
    _ = ∑ u, term x u a := by
      apply Finset.sum_congr rfl
      intro u _
      unfold term
      apply Finset.sum_congr _ fun _ _ => rfl
      exact congrArg (@Fintype.elems ((e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e)))
        (Subsingleton.elim _ _)
    _ = (Int.castRingHom R) (targetCoeff a) := (hx a).symm
    _ = _ := by simp only [targetCoeff, map_prod, apply_ite, map_one, map_zero]

/-- Specialize all local matrices without changing the underlying cube, its
ports, any edge width, or its exact ordinary sum. -/
theorem ValidTables.specialize {E : Type*} [CommRing E] {x : TableEntry n b h K s → R}
    (hx : ValidTables x) (y : TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (TableEntry n b h K s) ℤ, eval₂Hom (Int.castRingHom R) x q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables y :=
  (validTables_iff_equations y).mpr fun a => hrel _ ((validTables_iff_equations x).mp hx a)

/-- Joint relations of the paid shortening and cube tuple preserve the latter
as well, using the right-hand block of the same specialization. -/
theorem ValidTables.specializeWith {F E : Type*} [Field F] [Field E] {D m : ℕ}
    (e : Crossing.PaidIdentity F D m) {x : TableEntry n b h K s → F} (hx : ValidTables x)
    (y : e.Entry ⊕ TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (e.Entry ⊕ TableEntry n b h K s) ℤ,
      eval₂Hom (Int.castRingHom F) (Sum.elim e.entry x) q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables (y ∘ Sum.inr) := by
  apply hx.specialize
  intro q hq
  have hs := hrel (rename (Sum.inr : TableEntry n b h K s → e.Entry ⊕ TableEntry n b h K s) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using hs

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePackets
section
/-!
# Cube packets and coordinate selection

Section 8.2 assigns every ordered label pair differing in all coordinates to its
unique binary cube. Its first coordinate fixes the orientation, leaving one bit per
remaining coordinate to index the antipodal pairs in the packet. Pairs agreeing in
some coordinate are charged separately. Averaging the new edge widths over the cuts
gives the bound (8.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The two distinct symbols in one coordinate of a binary subcube, in increasing order. -/
abbrev Symbols (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- A label in a product of equal alphabets. -/
abbrev Label (a d : ℕ) := Fin a → Fin d

/-- The ordered label pairs that belong to a binary cube packet. -/
abbrev FullPair (a d : ℕ) := {p : Label a d × Label a d // ∀ i, p.1 i ≠ p.2 i}

private def ordered {d : ℕ} (u v : Fin d) (h : u ≠ v) : Symbols d :=
  if hlt : u < v then ⟨(u,v), hlt⟩ else ⟨(v,u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

/-- Full pairs correspond to one unique binary subcube and one corner of it. -/
def fullPairEquiv (a d : ℕ) : FullPair a d ≃ (Fin a → Symbols d) × (Fin a → Bool) where
  toFun p := (fun i ↦ ordered (p.val.1 i) (p.val.2 i) (p.property i),
    fun i ↦ decide (p.val.2 i < p.val.1 i))
  invFun q :=
    ⟨(fun i ↦ if q.2 i then (q.1 i).val.2 else (q.1 i).val.1,
      fun i ↦ if q.2 i then (q.1 i).val.1 else (q.1 i).val.2),
      fun i ↦ by
        cases hi : q.2 i
        · simpa [hi] using (q.1 i).property.ne
        · simpa [hi] using (q.1 i).property.ne'⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> rcases lt_or_gt_of_ne (p.property i) with h | h <;>
      simp [ordered, h, h.not_gt]
  right_inv q := by
    rcases q with ⟨box,corner⟩
    apply Prod.ext <;> funext i <;> cases hi : corner i <;>
      simp [ordered, hi, (box i).property, (box i).property.not_gt]

/-- Every block of full-pair wires is enumerated by packet (cube, orientation, block),
antipodal pair within that packet, and bit position. -/
def packetEquiv (n d blocks b : ℕ) :
    FullPair (n+1) d × (Fin blocks × Fin b) ≃
      (((Fin (n+1) → Symbols d) × Bool) × Fin blocks) × ((Fin n → Bool) × Fin b) :=
  calc
    _ ≃ ((Fin (n+1) → Symbols d) × (Fin (n+1) → Bool)) × (Fin blocks × Fin b) :=
      (fullPairEquiv _ _).prodCongr (Equiv.refl _)
    _ ≃ ((Fin (n+1) → Symbols d) × (Bool × (Fin n → Bool))) × (Fin blocks × Fin b) :=
      ((Equiv.refl _).prodCongr (Fin.consEquiv (fun _ ↦ Bool)).symm).prodCongr (Equiv.refl _)
    _ ≃ _ := Equiv.prodAssoc .. |>.trans (by
      exact
        { toFun := fun ⟨box,⟨o,c⟩,k,j⟩ ↦ (((box,o),k),c,j)
          invFun := fun ⟨⟨⟨box,o⟩,k⟩,c,j⟩ ↦ (box,⟨o,c⟩,k,j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })

/-- The labels sharing a coordinate with a specified source are precisely the
possible singleton destinations. -/
def singletons {a d : ℕ} (u : Label a d) : Finset (Label a d) :=
  Finset.univ.filter fun v ↦ ∃ i, v i = u i

/-- The union bound counts at most `a*d^(a-1)` singleton destinations per label. -/
theorem singleton_count {n d : ℕ} (u : Label (n+1) d) :
    (singletons u).card ≤ (n+1) * d^n := by
  let agree (i : Fin (n+1)) := Finset.univ.filter (fun v : Label (n+1) d ↦ v i = u i)
  have h (i : Fin (n+1)) : (agree i).card = d^n := by
    simpa only [agree, Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ (u i))
  have hu : singletons u = Finset.univ.biUnion agree := by ext v; simp [singletons, agree]
  rw [hu]
  exact Finset.card_biUnion_le.trans (by simp [h])

/-- Padded singleton wires occupy at most the fraction `(n+1)/d` of all padded wires. -/
theorem singleton_fraction (n d S : ℕ) (hd : 0 < d) :
    (∑ u : Label (n+1) d, ((S * (singletons u).card : ℕ) : ℝ)) ≤
      (S * (d^(n+1))^2 : ℕ) * ((n+1 : ℕ) / (d : ℝ)) := by
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  calc
    _ ≤ ∑ _u : Label (n+1) d, ((S * ((n+1) * d^n) : ℕ) : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ by exact_mod_cast Nat.mul_le_mul_left S (singleton_count u)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
      push_cast
      rw [pow_succ (d : ℝ) n]
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']

/-- If each packet edge is charged to its unique coordinate and the singleton and
selector budgets are bounded as in Section 8.2, a minimizing coordinate satisfies (8.1). -/
theorem minimizing_coordinate {n : ℕ} (edge single : Fin (n+1) → ℝ) {P d η sel : ℝ}
    (hwidth : ∑ i, edge i ≤ 2 * Real.sqrt (n+1) * P)
    (hsingle : ∀ i, single i ≤ P * ((n+1)/d))
    (hsel : sel ≤ P * η) :
    ∃ i, (∀ j, edge i + single i ≤ edge j + single j) ∧
      edge i + single i + sel ≤ P * (2 / Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n+1) ↦ edge i + single i) Finset.univ_nonempty
  refine ⟨i, fun j ↦ hi j (Finset.mem_univ _), ?_⟩
  have lower := Finset.sum_le_sum (s := Finset.univ) hi
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hsingle j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib] at lower upper
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hroot : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hfirst : edge i + single i ≤ P*(2 / Real.sqrt (n+1) + (n+1)/d) := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n+1 by positivity)).mp
    calc
      _ ≤ _ := lower
      _ ≤ 2 * Real.sqrt (n+1) * P + (n+1)*(P*((n+1)/d)) := add_le_add hwidth upper
      _ = _ := by
        have hr : 2 * Real.sqrt (n+1) = (n+1) * (2 / Real.sqrt (n+1)) := by
          field_simp
          linarith only [hs]
        rw [hr]; ring
  linarith only [hfirst, hsel]

/-- Every antipodal pair meets both selected symbol groups of its binary packet. -/
theorem packet_meets_group {a d : ℕ} (p : FullPair a d) (i : Fin a) (s : Fin d) :
    let box := ((fullPairEquiv a d) p).1 i
    (s = box.val.1 ∨ s = box.val.2) ↔ s = p.val.1 i ∨ s = p.val.2 i := by
  dsimp [fullPairEquiv]
  rcases lt_or_gt_of_ne (p.property i) with h | h
  · simp [ordered,h]
  · simp [ordered,h.not_gt,or_comm]

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupPacketFormat
section
/-! # Fixed packet identities for group assignment over a field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP VPVNP.MotifBase

universe u

/-- One admissible cube packet format, chosen before the processor length. -/
structure PacketFormat (F : Type u) [Field F] (n : ℕ) (η : ℝ) where
  /-- Width of a base antipodal word. -/
  b : ℕ
  /-- Number of supply-edge choices. -/
  h : ℕ
  /-- Number of copies of the packet tables. -/
  K : ℕ
  /-- Width of each selected supply edge. -/
  s : ℕ
  /-- The repeated block contains wires. -/
  blockPositive : 0 < h*b
  /-- There is a legal choice of the table copy. -/
  copiesPositive : 1 ≤ K
  /-- The packet implements the ordinary antipodal-wire identity over this field. -/
  identity : BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h
  /-- Fixed-width selector words fit the prescribed tolerance. -/
  selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ)
  /-- Each selected summand meets the cube-edge width estimate. -/
  width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
    2*2^n*Real.sqrt (n+1)*(h*b : ℕ)

/-- The fixed shared-to-raw expansion bound used in the group histogram. -/
def PacketFormat.expansion {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :=
  p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h+1

/-- The local expansion constant pays for every selected bit and its complete selector. -/
theorem PacketFormat.expansion_le {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :
    p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h ≤
      p.expansion*(2^n*(p.h*p.b)) :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by decide) _) p.blockPositive))

/-- A single power-of-two dimension and positive tolerance suffice for all
fields. Within each field, an admissible packet block can be chosen arbitrarily
large before specifying the native processor length. -/
theorem exists_packet_format :
    ∃ n k : ℕ, ∃ η : ℝ, n+1 = 2^k ∧ 0 < η ∧ 100*(2/Real.sqrt (n+1)+η) < 1/10^6 ∧
      ∀ (F : Type u) [Field F] (B : ℕ), ∃ p : PacketFormat F n η, B ≤ p.h*p.b := by
  obtain ⟨k,η,hη,rate⟩ := TeamScales.exists_cube_dimension
  let n := 2^k-1
  have dim : n+1 = 2^k := by have h := pow_pos (by decide : 0 < 2) k; dsimp only [n]; omega
  have dimR : (n : ℝ)+1 = (2 : ℝ)^k := by exact_mod_cast dim
  refine ⟨n,k,η,dim,hη,?_,?_⟩
  · rw [dimR,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
      show -(1/(2:ℝ)) = -1/2 by ring]
    exact rate
  · intro F inst B
    obtain ⟨b,h,K,s,hB,hpos,hK,identity,selector,width⟩ := antipodal_wire_identity F n B η hη
    exact ⟨⟨b,h,K,s,hpos,hK,identity,selector,width⟩,hB⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupLoad
section
/-!
# Padding and group incidence in the cube schedule

Every ordered pair of labels receives the same width, an integer multiple of the
packet block width. A group selected by one coordinate contains exactly a (1/d)
fraction of the labels. Every raw wire in a packet meeting the group has one end
in that group, giving the factor two in the raw-load estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Padded width per ordered pair in Section 8.2. -/
noncomputable def pairWidth (W : ℝ) (b Z : ℕ) : ℕ :=
  b * ⌈4*W/(b*Z^2 : ℕ)⌉₊

/-- Padding uses less than one extra block per label pair. -/
theorem pairWidth_bounds {W : ℝ} (hW : 0 ≤ W) {b Z : ℕ} (hb : 0 < b) (hZ : 0 < Z) :
    4*W ≤ (pairWidth W b Z : ℝ)*Z^2 ∧
      (pairWidth W b Z : ℝ)*Z^2 < 4*W + b*Z^2 := by
  let D := (b * Z^2 : ℕ)
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have lo := (div_le_iff₀ hD).mp (Nat.le_ceil (4*W/D))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 4*W/D by positivity)
  have hi' := (mul_lt_mul_iff_left₀ hD).mpr hi
  rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul] at hi'
  simp only [pairWidth,Nat.cast_mul]
  dsimp [D] at lo hi'
  push_cast at lo hi' ⊢
  constructor <;> linarith only [lo,hi']

/-- A group with symbol `s` at coordinate `i` counts exactly the padded wires
having at least one endpoint in that group. -/
def groupRaw {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ u : Label (n+1) d, ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0

/-- Fixing one coordinate leaves exactly one free choice at each of the other coordinates. -/
theorem card_fixed_symbol {n d : ℕ} (i : Fin (n+1)) (s : Fin d) :
    (Finset.univ.filter fun u : Label (n+1) d ↦ u i = s).card = d^n := by
  simpa only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ s)

/-- Raw load is at most `2P/d` with `P = S*(d^(n+1))²`. -/
theorem groupRaw_le {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s * d ≤ 2*(S*(d^(n+1))^2) := by
  let wt (u : Label (n+1) d) := if u i = s then S else 0
  have hs : (∑ u, wt u) = d^n*S := by
    unfold wt
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,card_fixed_symbol,Nat.cast_id]
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have h (u v : Label (n+1) d) :
      (if u i = s ∨ v i = s then S else 0) ≤ wt u + wt v := by
    unfold wt; split_ifs <;> omega
  have sum := Finset.sum_le_sum (s := univ) (fun u _ ↦ Finset.sum_le_sum (s := univ) (fun v _ ↦ h u v))
  change groupRaw S i s ≤ _ at sum
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,
    ← Finset.mul_sum,hs,Nat.cast_id] at sum
  calc
    _ ≤ _ := Nat.mul_le_mul_right d sum
    _ = _ := by ring

end Cube

end BorderVNP
end Computability
end OAI
end
