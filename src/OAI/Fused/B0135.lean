-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.TeamRecords
import OAI.Computability.VPVNP.RAMBitTranscript
import OAI.Fused.B0104
import OAI.Fused.B0007x4
import Mathlib.Tactic.DeriveFintype
import OAI.Fused.B0102x1
import OAI.Computability.VPVNP.RAMExecution
import Mathlib.Data.Set.Finite.List
import OAI.Fused.B0098x0
import Mathlib.Data.Nat.Log
import Mathlib.Data.Multiset.Sort
import OAI.Fused.B0080x4
import Mathlib.Data.Fin.VecNotation

-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingRecords
section
/-!
# Sorting physical read/write pairs for team probes

The named-stack memory pass checks the old word on reads. To check it on *every*
companion-paper probe, each probe is expanded into a read of its `before` field and a
write of its `after` field. They have consecutive ordinals at the same address and
logical time. Thus the existing fixed verifier checks exactly the four-word relation,
including overwrites and time-zero input initializations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMMemory RAMSort RAMSerialization

variable {w h d : ℕ}

/-- Parse bounded emitted records on the initial wires. The optional value marks padding. -/
def wire (x : ℕ → Option (WordRecord w)) (i : ℕ) : OrderedSlot (Word w) :=
  ⟨(x i).map WordRecord.record⟩

/-- All active records in the finite physical input before sorting. -/
def occupied (b : ℕ) (x : ℕ → Option (WordRecord w)) : List (RAMMemory.Record (Word w)) :=
  (List.ofFn (block b 0 (wire x))).filterMap OrderedSlot.record

/-- A four-word probe is representable if its address, doubled address with a phase bit,
and logical tick fit the physical word. The before/after payloads already have this width. -/
def ProbeFits (r : TeamRecords.Record (Word w)) : Prop :=
  2 * r.address + 1 < 2^w ∧ r.tick < 2^w

/-- The physical pair to emit into the sorting buffer for a single bounded probe. -/
def wordPair (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) : List (WordRecord w) :=
  [WordRecord.ofRecord (TeamRecords.inputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2,
        by have := hr.1; change 2 * r.address < 2^w; omega⟩,
    WordRecord.ofRecord (TeamRecords.outputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2, hr.1⟩]

/-- Reading the serialized pair produces precisely the two chronological memory records. -/
theorem wordPair_decode (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) :
    (wordPair r hr).map WordRecord.record = TeamRecords.pair r := rfl

/-- One extra address bit suffices for the phase ordinal of both physical records. -/
theorem doubledAddress_fits {address : ℕ} (ha : address < 2^w) :
    2*address+1 < 2^(w+1) := by rw [pow_succ]; omega

private theorem sortedFlat (x : ℕ → Option (WordRecord w)) :
    RAMBoundary.flat (sortedBlock h d (wire x)) =
      (List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))).map OrderedSlot.record := by
  let y := runPhases (h+d) (wire x)
  have eq := flatten_ofFn_blocks h d (fun i => (y i).record)
  calc
    _ = List.ofFn (block (h+d) 0 (fun i => (y i).record)) := eq
    _ = (List.ofFn (block (h+d) 0 y)).map OrderedSlot.record := by rw [List.map_ofFn]; rfl
    _ = _ := by simp only [y, block_runPhases, Nat.zero_mod, decide_true]

/-- The old bitonic memory verifier on read/write pairs accepts precisely the unique
companion-paper path transcript. Local checks also force all sorting and boundary messages. -/
theorem pairedMemory_iff_transcript (x : ℕ → Option (WordRecord w)) (m : MemoryMessages h d w)
    {es : List (TeamRecords.Access (Word w))} {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied (h+d) x)) :
    (∀ v, MemoryAt m v (block h v.val (wire x))) ↔
      m = actualMemoryMessages h d (wire x) ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let ys := List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))
  let zs := ys.map OrderedSlot.record
  have hz : zs.Pairwise fun a b => paddedKey a ≤ paddedKey b := by
    apply List.pairwise_map.mpr
    exact List.pairwise_ofFn.mpr fun _ _ hij => paddedKey_mono (sort_monotone _ _ hij.le)
  have hperm : (rs.flatMap TeamRecords.pair).Perm (zs.filterMap id) := by
    have hs := (sort_perm (h+d) true (block (h+d) 0 (wire x))).symm.filterMap OrderedSlot.record
    simpa only [zs, ys, List.filterMap_map, Function.id_comp] using hp.trans hs
  have hchron := TeamRecords.pair_chronological (TeamRecords.chronological_of_matches he ht)
  have hzread := predecessorCheck_iff_readsCorrect hperm hchron (addressSorted_of_padded_sort hperm hchron hz)
  rw [memoryAt_iff, sortedFlat]
  exact and_congr_right' <| (paddedCheck_iff_filter hz none).trans <| hzread.trans <|
    (TeamRecords.memoryCheck_pair rs _).trans (TeamRecords.memoryCheck_iff_transcript he _)

/-- All true exchange records fit the physical words because comparisons only move complete
input slots. This includes every last-slot boundary record. -/
theorem actualFits (x : ℕ → Option (WordRecord w)) :
    (actualMemoryMessages h d (wire x)).FitsWord := by
  let P (s : OrderedSlot (Word w)) := ∀ t ∈ s.record, RecordFitsWord t
  have hx : ∀ i, P (wire x i) := by
    intro i t ht
    change (x i).map WordRecord.record = some t at ht
    obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨z.address.isLt, z.startCost.isLt, z.ordinal.isLt⟩
  exact ⟨fun l v i => actual_sortSends_preserves _ _ hx l v i,
    fun j => runPhases_preserves _ hx _⟩

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamProbeWordCast
section
/-!
# Extending logical probe words to physical sorting words

The phase bit used to distinguish the two records of a probe requires one more
address bit. Zero-extending the payload and access words to this physical
width preserves every step of the logical memory execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM TeamRecords

variable {w : ℕ}

/-- Extend a little-endian logical word by one zero high bit. -/
def widen (a : Word w) : Word (w + 1) :=
  ⟨a.val, a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

/-- The enlarged word has exactly the old bits followed by a zero. -/
theorem wordBits_widen (a : Word w) : wordBits (widen a) = wordBits a ++ [false] := by
  apply TapeWord.eq_of_length_value
  · simp
  · simp [TapeWord.value_append, TapeWord.value_wordBits, TapeWord.value, widen]

/-- Widening preserves distinct word values. -/
theorem widen.injective : Function.Injective (widen (w := w)) :=
  fun _ _ h => Fin.ext (congrArg (fun a : Word (w + 1) => a.val) h)

/-- Change only the payload width of a four-word probe record. -/
def widenRecord (r : Record (Word w)) : Record (Word (w + 1)) :=
  ⟨r.address, r.tick, widen r.before, widen r.after⟩

/-- Zero-extend the optional write of an access. A read stays a read. -/
def widenAccess (e : Access (Word w)) : Access (Word (w + 1)) :=
  ⟨e.address, e.tick, e.write.map widen⟩

/-- Bounded logical addresses and ticks fit the physical pair, including its phase bit. -/
theorem probeFits_widenRecord (r : Record (Word w)) (ha : r.address < 2^w)
    (ht : r.tick < 2^w) : TeamTapeSorting.ProbeFits (widenRecord r) :=
  ⟨TeamTapeSorting.doubledAddress_fits ha,
   ht.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

private theorem widen_record (e : Access (Word w)) (a : Word w) :
    widenRecord (e.record a) = (widenAccess e).record (widen a) := by
  rcases e with ⟨_, _, write⟩
  cases write <;> rfl

/-- Widening all records agrees with executing the widened accesses from widened memory. -/
theorem widen_transcript (m : ℕ → Word w) (es : List (Access (Word w))) :
    (transcript m es).map widenRecord = transcript (widen ∘ m) (es.map widenAccess) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, transcript, ih, widen_record, Function.comp_apply]
    congr 2
    rw [Function.comp_update]
    change Function.update (widen ∘ m) e.address (widen (e.record (m e.address)).after) =
      Function.update (widen ∘ m) e.address ((widenAccess e).record (widen (m e.address))).after
    rw [← widen_record]
    rfl

/-- All four fields of the original record are recovered uniquely from the widened record. -/
theorem widenRecord_injective : Function.Injective (widenRecord (w := w)) := by
  rintro ⟨a, t, b, c⟩ ⟨a', t', b', c'⟩ h
  obtain ⟨rfl, rfl, hb, hc⟩ := Record.mk.inj h
  obtain rfl := widen.injective hb
  obtain rfl := widen.injective hc
  rfl

/-- Widening the path and its guesses preserves the local instruction checks on every probe. -/
theorem matches_widen {es : List (Access (Word w))} {rs : List (Record (Word w))}
    (h : Matches es rs) : Matches (es.map widenAccess) (rs.map widenRecord) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons ?_ ih
    exact (congrArg widenRecord h).trans (widen_record _ _)

/-- Access extension preserves the entire sequence of timestamp-address keys. -/
theorem timed_widen_iff (es : List (Access (Word w))) :
    Timed (es.map widenAccess) ↔ Timed es := by
  simp only [Timed, List.map_map]
  rfl

/-- From initially zero memory, validity of a full probe transcript is reflected by extension. -/
theorem widen_transcript_iff (rs : List (Record (Word w))) (es : List (Access (Word w))) :
    rs.map widenRecord = transcript (fun _ => 0) (es.map widenAccess) ↔
      rs = transcript (fun _ => 0) es := by
  have hzero : widen ∘ (fun _ : ℕ => (0 : Word w)) = fun _ => 0 := rfl
  rw [← hzero, ← widen_transcript]
  exact (List.map_injective_iff.mpr widenRecord_injective).eq_iff

end TeamProbeEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeHandoffFrame
section
/-!
# Canonical successor messages in the team computation

A live processor transmits its program counter, register file and cumulative
tick count. An accepting halt clears the instruction fields and retains the
time. No private path sign is present in the message. A physical comparison
accepts exactly the binary encoding of the locally determined outgoing frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP.RAMTape VPVNP.BurstRAM

/-- Canonical live and halted forms of the successor link. -/
inductive Frame (w k : ℕ) where
  | live (pc : Word w) (registers : Fin k → Word w) (ticks : Word w)
  | accepted (ticks : Word w)

variable {w k : ℕ}

/-- The elapsed logical ticks are visible in either form. -/
def Frame.elapsed : Frame w k → Word w
  | .live _ _ t | .accepted t => t

/-- Unique accepted-halt representation at this logical time. -/
def Frame.halt (f : Frame w k) : Frame w k := .accepted f.elapsed

/-- The status bit is true exactly for the propagated accepted halt. -/
def Frame.halted : Frame w k → Bool
  | .live .. => false
  | .accepted _ => true

/-- Fixed-width payload in the order program counter, registers, cumulative ticks.
At a halt the program counter and registers are zero and the cumulative clock is retained. -/
def Frame.words : Frame w k → List (Word w)
  | .live pc regs tick => pc :: List.ofFn regs ++ [tick]
  | .accepted tick => (0 : Word w) :: List.replicate k 0 ++ [tick]

/-- The actual shared binary link payload, least-significant bit first within a word. -/
def Frame.bits (f : Frame w k) : List Bool := f.halted :: f.words.flatMap wordBits

private theorem wordData_length (xs : List (Word w)) : (xs.flatMap wordBits).length = xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, length_wordBits, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Each predecessor/successor link has exactly one tag bit and `k+2` complete words. -/
theorem Frame.bits_length (f : Frame w k) : f.bits.length = 1+(k+2)*w := by
  rw [Frame.bits, List.length_cons, wordData_length]
  cases f <;> simp only [Frame.words, List.length_cons, List.length_append, List.length_ofFn, List.length_nil, List.length_replicate] <;> ring

private theorem eq_of_flatMap_words {xs ys : List (Word w)} (hlen : xs.length = ys.length)
    (h : xs.flatMap wordBits = ys.flatMap wordBits) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have he := List.append_inj h (show (wordBits x).length = (wordBits y).length by simp)
      rw [(List.ofFn_injective.comp (VPVNP.RAMSerialization.wordBits w).injective) he.1,
        ih (Nat.succ.inj hlen) he.2]

/-- Two checked ends of a physical link agree in status, PC, every register and time.
This includes zero-width words and an empty register file. -/
theorem Frame.bits_injective : Function.Injective (@Frame.bits w k) := by
  intro f g he
  have ht := (List.cons.inj he).1
  have hw := eq_of_flatMap_words (show f.words.length = g.words.length by cases f <;> cases g <;> simp [Frame.words])
    (List.cons.inj he).2
  cases f with
  | accepted t =>
    cases g with
    | live => contradiction
    | accepted u => simpa [Frame.words] using hw
  | live pc regs t =>
    cases g with
    | accepted => contradiction
    | live pc' regs' u =>
      have ⟨hp, he'⟩ := List.cons.inj hw
      have eqs := List.append_inj he' (by simp)
      obtain rfl := hp
      obtain rfl : regs = regs' := List.ofFn_injective eqs.1
      obtain rfl : t = u := List.cons.inj eqs.2 |>.1
      rfl

/-- The unique startup frame. No predecessor is needed at processor zero. -/
def initial (pc : Word w) (regs : Fin k → Word w) : Frame w k := .live pc regs 0

/-- Scan a locally prescribed outgoing frame and the guessed shared bits. Both
streams must end together and all compared bit positions must agree. -/
inductive CompareState where
  | left (agree : Bool) | right (bit : Option Bool) (agree : Bool) | done (agree : Bool)
  deriving Fintype

private def afterPair (eq : Bool) : Option Bool → Option Bool → CompareState
  | none, b => .done (eq && b.isNone)
  | some _, none => .done false
  | some a, some b => .left (eq && (a == b))

/-- The left stream is on the false port and the physical link stream on the true port. -/
def compareCode : StackCode Bool CompareState
  | .left eq => .pop false (fun b => .right b eq)
  | .right bit eq => .pop true (afterPair eq bit)
  | .done eq => .halt eq

/-- The two physical bit stacks compared by the outgoing validator. -/
def streams (xs ys : List Bool) : Stacks Bool := fun b => if b then ys else xs

private theorem update_left (xs ys us : List Bool) :
    Function.update (streams xs ys) false us = streams us ys := by
  funext b; cases b <;> simp [streams]

private theorem update_right (xs ys vs : List Bool) :
    Function.update (streams xs ys) true vs = streams xs vs := by
  funext b; cases b <;> simp [streams]

private theorem pair_run (xs ys : List Bool) (eq : Bool) :
    StackRuns compareCode 2 (.left eq) (streams xs ys) (afterPair eq xs.head? ys.head?) (streams xs.tail ys.tail) := by
  refine .cons (.pop (k := false) (f := fun b => .right b eq) rfl) ?_
  change StackRuns compareCode 1 (.right xs.head? eq) (Function.update (streams xs ys) false xs.tail) _ _
  rw [update_left]
  refine .cons (.pop (k := true) (f := afterPair eq xs.head?) rfl) ?_
  change StackRuns compareCode 0 _ (Function.update (streams xs.tail ys) true ys.tail) _ _
  rw [update_right]
  exact .nil ..

/-- The comparison halts within two instructions per common bit and two end tests,
including malformed input with unequal lengths. -/
theorem compare_run (xs ys : List Bool) (eq : Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min xs.length ys.length + 2)
      (.left eq) (streams xs ys) (.done (eq && decide (xs = ys))) st := by
  induction xs generalizing ys eq with
  | nil =>
    refine ⟨streams [] ys.tail, ?_⟩
    cases ys with
    | nil => simpa [afterPair] using pair_run [] [] eq
    | cons y ys => simpa [afterPair] using pair_run [] (y :: ys) eq
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨streams xs [], by simpa [afterPair] using pair_run (x :: xs) [] eq⟩
    | cons y ys =>
      obtain ⟨st, hr⟩ := ih ys (eq && (x == y))
      refine ⟨st, ?_⟩
      rw [List.length_cons, List.length_cons, show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega,
        show 2*(min xs.length ys.length + 1)+2 = 2+(2*min xs.length ys.length + 2) by omega]
      have h := (pair_run (x :: xs) (y :: ys) eq).trans hr
      cases x <;> cases y <;> simpa [List.cons.injEq, Bool.and_assoc] using h

/-- A raw outgoing message passes the concrete bit comparison exactly when it is the
prescribed frame, including the canonical zero fields in an accepted halt. -/
theorem outgoing_checked (f : Frame w k) (raw : List Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min (1+(k+2)*w) raw.length + 2)
      (.left true) (streams f.bits raw) (.done (decide (f.bits = raw))) st := by
  simpa only [Frame.bits_length, Bool.true_and] using compare_run f.bits raw true

/-- A shared successor link has at most one locally admissible typed frame. -/
theorem unique_frame_on_link (raw : List Bool) (f : Frame w k) (h : f.bits = raw) :
    ∃! g : Frame w k, g.bits = raw := ⟨f, h, fun _ hg => Frame.bits_injective (hg.trans h.symm)⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamRAM
section
/-!
# Adaptive shared-memory instructions and signed paths

A control state in §7.2 contains the program counter and registers. It determines
the next instruction and its address before a probe. A load can choose its next
state from the retrieved word. A private routine reads a consecutive interval,
uses its own branch choices, and returns only its path contribution. This module
relates native execution to local guessed-word runs on these instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP
open VPVNP.BurstRAM (Word Memory)

variable {w : ℕ} {S : Type*}

/-- The integer contribution returned by a subroutine or ordinary sign instruction. -/
inductive Sign where
  | plus | minus | zero
  deriving DecidableEq

/-- Coefficient weight of a single local choice. -/
def Sign.value : Sign → ℤ
  | .plus => 1
  | .minus => -1
  | .zero => 0

/-- A decoded instruction at the current register state. Arithmetic, comparisons and
shifts give a local transition or rejection. An out-of-range burst rejects. Only the
sign is returned from its private run, indexed by the exact binary choices it consumes. -/
inductive Instr (w : ℕ) (S : Type*) where
  | accept | reject
  | localStep (next : S) (sign : Sign)
  | choose (next : Bool → S)
  | load (address : Word w) (next : Word w → S)
  | store (address value : Word w) (next : S)
  | call (address : Word w) (length : ℕ) (run : List (Word w) → List Bool → Option Sign) (next : S)

/-- Persistent external memory operations visible to the distributed validators. -/
def Instr.action : Instr w S → Option (TeamTranscript.Action (Word w))
  | .accept | .reject => none
  | .localStep .. | .choose .. => some (.ordinary none)
  | .load a _ => some (.ordinary (some (a.val, none)))
  | .store a v _ => some (.ordinary (some (a.val, some v)))
  | .call a q _ _ => if a.val + q ≤ 2 ^ w then some (.burst a.val q) else none

/-- Local state and path weight after the claimed probe values and private choices.
Unused choices at deterministic instructions are rejected. A store's previous
word contributes only to its memory record. -/
def Instr.advance : Instr w S → List Bool → List (Word w) → Option (S × Sign)
  | .localStep next sign, [], [] => some (next, sign)
  | .choose next, [b], [] => some (next b, .plus)
  | .load _ next, [], [v] => some (next v, .plus)
  | .store _ _ next, [], [_] => some (next, .plus)
  | .call _ q run next, bits, vs => if vs.length = q then (run vs bits).map (next, ·) else none
  | _, _, _ => none

/-- Old words at the accessed addresses, before executing the instruction. -/
def previous (m : Memory w) : TeamTranscript.Action (Word w) → List (Word w)
  | .ordinary none => []
  | .ordinary (some (a, _)) => [m a]
  | .burst a q => List.ofFn (fun i : Fin q => m (a + i.val))

/-- Only a store changes persistent memory. Consecutive subroutine reads are private input. -/
def afterAction (m : Memory w) : TeamTranscript.Action (Word w) → Memory w
  | .ordinary (some (a, some v)) => Function.update m a v
  | _ => m

/-- A path step retains its branch identity even if another choice yields the same state. -/
structure Event (w : ℕ) where
  /-- External action fetched before the read. -/
  action : TeamTranscript.Action (Word w)
  /-- Claimed previous words, in address order for a burst. -/
  old : List (Word w)
  /-- Exact binary choices consumed by this instruction or its private routine. -/
  choices : List Bool
  /-- Local signed contribution. -/
  sign : Sign

/-- Native execution on the true external memory. The choice tape has one block per
executed instruction, including empty blocks for deterministic transitions. -/
def execute (P : S → Instr w S) : S → Memory w → List (List Bool) → Option (List (Event w))
  | s, _, [] => match P s with | .accept => some [] | _ => none
  | s, m, bits :: rest =>
    match (P s).action with
    | none => none
    | some act =>
      match (P s).advance bits (previous m act) with
      | none => none
      | some (next, sign) => (execute P next (afterAction m act) rest).map fun tail =>
        ⟨act, previous m act, bits, sign⟩ :: tail

/-- Local instruction execution can use guessed words. The fetched action still depends
on the state reached by every preceding branch, read and register update. -/
def Local (P : S → Instr w S) : S → List (Event w) → Prop
  | s, [] => P s = .accept
  | s, e :: es => (P s).action = some e.action ∧
    ∃ next, (P s).advance e.choices e.old = some (next, e.sign) ∧ Local P next es

/-- The previous-word claims agree with chronological shared-memory execution. -/
def Correct (m : Memory w) : List (Event w) → Prop
  | [] => True
  | e :: es => e.old = previous m e.action ∧ Correct (afterAction m e.action) es

/-- Native accepting paths give locally valid transitions, true old words, and exactly
the original choice tape (including the private choices at each call). -/
theorem execute_spec {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} (h : execute P s m bits = some es) :
    Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  induction bits generalizing s m es with
  | nil =>
    cases hp : P s <;> simp [execute, hp] at h
    subst es
    exact ⟨hp, trivial, rfl⟩
  | cons b bs ih =>
    cases ha : (P s).action with
    | none => simp [execute, ha] at h
    | some act =>
      cases hn : (P s).advance b (previous m act) with
      | none => simp [execute, ha, hn] at h
      | some step =>
        obtain ⟨next, sign⟩ := step
        cases ht : execute P next (afterAction m act) bs with
        | none => simp [execute, ha, hn, ht] at h
        | some tail =>
          simp [execute, ha, hn, ht] at h
          subst es
          obtain ⟨hl, hc, hb⟩ := ih ht
          exact ⟨⟨ha, next, hn, hl⟩, ⟨rfl, hc⟩, congrArg (b :: ·) hb⟩

/-- Once the local words have been checked, instruction replay recovers the native
accepting path with its private choice identities. -/
theorem execute_iff {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} : execute P s m bits = some es ↔
      Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  refine ⟨execute_spec, ?_⟩
  rintro ⟨hl, hc, rfl⟩
  induction es generalizing s m with
  | nil => simp [execute, (show P s = .accept from hl)]
  | cons e es ih =>
    obtain ⟨ha, next, hn, hl'⟩ := hl
    obtain ⟨he, hc'⟩ := hc
    rcases e with ⟨act, vs, bits, sign⟩
    change vs = previous m act at he
    subst vs
    simp [execute, ha, hn, ih hl' hc']

/-- Read the claimed old words out of each instruction's portion of a chronological record
array. No previous-word claim can be dropped even when the instruction writes. -/
def Claims : ℕ → List (Event w) → List (TeamRecords.Record (Word w)) → Prop
  | _, [], rs => rs = []
  | t, e :: es, rs =>
    let k := (e.action.accesses t).length
    (rs.take k).map TeamRecords.Record.before = e.old ∧
      Claims (t + (1 + e.action.extra)) es (rs.drop k)

private theorem transcript_action (m : Memory w) (t : ℕ) (act : TeamTranscript.Action (Word w))
    (tail : List (TeamRecords.Access (Word w))) :
    ∃ rs : List (TeamRecords.Record (Word w)), rs.length = (act.accesses t).length ∧
      rs.map TeamRecords.Record.before = previous m act ∧
      TeamRecords.transcript m (act.accesses t ++ tail) =
        rs ++ TeamRecords.transcript (afterAction m act) tail := by
  cases act with
  | ordinary p =>
    cases p with
    | none => exact ⟨[], rfl, rfl, rfl⟩
    | some p =>
      obtain ⟨a, v⟩ := p
      cases v with
      | none =>
        refine ⟨[⟨a, t, m a, m a⟩], rfl, rfl, ?_⟩
        simp [TeamTranscript.Action.accesses, TeamRecords.transcript, TeamRecords.Access.record,
          afterAction, Function.update_eq_self]
      | some v => exact ⟨[⟨a, t, m a, v⟩], rfl, rfl, rfl⟩
  | burst a q =>
    refine ⟨_, ?_, ?_, TeamRecords.transcript_readBurst m a t q tail⟩
    · simp only [List.length_ofFn, TeamTranscript.Action.accesses]
      induction q generalizing a t with
      | zero => rfl
      | succ q ih => simp [TeamRecords.readBurst, ← ih]
    · rw [List.map_ofFn]; rfl

/-- Testing the fetched old-word lists against the canonical records recovers exactly
the adaptive chronological memory condition. -/
theorem claims_transcript_iff (m : Memory w) (t : ℕ) (es : List (Event w)) :
    Claims t es (TeamRecords.transcript m (TeamTranscript.probes Event.action t es)) ↔ Correct m es := by
  induction es generalizing t m with
  | nil => simp [Claims, Correct, TeamTranscript.probes, TeamRecords.transcript]
  | cons e es ih =>
    obtain ⟨rs, hlen, hwords, heq⟩ := transcript_action m t e.action
      (TeamTranscript.probes Event.action (t + (1 + e.action.extra)) es)
    simp only [TeamTranscript.probes, Claims, Correct, heq, ← hlen,
      List.take_left, List.drop_left, hwords, ih, eq_comm]


/-- The only old-word claims passing the local sorted checks are the actual ones,
including at loads which determine future register states and memory addresses. -/
theorem claims_of_history_iff {r h H I : ℕ} {hr : 0 < r} {header : ℕ → Word w}
    {es : List (Event w)} {t : TeamTranscript.History (Event w) (Word w) r h}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))}
    (hv : t.Valid hr H Event.action I header place es)
    (fit : (TeamTranscript.accesses Event.action I header es).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    Claims 1 es (t.records.drop I) ↔ Correct (RAMMemory.initialMemory I header) es := by
  rw [hv.records_eq fit, TeamTranscript.accesses, TeamRecords.transcript_initialization]
  let init := (List.range I).map (fun a => (⟨a, 0, 0, header a⟩ : TeamRecords.Record (Word w)))
  change Claims 1 es ((init ++ _).drop I) ↔ _
  have hlen : init.length = I := by simp [init]
  rw [← hlen, List.drop_left, hlen]
  exact claims_transcript_iff ..

/-- Native execution and local validation have the same signed paths at the team tick bound.
A valid local history determines every guessed word and every sorting and boundary message.
Conversely each native path extends uniquely, retaining its exact ordinary and private
choice tapes and the product of its signed contributions. -/
theorem eventually_execute_iff {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    (P : S → Instr w S) (start : S) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ I : ℕ, I ≤ r * (3 * TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun e => e.action.extra) es ≤ TeamScales.ticks ξ r n →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r))),
        execute P start (RAMMemory.initialMemory I header) bits = some es ↔
          ∃! t : TeamTranscript.History (Event w) (Word w) r h,
            t.Valid hr (TeamScales.block ξ n) Event.action I header place es ∧
            Local P start es ∧ Claims 1 es (t.records.drop I) ∧ es.map Event.choices = bits ∧
            t.weight (Sign.value ∘ Event.sign) = (es.map (Sign.value ∘ Event.sign)).prod := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr I hi header es bits bounded ht h place
  have hc := ht.trans (hcap r hr).le
  have fit := TeamTranscript.accesses_length_le Event.action header es hi
    (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨t, hv, hu⟩ := TeamTranscript.existsUnique_history hr h _ _ Event.action I header place es
    bounded hc fit
  constructor
  · intro he
    obtain ⟨hl, hm, hb⟩ := execute_spec he
    exact ⟨t, ⟨hv, hl, (claims_of_history_iff hv fit).mpr hm, hb, hv.weight_eq _⟩,
      fun t' ht' => hu t' ht'.1⟩
  · rintro ⟨t', ⟨hv', hl, hc', hb, _⟩, _⟩
    exact execute_iff.mpr ⟨hl, (claims_of_history_iff hv' fit).mp hc', hb⟩

end TeamRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionPaths
section
/-! # Finite signed path sums of the charged team RAM

The external instruction clock bounds the number of choice blocks. The private clock
bounds the length of each block, including branches inside bursts. These two bounds
make the accepting adaptive RAM paths finite without any finiteness assumption on
the semantic state space. The choice tape determines the event list even when distinct
branch choices give the same registers and sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamRAM
open BurstRAM (Word)
open scoped BigOperators Classical

/-- The machine, initial state, and the actual consecutive word header. -/
structure MachineInput (w : ℕ) (S : Type*) where
  /-- Fixed semantic instruction table. -/
  program : S → Instr w S
  /-- Initial control and registers. -/
  start : S
  /-- Number of occupied input addresses. -/
  inputSize : ℕ
  /-- Initial data at those addresses. -/
  header : ℕ → Word w

/-- Independent resource bounds on a chronological trace. -/
structure Within {w : ℕ} (ticks burst privateClock : ℕ) (es : List (Event w)) : Prop where
  /-- Total charged ticks, one plus the burst length at each call. -/
  cost : RAMBuckets.cost (fun e => e.action.extra) es ≤ ticks
  /-- Maximum number of consecutive addressed words read by a private routine. -/
  length : ∀ e ∈ es, e.action.extra ≤ burst
  /-- Maximum number of binary transitions on any instruction's exact private tape. -/
  choices : ∀ e ∈ es, e.choices.length ≤ privateClock

variable {w : ℕ} {S : Type*}

/-- Genuine accepting paths, retaining the individual private branch strings.
Every old word comes from execution on the real mutable external memory. -/
abbrev NativePath (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  { es : List (Event w) // execute M.program M.start (RAMMemory.initialMemory M.inputSize M.header)
      (es.map Event.choices) = some es ∧ Within ticks burst privateClock es }

private abbrev Tapes (ticks clock : ℕ) :=
  { bs : List (List Bool) // bs.length ≤ ticks ∧ ∀ b ∈ bs, b.length ≤ clock }

private theorem tapesFinite (ticks clock : ℕ) : Finite (Tapes ticks clock) := by
  let Short := {b : List Bool // b.length ≤ clock}
  let : Finite Short := List.finite_length_le Bool clock
  let : Finite {bs : List Short // bs.length ≤ ticks} := List.finite_length_le Short ticks
  let code (bs : Tapes ticks clock) : {s : List Short // s.length ≤ ticks} :=
    ⟨bs.val.attachWith _ bs.property.2, List.length_attachWith.le.trans bs.property.1⟩
  apply Finite.of_injective code
  intro b c he
  apply Subtype.ext
  simpa [code,Short] using congrArg (fun s : {s : List Short // s.length ≤ ticks} => s.val.map Subtype.val) he

/-- Every accepted trace is uniquely indexed by its actual chronological choice blocks. -/
instance finiteNativePath (M : MachineInput w S) (ticks burst clock : ℕ) :
    Finite (NativePath M ticks burst clock) := by
  let := tapesFinite ticks clock
  let tape (p : NativePath M ticks burst clock) : Tapes ticks clock := ⟨p.val.map Event.choices, by
    constructor
    · rw [List.length_map]; have h := p.property.2.cost; rw [RAMBuckets.cost_eq_length_add_probes] at h; omega
    · intro b hb; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb; exact p.property.2.choices e he⟩
  apply Finite.of_injective tape
  intro p q he
  apply Subtype.ext
  have ht : p.val.map Event.choices = q.val.map Event.choices := congrArg Subtype.val he
  have hx := p.property.1
  rw [ht,q.property.1] at hx
  exact Option.some.inj hx.symm

/-- The paper's weight on an accepting path, multiplying only the actual instruction signs. -/
def pathWeight (es : List (Event w)) : ℤ := (es.map (Sign.value ∘ Event.sign)).prod

/-- Signed value of the RAM on its true shared memory up to the charged cutoff. -/
noncomputable def nativeValue (M : MachineInput w S) (ticks burst privateClock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (NativePath M ticks burst privateClock)
  ∑ p : NativePath M ticks burst privateClock, pathWeight p.val

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionHistory
section
/-! # Weight-preserving reindexing of the capped RAM paths by team histories

The register replays may use claimed old words, while the physical checks recover the true
memory trace. Below the charged scheduling bound, each chronological accepting path extends
uniquely to all blocks, sorting exchanges, and predecessor fields. The placement of records
can be selected from the path, as it is for physically interleaved processor rows. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamRAM
open BurstRAM (Word)
open scoped BigOperators Classical

/-- Geometry and clock bounds of one team. The block capacity leaves enough idle ticks at
each handoff for the largest admissible burst. -/
structure Bounds (r I : ℕ) where
  /-- Tick block per processor. -/
  block : ℕ
  /-- Maximum burst length. -/
  burst : ℕ
  /-- Logical charged clock for the native path. -/
  ticks : ℕ
  /-- Maximum binary choices in any individual private instruction. -/
  privateClock : ℕ
  /-- There is at least one real processor. -/
  positive : 0 < r
  /-- All allowed ticks can be placed despite the worst-case idle suffixes. -/
  capacity : ticks ≤ r*(block-burst)
  /-- The literal, exterior and pin fields fit in the time-zero sorting array. -/
  headerSize : I ≤ r*(3*block)

variable {r I w : ℕ} {S : Type*}

/-- Height of one local power-of-two sorting block. -/
abbrev Bounds.height (b : Bounds r I) := Nat.clog 2 (4*b.block)

/-- The path can determine the physical interleaving, for example by the computed start
position and occupied length of each real processor's local record row. -/
abbrev Placement (b : Bounds r I) (w : ℕ) :=
  List (Event w) → Equiv.Perm (Fin (2^(b.height+Nat.clog 2 r)))

private theorem fits (M : MachineInput w S) (b : Bounds r M.inputSize) (es : List (Event w))
    (h : Within b.ticks b.burst b.privateClock es) :
    (TeamTranscript.accesses Event.action M.inputSize M.header es).length ≤ 2^(b.height+Nat.clog 2 r) := by
  have ht := (h.cost.trans b.capacity).trans (Nat.mul_le_mul_left r (Nat.sub_le ..))
  have hp := (TeamTranscript.probes_spec Event.action 1 es).1
  rw [TeamTranscript.accesses,List.length_append,TeamRecords.initialization,List.length_map,List.length_range]
  calc
    _ ≤ r*(3*b.block) + r*b.block := Nat.add_le_add b.headerSize (hp.trans ht)
    _ = 4*b.block*r := by ring
    _ ≤ 2^b.height * 2^Nat.clog 2 r := Nat.mul_le_mul
      (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = _ := (Nat.pow_add ..).symm

/-- Successful team histories are defined by the local instruction, block, sorting and
memory predicates. Native execution is reconstructed by the proof. -/
abbrev CheckedHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :=
  {t : TeamTranscript.History (Event w) (Word w) r b.height //
    let es := t.chunks.flatten
    t.Valid b.positive b.block Event.action M.inputSize M.header (place es) es ∧
    Local M.program M.start es ∧ Claims 1 es (t.records.drop M.inputSize) ∧
    Within b.ticks b.burst b.privateClock es }

private theorem unique_history (M : MachineInput w S) (b : Bounds r M.inputSize)
    (place : Placement b w) (p : NativePath M b.ticks b.burst b.privateClock) :
    ∃! t : TeamTranscript.History (Event w) (Word w) r b.height,
      t.Valid b.positive b.block Event.action M.inputSize M.header (place p.val) p.val :=
  TeamTranscript.existsUnique_history b.positive b.height b.block b.burst Event.action M.inputSize M.header
    (place p.val) p.val p.property.2.length (p.property.2.cost.trans b.capacity) (fits M b _ p.property.2)

private noncomputable def extend (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (p : NativePath M b.ticks b.burst b.privateClock) : CheckedHistory M b place := by
  let h := unique_history M b place p
  let t := h.exists.choose
  have hv := h.exists.choose_spec
  have hpath := hv.2.1
  refine ⟨t,?_⟩
  change t.Valid _ _ _ _ _ (place t.chunks.flatten) t.chunks.flatten ∧ _
  rw [hpath]
  obtain ⟨hl,hc,_⟩ := execute_spec p.property.1
  exact ⟨hv,hl,(claims_of_history_iff hv (fits M b p.val p.property.2)).mpr hc,p.property.2⟩

private def recover (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (t : CheckedHistory M b place) : NativePath M b.ticks b.burst b.privateClock :=
  ⟨t.val.chunks.flatten, by
    obtain ⟨hv,hl,hc,hw⟩ := t.property
    exact ⟨execute_iff.mpr ⟨hl,(claims_of_history_iff hv (fits M b _ hw)).mp hc,rfl⟩,hw⟩⟩

/-- The two maps reconstruct exactly the original choice-labeled accepting trace and its
unique validating history. Identical control destinations reached by different choices are
still separate paths. -/
noncomputable def pathEquivHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    NativePath M b.ticks b.burst b.privateClock ≃ CheckedHistory M b place where
  toFun := extend M b place
  invFun := recover M b place
  left_inv p := Subtype.ext (unique_history M b place p).exists.choose_spec.2.1
  right_inv t := by
    apply Subtype.ext
    let p := recover M b place t
    exact (unique_history M b place p).unique (unique_history M b place p).exists.choose_spec t.property.1

instance finiteCheckedHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    Finite (CheckedHistory M b place) := Finite.of_equiv _ (pathEquivHistory M b place)

/-- Weighted sum over all successful local typed histories. -/
noncomputable def historyValue (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) : ℤ :=
  letI := Fintype.ofFinite (CheckedHistory M b place)
  ∑ t : CheckedHistory M b place, t.val.weight (Sign.value ∘ Event.sign)

/-- Summing local signs over the entire typed histories gives exactly the paper's
signed computation value up to its charged cutoff, with no path multiplicity factor. -/
theorem historyValue_eq_native (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    historyValue M b place = nativeValue M b.ticks b.burst b.privateClock := by
  unfold historyValue nativeValue
  apply Finset.sum_equiv (pathEquivHistory M b place).symm (by simp)
  intro t _
  exact t.property.1.weight_eq (Sign.value ∘ Event.sign)

/-- The paper's actual exponents meet the numerical assumptions on the path bijection
and weighted finite sum, uniformly in positive team size. -/
theorem eventually_bounds {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r I, 0 < r → I ≤ r*(3*TeamScales.block ξ n) →
      ∃ b : Bounds r I, b.block = TeamScales.block ξ n ∧ b.burst = TeamScales.width n (1/2) ∧
        b.ticks = TeamScales.ticks ξ r n ∧ b.privateClock = n^25 := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hn
  intro r I hr hi
  exact ⟨⟨_,_,_,_,hr,(hn r hr).le,hi⟩,rfl,rfl,rfl,rfl⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamNativeNonzeroCongr
section
/-! # Native signed values after adding zero-returning timeouts

A zero private result kills the weight of the entire chronological path.
Instructions may differ on such paths while the actual mutable-memory
execution, every choice block, and every nonzero path weight agree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ} {S : Type*}

/-- Agreement of the real external actions and of every nonzero return on the
same probed old words and the same choice string. -/
structure Instr.NonzeroAgreement (a b : Instr w S) : Prop where
  /-- The two tables finish a successful computation in the same states. -/
  accepts : a = .accept ↔ b = .accept
  /-- The memory address, write and burst length coincide before the call. -/
  action : a.action = b.action
  /-- Positive and negative local returns have exactly the same successors. -/
  advance : ∀ bits vs next sign, sign ≠ .zero →
    (a.advance bits vs = some (next,sign) ↔ b.advance bits vs = some (next,sign))

/-- Interchange two tables in a nonzero agreement. -/
theorem Instr.NonzeroAgreement.symm {a b : Instr w S} (h : a.NonzeroAgreement b) :
    b.NonzeroAgreement a :=
  ⟨h.accepts.symm,h.action.symm,fun bits vs next sg hz => (h.advance bits vs next sg hz).symm⟩

private theorem transfer_execution {P R : S → Instr w S} (agree : ∀ s, (P s).NonzeroAgreement (R s))
    (s : S) (mem : Memory w) (tape : List (List Bool)) (es : List (Event w))
    (hn : ∀ e ∈ es, e.sign ≠ .zero) (run : execute P s mem tape = some es) :
    execute R s mem tape = some es := by
  induction tape generalizing s mem es with
  | nil =>
    have ha : P s = .accept ∧ es = [] := by
      cases h : P s <;> simp_all [execute]
    simp [execute,(agree s).accepts.mp ha.1,ha.2]
  | cons bits tail ih =>
    rw [execute] at run
    cases hact : (P s).action with
    | none => simp [hact] at run
    | some act =>
      cases hstep : (P s).advance bits (previous mem act) with
      | none => simp [hact,hstep] at run
      | some z =>
        rcases z with ⟨next,sg⟩
        simp only [hact,hstep,Option.map_eq_some_iff] at run
        obtain ⟨rest,hr,rfl⟩ := run
        have hsg : sg ≠ .zero := hn _ (List.mem_cons_self)
        have hr' := ih next (afterAction mem act) rest (fun e he => hn e (List.mem_cons_of_mem _ he)) hr
        have hs' := (agree s).advance bits (previous mem act) next sg hsg
        simp [execute,← (agree s).action,hact,hs'.mp hstep,hr']

/-- Agreement on nonzero instructions extends to the complete real-memory
execution with its entire ordered event list and every original choice bit. -/
theorem execute_nonzero_iff {P R : S → Instr w S} (agree : ∀ s, (P s).NonzeroAgreement (R s))
    (s : S) (mem : Memory w) (bits : List (List Bool)) (es : List (Event w))
    (h : ∀ e ∈ es, e.sign ≠ .zero) :
    execute P s mem bits = some es ↔ execute R s mem bits = some es :=
  ⟨transfer_execution agree s mem bits es h,transfer_execution (fun s => (agree s).symm) s mem bits es h⟩

end TeamRAM

namespace TeamContraction

open VPVNP TeamRAM
open scoped BigOperators Classical

variable {w : ℕ} {S : Type*}

private theorem signs_nonzero {es : List (Event w)} (h : pathWeight es ≠ 0) :
    ∀ e ∈ es, e.sign ≠ .zero := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    have h' : x.sign.value * pathWeight xs ≠ 0 := h
    have hx : x.sign ≠ .zero := by intro hz; apply h'; simp [hz,Sign.value]
    have ht : pathWeight xs ≠ 0 := by intro hz; apply h'; simp [hz]
    intro e he
    obtain rfl | he := List.mem_cons.mp he
    · exact hx
    · exact ih ht e he

private theorem sum_support {X : Type*} [Fintype X] (f : X → ℤ) :
    ∑ x, f x = ∑ x : {x : X // f x ≠ 0}, f x.val := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun x : X => f x ≠ 0) f
  have hz : ∑ x : {x : X // ¬ f x ≠ 0}, f x.val = 0 :=
    Finset.sum_eq_zero fun x _ => not_not.mp x.property
  rw [hz,add_zero] at h
  exact h.symm

/-- A private timeout can add zero-weight accepting histories. The same real
positive and negative path lists give the same signed value under all three
bounds on ticks, burst length and private choices. -/
theorem nativeValue_congr_nonzero (M N : MachineInput w S) (start : M.start = N.start)
    (size : M.inputSize = N.inputSize) (header : M.header = N.header)
    (agree : ∀ s, (M.program s).NonzeroAgreement (N.program s)) (ticks burst privateClock : ℕ) :
    nativeValue M ticks burst privateClock = nativeValue N ticks burst privateClock := by
  let A := NativePath M ticks burst privateClock
  let B := NativePath N ticks burst privateClock
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have ok (es : List (Event w)) (nz : pathWeight es ≠ 0) :
      (execute M.program M.start (RAMMemory.initialMemory M.inputSize M.header) (es.map Event.choices) = some es) ↔
      (execute N.program N.start (RAMMemory.initialMemory N.inputSize N.header) (es.map Event.choices) = some es) := by
    rw [start,size,header]
    exact execute_nonzero_iff agree _ _ _ _ (signs_nonzero nz)
  let e : {a : A // pathWeight a.val ≠ 0} ≃ {b : B // pathWeight b.val ≠ 0} :=
    { toFun := fun a => ⟨⟨a.val.val,(ok _ a.property).mp a.val.property.1,a.val.property.2⟩,a.property⟩
      invFun := fun b => ⟨⟨b.val.val,(ok _ b.property).mpr b.val.property.1,b.val.property.2⟩,b.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  change (∑ a : A, pathWeight a.val) = ∑ b : B, pathWeight b.val
  rw [sum_support (fun a : A => pathWeight a.val),sum_support (fun b : B => pathWeight b.val)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRecords
section
/-!
# Preorder records for a coefficient query

The table requests of Lemma 2.3 serve directly as the node records. A terminal record
stores its state and variable, while a production record stores its layer, state, split
and two child states. The finite types check the ranges. The tagged alternatives carry
only the fields they use, so there is a unique representation for each record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- The layer of a record is one less than its number of terminal descendants. -/
def depth : GrammarLabel V H n → ℕ
  | .inl _ => 0
  | .inr ⟨d, _⟩ => d.val

/-- The grammar state required at this node. -/
def state : GrammarLabel V H n → H
  | .inl (h, _) => h
  | .inr ⟨_, h, _⟩ => h

/-- A terminal contributes its query variable, and an internal production contributes none. -/
def terminal : GrammarLabel V H n → Option V
  | .inl (_, v) => some v
  | .inr _ => none

/-- Encode an ordered parse in preorder, retaining every table label exactly once. -/
def encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) : List (GrammarLabel V H n) :=
  match d, p with
  | ⟨0, _⟩, .leaf v => [.inl (h, v)]
  | ⟨k+1, hk⟩, .node b i j l r =>
    .inr ⟨⟨k+1, hk⟩, h, b, i, j⟩ ::
      (encode (leftDegree ⟨k+1, hk⟩ b) i l ++ encode (rightDegree ⟨k+1, hk⟩ b) j r)
termination_by d.val
decreasing_by all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- The layer-`k` block contains exactly `2k+1` records, including its root. -/
theorem encode_length (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (encode d h p).length = 2*d.val+1 := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, List.length_cons, List.length_append, ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l,
          ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r]
        dsimp [leftDegree, rightDegree]
        have := b.isLt
        omega

/-- The terminal fields in the block, read with their multiplicities, are the ordered
terminal word of the tree. -/
theorem encode_filterMap_terminal (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (encode d h p).filterMap terminal = p.leaves := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, List.filterMap_cons_none (by rfl), List.filterMap_append,
          ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l, ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r]
        rfl

/-- The parameter exponents are exactly the counts of the corresponding records. -/
theorem encode_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((encode d h p).map (fun r => Finsupp.single r 1)).sum = histogram d h p := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode, histogram]; simp
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, histogram, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
          ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l, ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r, add_assoc]

/-- A bounded-address read checks the layer and state of one record. -/
def RootAt (rs : List (GrammarLabel V H n)) (u k : ℕ) (h : H) : Prop :=
  ∃ r, rs[u]? = some r ∧ depth r = k ∧ state r = h

/-- A local check requires the entire declared interval to fit and the two child addresses
to carry their prescribed layer and state. A terminal has no child requests. -/
def Local (rs : List (GrammarLabel V H n)) (u : ℕ) (r : GrammarLabel V H n) : Prop :=
  u + 2*depth r < rs.length ∧ match r with
  | .inl _ => True
  | .inr ⟨d, _, b, i, j⟩ =>
      RootAt rs (u+1) b.val i ∧ RootAt rs (u+2*(b.val+1)) (d.val-1-b.val) j

/-- These simultaneous per-record checks constitute the preorder block verifier. -/
def Valid (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : Prop :=
  rs.length = 2*d.val+1 ∧ RootAt rs 0 d.val h ∧ ∀ u r, rs[u]? = some r → Local rs u r

/-- The preorder block starts with the requested state and degree. -/
theorem encode_root (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    RootAt (encode d h p) 0 d.val h := by
  obtain ⟨k, hk⟩ := d
  cases k with
  | zero => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩
  | succ k => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRecordsDecode
section
/-! # Unique decoding of a locally checked preorder certificate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- Preorder records determine the tree: the split fixes the exact length of each child block. -/
theorem encode_injective (d : Fin n) (h : H) : Function.Injective (encode (V := V) d h) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      intro p q e
      cases p with
      | leaf v =>
        cases q with
        | leaf w =>
          rw [encode, encode] at e
          simpa using e
    | succ k =>
      intro p q e
      cases p with
      | node b i j l r =>
        cases q with
        | node b' i' j' l' r' =>
          rw [encode, encode] at e
          obtain ⟨he, ht⟩ := List.cons.inj e
          have es : (i, b, j) = (i', b', j') := by
            have hp := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
            simpa using congrArg (fun x => (x.2.2.1, x.2.1, x.2.2.2)) hp
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj es |>.imp_right Prod.mk.inj
          let d : Fin n := ⟨k+1,hk⟩
          obtain ⟨hl, hr⟩ := List.append_inj ht
            ((encode_length (leftDegree d b) i l).trans (encode_length (leftDegree d b) i l').symm)
          have el := ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i hl
          have er := ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j hr
          cases el
          cases er
          rfl

private theorem decode_at (rs : List (GrammarLabel V H n))
    (loc : ∀ u r, rs[u]? = some r → Local rs u r) (d : Fin n) (h : H) (u : ℕ)
    (root : RootAt rs u d.val h) :
    ∃ p : OrderedParse V H d.val, ∀ t < (encode d h p).length,
      rs[u+t]? = (encode d h p)[t]? := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h u with
  | h d ih =>
    obtain ⟨record, hread, hd, hs⟩ := root
    rcases record with ⟨a, v⟩ | ⟨e, a, b, i, j⟩
    · obtain ⟨k,hk⟩ := d
      change 0 = k at hd
      subst k
      change a = h at hs
      subst a
      refine ⟨.leaf v, ?_⟩
      rw [encode]
      intro t ht
      have : t = 0 := by simpa using ht
      subst t
      simpa using hread
    · have de : e = d := Fin.ext hd
      subst e
      change a = h at hs
      subst a
      obtain ⟨k, hk⟩ := d
      cases k with
      | zero => exact Fin.elim0 b
      | succ k =>
        let d : Fin n := ⟨k+1,hk⟩
        have check := loc _ _ hread
        obtain ⟨l, hl⟩ := ih _ (leftDegree_lt d b) i (u+1) check.2.1
        obtain ⟨r, hr⟩ := ih _ (rightDegree_lt d b) j (u+2*(b.val+1)) check.2.2
        refine ⟨.node b i j l r, ?_⟩
        rw [encode.eq_2 h k hk b i j l r]
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d, h, b, i, j⟩
        change ∀ t < (row :: (L ++ R)).length, rs[u+t]? = (row :: (L ++ R))[t]?
        have hL : L.length = 2*b.val+1 := encode_length ..
        intro t ht
        cases t with
        | zero => simpa using hread
        | succ t =>
          rw [List.getElem?_cons_succ]
          by_cases small : t < L.length
          · rw [List.getElem?_append_left small, show u + (t+1) = (u+1) + t by omega]
            exact hl t small
          · rw [List.getElem?_append_right (Nat.le_of_not_gt small)]
            have bound : t-L.length < R.length := by
              simp only [List.length_cons, List.length_append] at ht
              omega
            rw [show u + (t+1) = (u + 2*(b.val+1)) + (t-L.length) by omega]
            exact hr _ bound

/-- A locally valid block encodes exactly one ordered parse of the prescribed layer and state. -/
theorem existsUnique_encode_of_valid {d : Fin n} {h : H} {rs : List (GrammarLabel V H n)}
    (valid : Valid d h rs) : ∃! p : OrderedParse V H d.val, encode d h p = rs := by
  obtain ⟨p, hp⟩ := decode_at rs valid.2.2 d h 0 valid.2.1
  have e : encode d h p = rs := by
    apply List.ext_getElem
    · exact (encode_length ..).trans valid.1.symm
    · intro i hi hi'
      have hi_eq := hp i hi
      simpa only [Nat.zero_add, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.some.injEq] using hi_eq.symm
  exact ⟨p, e, fun q hq => encode_injective d h (hq.trans e.symm)⟩

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRecordsValid
section
/-! # Soundness of the preorder encoding for the simultaneous child checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

private def Slice {α : Type*} (xs ys : List α) (offset : ℕ) : Prop :=
  offset + xs.length ≤ ys.length ∧ ∀ i < xs.length, ys[offset+i]? = xs[i]?

private theorem slice_left {α : Type*} (a : α) (xs ys : List α) :
    Slice xs (a :: (xs ++ ys)) 1 := by
  constructor
  · simp; omega
  · intro i hi
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hi]

private theorem slice_right {α : Type*} (a : α) (xs ys : List α) :
    Slice ys (a :: (xs ++ ys)) (xs.length+1) := by
  constructor
  · simp; omega
  · intro i _
    rw [show xs.length + 1 + i = (xs.length + i) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem root_shift {xs ys : List (GrammarLabel V H n)} {v u k : ℕ} {h : H}
    (hs : Slice xs ys v) (hx : RootAt xs u k h) : RootAt ys (v+u) k h := by
  obtain ⟨r, hread, hdepth, hstate⟩ := hx
  exact ⟨r, (hs.2 u (List.getElem?_eq_some_iff.mp hread).choose).trans hread, hdepth, hstate⟩

private theorem local_shift {xs ys : List (GrammarLabel V H n)} {v u : ℕ} {r : GrammarLabel V H n}
    (hs : Slice xs ys v) (hx : Local xs u r) : Local ys (v+u) r := by
  refine ⟨by have := hx.1; have := hs.1; omega, ?_⟩
  rcases r with r | ⟨d, h, b, i, j⟩
  · trivial
  · exact ⟨by simpa only [Nat.add_assoc] using root_shift hs hx.2.1,
           by simpa only [Nat.add_assoc] using root_shift hs hx.2.2⟩

/-- Every preorder certificate emitted by an ordered tree passes all interval, label,
and child-address checks simultaneously. -/
theorem encode_valid (d : Fin n) (h : H) (p : OrderedParse V H d.val) : Valid d h (encode d h p) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    refine ⟨encode_length .., encode_root .., ?_⟩
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [encode]
        intro u r hr
        obtain ⟨hu, hval⟩ := List.getElem?_eq_some_iff.mp hr
        have : u = 0 := by simpa using hu
        subst u; subst r
        exact ⟨by simp [depth], trivial⟩
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d,h,b,i,j⟩
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        have hlLen : L.length = 2*b.val+1 := hl.1
        have hrLen : R.length = 2*(k-b.val)+1 := hr.1
        have sl := slice_left row L R
        have sr := slice_right row L R
        rw [encode]
        change ∀ u t, (row :: (L ++ R))[u]? = some t → Local (row :: (L ++ R)) u t
        intro u t ht
        cases u with
        | zero =>
          have ht' : row = t := Option.some.inj ht
          subst t
          refine ⟨?_, ?_, ?_⟩
          · simp only [row, depth, d, List.length_cons, List.length_append, hlLen, hrLen]
            have := b.isLt; omega
          · have hh := root_shift sl hl.2.1
            exact hh
          · have e : 0+2*(b.val+1) = (L.length+1)+0 := by omega
            rw [e]
            exact root_shift sr hr.2.1
        | succ u =>
          by_cases hu : u < L.length
          · have eq : L[u]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_left hu] using ht
            simpa only [Nat.add_comm 1 u] using local_shift sl (hl.2.2 u t eq)
          · have hu' : L.length ≤ u := by omega
            have eq : R[u-L.length]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_right hu'] using ht
            have e : u+1 = (L.length+1)+(u-L.length) := by omega
            rw [e]
            exact local_shift sr (hr.2.2 _ t eq)

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRecordsPacked
section
/-! # Fixed-width fields for the guessed preorder records of Lemma 2.3 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two tag bits and six unsigned words suffice for a parse record. The variable of a
terminal is a bit position paired with its selected Boolean value. -/
structure Fields where
  /-- True for a binary production, false for a terminal. -/
  binary : Bool
  /-- Grammar state of this node. -/
  parent : ℕ
  /-- Number of leaves in the subtree minus one. -/
  layer : ℕ
  /-- Number of leaves in the left subtree minus one, used only in a production. -/
  split : ℕ
  /-- State of the left child. -/
  left : ℕ
  /-- State of the right child. -/
  right : ℕ
  /-- Query position used only by a terminal. -/
  pos : ℕ
  /-- Requested bit at the query position. -/
  bit : Bool
  deriving DecidableEq

variable {m g n : ℕ}

/-- Canonical word fields for a table label, setting every unused field to zero. -/
def pack : GrammarLabel (Fin m × Bool) (Fin g) n → Fields
  | .inl (h, v, b) => ⟨false, h.val, 0, 0, 0, 0, v.val, b⟩
  | .inr ⟨d, h, k, i, j⟩ => ⟨true, h.val, d.val, k.val, i.val, j.val, 0, false⟩

/-- Decode a guessed record, rejecting out-of-range fields and nonzero padding. -/
def unpack (m g n : ℕ) (a : Fields) : Option (GrammarLabel (Fin m × Bool) (Fin g) n) :=
  if hh : a.parent < g then
    if a.binary then
      if h : a.layer < n ∧ a.split < a.layer ∧ a.left < g ∧ a.right < g ∧
          a.pos = 0 ∧ a.bit = false then
        some (.inr ⟨⟨a.layer, h.1⟩, ⟨a.parent, hh⟩, ⟨a.split, h.2.1⟩,
          ⟨a.left, h.2.2.1⟩, ⟨a.right, h.2.2.2.1⟩⟩)
      else none
    else
      if h : a.pos < m ∧ a.layer = 0 ∧ a.split = 0 ∧ a.left = 0 ∧ a.right = 0 then
        some (.inl (⟨a.parent, hh⟩, ⟨a.pos, h.1⟩, a.bit))
      else none
  else none

/-- Every table label survives its range and padding checks. -/
theorem unpack_pack (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    unpack m g n (pack t) = some t := by
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩ <;> simp [pack, unpack]

/-- Every accepted encoding is canonical, including fields that its record type does not use. -/
theorem pack_of_unpack {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    (ha : unpack m g n a = some t) : pack t = a := by
  cases a with
  | mk tag h d b i j v bit =>
    cases tag <;> simp only [unpack, Bool.false_eq_true, ↓reduceIte] at ha
    all_goals
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      have he := Option.some.inj ha
      subst t
      simp_all [pack]

/-- The range-check accepts a record exactly when its words are those of the decoded label. -/
theorem unpack_eq_some_iff {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n} :
    unpack m g n a = some t ↔ a = pack t :=
  ⟨fun h => (pack_of_unpack h).symm, fun h => h ▸ unpack_pack t⟩

/-- A common bit width for every numerical field of a preorder record. -/
def recordWidth (m g n : ℕ) : ℕ := Nat.clog 2 (max m (max g n) + 1)

/-- All six words of an accepted record fit in the advertised width. The two remaining
fields are single Boolean bits. -/
theorem fields_fit (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    let a := pack t
    let B := 2 ^ recordWidth m g n
    a.parent < B ∧ a.layer < B ∧ a.split < B ∧ a.left < B ∧ a.right < B ∧ a.pos < B := by
  have bound : max m (max g n) < 2 ^ recordWidth m g n :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩
  · simp only [pack]
    have := h.isLt; have := v.isLt; omega
  · simp only [pack]
    have := h.isLt; have := d.isLt; have := k.isLt; have := i.isLt; have := j.isLt
    omega

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRecordsQuery
section
/-! # Comparing padded query records and counting each ordered parse once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n m : ℕ}

/-- The list of records emits one key per slot, with a single dummy key for every
internal node. -/
def keys (rs : List (GrammarLabel V H n)) : Multiset (Option V) :=
  (rs.map terminal : List (Option V))

/-- The preorder encoding produces exactly one dummy for each internal node and the
multiset of the actual terminal variables with all repetitions. -/
theorem keys_encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    keys (encode d h p) =
      Multiset.replicate d.val none + (p.leaves : Multiset V).map some := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        rw [encode]
        simp only [keys, List.map_cons, List.map_append, terminal, OrderedParse.leaves]
        change none ::ₘ (keys L + keys R) =
          Multiset.replicate (k+1) none + ((l.leaves : Multiset V) + r.leaves).map some
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        change keys L = Multiset.replicate b.val none + _ at hl
        change keys R = Multiset.replicate (k-b.val) none + _ at hr
        have split : b.val + (k-b.val) = k := by have := b.isLt; omega
        have hrep : Multiset.replicate k (none : Option V) =
            Multiset.replicate b.val none + Multiset.replicate (k-b.val) none :=
          (congrArg (fun z => Multiset.replicate z none) split.symm).trans
            (Multiset.replicate_add ..)
        rw [hl, hr, Multiset.replicate_succ, Multiset.cons_add, Multiset.map_add, hrep]
        congr 1
        ac_rfl

/-- Padded comparison against the requested variables. Both sides contain one key for
each of the `2m−1` slots when the query has the prescribed degree. -/
def Matches (d : Fin n) (q : Fin m → V) (rs : List (GrammarLabel V H n)) : Prop :=
  keys rs = Multiset.replicate d.val none + (List.ofFn q : Multiset V).map some

/-- The comparison can be implemented by sorting both key blocks and testing equality. -/
theorem matches_iff_sorted [LinearOrder (Option V)] (d : Fin n) (q : Fin m → V)
    (rs : List (GrammarLabel V H n)) :
    Matches d q rs ↔ (keys rs).sort (· ≤ ·) =
      (Multiset.replicate d.val none + (List.ofFn q : Multiset V).map some).sort (· ≤ ·) := by
  constructor
  · exact congrArg (fun s : Multiset (Option V) => s.sort (· ≤ ·))
  · intro he
    have := congrArg (fun xs : List (Option V) => (xs : Multiset (Option V))) he
    simpa only [Matches, Multiset.sort_eq] using this

/-- For an encoded tree the padded-key comparison is exactly the leaf assignment
condition of the coefficient query. -/
theorem matches_encode_iff (d : Fin n) (h : H) (p : OrderedParse V H d.val) (q : Fin m → V) :
    Matches d q (encode d h p) ↔ Nonempty (LeafBijection p.leaves q) := by
  rw [Matches, keys_encode, add_right_inj, LeafBijection.nonempty_iff]
  exact (Multiset.map_injective (Option.some_injective _)).eq_iff

/-- Ordered parse choices for a paired variable query are in bijection with the accepted
preorder blocks. Equality of variables includes the queried position, making the assignment
of the leaves to positions unique. -/
noncomputable def queryEquiv (d : Fin n) (h : H) (x : Fin m → Bool) :
    ParseChoice H d x ≃ {rs : List (GrammarLabel (Fin m × Bool) H n) //
      Valid d h rs ∧ Matches d (fun i => (i, x i)) rs} := by
  classical
  let f := fun a : ParseChoice H d x =>
    (⟨encode d h a.1, encode_valid d h a.1,
      (matches_encode_iff ..).mpr ⟨a.2⟩⟩ :
      {rs : List (GrammarLabel (Fin m × Bool) H n) //
        Valid d h rs ∧ Matches d (fun i => (i, x i)) rs})
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, bp⟩ ⟨q, bq⟩ he
    have hpq := encode_injective d h (congrArg Subtype.val he)
    change p = q at hpq
    subst q
    have := LeafBijection.subsingleton_of_injective p.leaves (q := fun i => (i, x i))
      fun _ _ he => congrArg Prod.fst he
    rw [Subsingleton.elim bp bq]
  · rintro ⟨rs, hvalid, hmatch⟩
    obtain ⟨p, rfl, _⟩ := existsUnique_encode_of_valid hvalid
    obtain ⟨b⟩ := (matches_encode_iff ..).mp hmatch
    exact ⟨⟨p, b⟩, rfl⟩

/-- The bijection sends each counted parse to its actual preorder records. -/
theorem queryEquiv_apply (d : Fin n) (h : H) (x : Fin m → Bool) (p : ParseChoice H d x) :
    (queryEquiv d h x p).val = encode d h p.1 := rfl

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRecordsCheck
section
/-!
# The child requests and local tests of a preorder block

A verifier checks one interval per row. Its one root read and two reads per production can
all be issued simultaneously: no returned value is used to choose the address of another
read. The payload of a read consists only of the layer and grammar state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n : ℕ}

/-- One addressed layer/state check. A missing table row causes rejection. -/
structure ChildRequest (H : Type*) where
  /-- Row index inside this tree's block. -/
  address : ℕ
  /-- Required layer (number of leaves minus one). -/
  layer : ℕ
  /-- Required grammar state. -/
  parent : H

/-- A production at `u` emits its two child reads. A terminal emits none. -/
def childRequests (u : ℕ) : GrammarLabel V H n → List (ChildRequest H)
  | .inl _ => []
  | .inr ⟨d, _, b, i, j⟩ => [⟨u + 1, b.val, i⟩, ⟨u + 2*(b.val+1), d.val-1-b.val, j⟩]

/-- Reads for a consecutive block of records, beginning at the specified address. -/
def requestsFrom (u : ℕ) : List (GrammarLabel V H n) → List (ChildRequest H)
  | [] => []
  | r :: rs => childRequests u r ++ requestsFrom (u+1) rs

/-- The full batch contains the root read followed by the reads for each production. -/
def allRequests (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : List (ChildRequest H) :=
  ⟨0, d.val, h⟩ :: requestsFrom 0 rs

/-- Check the returned layer and state, rejecting an out-of-range address. -/
def readOK [DecidableEq H] (table : List (GrammarLabel V H n)) (q : ChildRequest H) : Bool :=
  match table[q.address]? with
  | none => false
  | some r => decide (depth r = q.layer ∧ state r = q.parent)

/-- Read acceptance is precisely the root-at-address predicate. -/
theorem readOK_iff [DecidableEq H] (table : List (GrammarLabel V H n)) (q : ChildRequest H) :
    readOK table q = true ↔ RootAt table q.address q.layer q.parent := by
  unfold readOK RootAt
  cases table[q.address]? <;> simp

/-- An internal-node interval must stay inside the block. The same inequality checks
that a terminal's own address is present. -/
def boundsFrom (size u : ℕ) : List (GrammarLabel V H n) → Bool
  | [] => true
  | r :: rs => decide (u + 2*depth r < size) && boundsFrom size (u+1) rs

/-- The range and padding tests on the raw fields occur in `unpack`; on typed labels
only the length, interval checks and returned child labels remain. -/
def check [DecidableEq H] (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : Bool :=
  decide (rs.length = 2*d.val+1) && boundsFrom rs.length 0 rs &&
    (allRequests d h rs).all (readOK rs)

private theorem rowCheck_iff [DecidableEq H] (table : List (GrammarLabel V H n))
    (u : ℕ) (r : GrammarLabel V H n) :
    (u + 2*depth r < table.length ∧ (childRequests u r).all (readOK table) = true) ↔
      Local table u r := by
  rcases r with v | ⟨d, h, b, i, j⟩ <;>
    simp [childRequests, Local, readOK_iff]

private theorem scan_iff [DecidableEq H] (table xs : List (GrammarLabel V H n)) (u : ℕ) :
    (boundsFrom table.length u xs = true ∧ (requestsFrom u xs).all (readOK table) = true) ↔
      ∀ k r, xs[k]? = some r → Local table (u+k) r := by
  induction xs generalizing u with
  | nil => simp [boundsFrom, requestsFrom]
  | cons a xs ih =>
    simp only [boundsFrom, requestsFrom, List.all_append, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hsize, hrest⟩, hread, htail⟩ k r hr
      cases k with
      | zero =>
        have : a = r := Option.some.inj hr
        subst r
        simpa only [Nat.add_zero] using (rowCheck_iff table u a).mp ⟨hsize, hread⟩
      | succ k =>
        have hl := (ih (u+1)).mp ⟨hrest, htail⟩ k r hr
        simpa only [Nat.add_right_comm u 1 k, Nat.add_assoc] using hl
    · intro hall
      have root := (rowCheck_iff table u a).mpr (by simpa using hall 0 a rfl)
      have tail := (ih (u+1)).mpr fun k r hr => by
        simpa only [Nat.add_right_comm u 1 k, Nat.add_assoc] using hall (k+1) r hr
      exact ⟨⟨root.1, tail.1⟩, root.2, tail.2⟩

/-- The executable simultaneous verifier recognizes exactly the valid preorder blocks. -/
theorem check_iff_valid [DecidableEq H] (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) :
    check d h rs = true ↔ Valid d h rs := by
  simp only [check, allRequests, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, readOK_iff,
    Valid]
  have hi := scan_iff rs rs 0
  simp only [Nat.zero_add] at hi
  exact ⟨fun ⟨⟨hlen, hbounds⟩, hroot, hreads⟩ =>
    ⟨hlen, hroot, hi.mp ⟨hbounds, hreads⟩⟩, fun ⟨hlen, hroot, hvalid⟩ =>
    ⟨⟨hlen, (hi.mpr hvalid).1⟩, hroot, (hi.mpr hvalid).2⟩⟩

/-- Every production emits exactly two child addresses, and hence the whole batch has
at most two reads per input record. -/
theorem requestsFrom_length_le (u : ℕ) (rs : List (GrammarLabel V H n)) :
    (requestsFrom u rs).length ≤ 2*rs.length := by
  induction rs generalizing u with
  | nil => simp [requestsFrom]
  | cons r rs ih =>
    have h := ih (u+1)
    rcases r with t | ⟨d, h, b, i, j⟩ <;> simp [requestsFrom, childRequests] <;> omega

/-- The root and all child reads together use at most `1+2r` requests on an `r`-row block. -/
theorem allRequests_length_le (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) :
    (allRequests d h rs).length ≤ 1 + 2*rs.length := by
  have := requestsFrom_length_le 0 rs
  simp only [allRequests, List.length_cons]
  omega

/-- All computed child addresses fit below `4n` when the current row is within a
`2n-1`-row block. This also bounds addresses from malformed guesses prior to lookup. -/
theorem child_address_lt (r : GrammarLabel V H n) {u : ℕ} (hu : u < 2*n-1)
    {q : ChildRequest H} (hq : q ∈ childRequests u r) : q.address < 4*n := by
  rcases r with t | ⟨d, h, b, i, j⟩
  · simp [childRequests] at hq
  · simp only [childRequests, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp <;> have := d.isLt <;> have := b.isLt <;> omega

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRecordBits
section
/-! # Bit encodings of preorder records, with canonical fixed-width padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two single-bit fields and the bit positions of the six word fields. -/
abbrev BitSlot (w : ℕ) := Bool ⊕ (Fin 6 × Fin w)

/-- The parse verifier guesses this many bits per node. -/
theorem card_bitSlot (w : ℕ) : Fintype.card (BitSlot w) = 2+6*w := by simp [BitSlot]

/-- Read the unsigned fields in their fixed physical order. -/
def Fields.word (a : Fields) : Fin 6 → ℕ := ![a.parent, a.layer, a.split, a.left, a.right, a.pos]

/-- All indexed numerical fields of a canonical record fit the common word. -/
theorem word_lt {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin 6) :
    (pack t).word i < 2 ^ recordWidth m g n := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := fields_fit t
  fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf

/-- All bits of the canonical representation, least significant word bit first. -/
def packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    BitSlot (recordWidth m g n) → Bool
  | .inl false => (pack t).binary
  | .inl true => (pack t).bit
  | .inr (i,j) => RAMSerialization.wordBits _ ⟨(pack t).word i, word_lt t i⟩ j

/-- Decode each fixed-width unsigned word from its bit positions. -/
def fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) : Fields :=
  let val := fun i => ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val
  ⟨bs (.inl false), val 0, val 1, val 2, val 3, val 4, val 5, bs (.inl true)⟩

/-- Parsing the words of a canonical bit assignment recovers all of its fields. -/
theorem fieldsOfBits_packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    fieldsOfBits (packBits t) = pack t := by
  simp only [fieldsOfBits, packBits, Equiv.symm_apply_apply]
  rfl

/-- Reading an indexed numerical field recovers its word value. -/
theorem word_fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) (i : Fin 6) :
    (fieldsOfBits bs).word i =
      ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val := by
  fin_cases i <;> rfl

/-- A guessed bit assignment is accepted as the given label precisely when it equals
that label's one canonical encoding. Thus guessing the padding adds no multiplicity. -/
theorem unpack_bits_iff {m g n : ℕ} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    {bs : BitSlot (recordWidth m g n) → Bool} :
    unpack m g n (fieldsOfBits bs) = some t ↔ bs = packBits t := by
  rw [unpack_eq_some_iff]
  constructor
  · intro h
    funext s
    rcases s with tag | ⟨i,j⟩
    · cases tag with
      | false => exact congrArg Fields.binary h
      | true => exact congrArg Fields.bit h
    · have e : (RAMSerialization.wordBits _).symm (fun j => bs (.inr (i,j))) =
          (⟨(pack t).word i, word_lt t i⟩ : Fin (2^recordWidth m g n)) :=
        Fin.ext ((word_fieldsOfBits bs i).symm.trans (congrArg (fun a : Fields => a.word i) h))
      exact ((congrFun ((RAMSerialization.wordBits _).apply_symm_apply
        (fun j => bs (.inr (i,j)))) j).symm).trans (congrFun (congrArg (RAMSerialization.wordBits _) e) j)
  · rintro rfl
    exact fieldsOfBits_packBits t

/-- Distinct table labels have distinct fixed-width bit patterns. -/
theorem packBits_injective {m g n : ℕ} : Function.Injective (packBits (m := m) (g := g) (n := n)) := by
  intro a b he
  have ha := (unpack_bits_iff (t := a) (bs := packBits a)).mpr rfl
  have hb := (unpack_bits_iff (t := b) (bs := packBits a)).mpr he
  exact Option.some.inj (ha.symm.trans hb)

end ParseRecords

end BorderVNP
end Computability
end OAI
end
