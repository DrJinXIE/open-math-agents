-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0072x13
import OAI.Computability.VPVNP.UniversalMachine
import OAI.Fused.B0074x0
import OAI.Fused.B0087
import OAI.Fused.B0080x4

-- SOURCE OAI.Computability.VPVNP.RAMTapeInputPrefix
section
/-!
# Extracting the literal self-delimiting table prefix

A fixed stack control reads one unary length digit at a time. Each digit
supplies one counter marker, authorizing one payload bit after the zero
delimiter. It copies the entire field, including those length digits and
the delimiter, into the prefix stack in its original order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Control for reading the unary prefix length, zero delimiter, and the indicated payload
bits, then restoring the whole prefix in order. -/
inductive PrefixPhase
  | entry | saveDigit | countDigit | delimiter | nextBit | readBit | saveBit (bit : Bool)
  | restore | put (bit : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Length-independent stack instructions for the first field. A missing
delimiter or a truncated table sends control to rejection. -/
def prefixCode : StackCode InputPort PrefixPhase
  | .entry => .pop .input fun b => b.elim .reject fun digit => if digit then .saveDigit else .delimiter
  | .saveDigit => .push .tmp true .countDigit
  | .countDigit => .push .count true .entry
  | .delimiter => .push .tmp false .nextBit
  | .nextBit => .pop .count fun marker => marker.elim .restore fun _ => .readBit
  | .readBit => .pop .input fun b => b.elim .reject .saveBit
  | .saveBit bit => .push .tmp bit .nextBit
  | .restore => .pop .tmp fun b => b.elim .done .put
  | .put bit => .push .prefix bit .restore
  | .done => .halt true
  | .reject => .halt false

private def workStacks (base : Stacks InputPort) (bits tmp count result : List Bool) : Stacks InputPort
  | .input => bits
  | .tmp => tmp
  | .count => count
  | .prefix => result
  | k => base k

private theorem update_input (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .input new =
      workStacks base new tmp count result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_tmp (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .tmp new =
      workStacks base bits new count result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_count (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .count new =
      workStacks base bits tmp new result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_result (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .prefix new =
      workStacks base bits tmp count new := by
  funext i
  cases i <;> simp [workStacks]

local macro "prefix_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true,
    update_input, update_tmp, update_count, update_result])

private theorem digits_runs (base : Stacks InputPort) (n : ℕ) (rest tmp count result : List Bool) :
    StackRuns prefixCode (3*n+2) .entry
      (workStacks base (List.replicate n true ++ false :: rest) tmp count result)
      .nextBit (workStacks base rest (false :: (List.replicate n true ++ tmp))
        (List.replicate n true ++ count) result) := by
  induction n generalizing tmp count with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    prefix_step
    prefix_step
    exact .nil ..
  | succ n ih =>
    rw [show 3*(n+1)+2 = (3*n+2)+1+1+1 by omega]
    rw [List.replicate_succ, List.cons_append]
    prefix_step
    prefix_step
    prefix_step
    have hrep : true :: List.replicate n true = List.replicate n true ++ [true] := by
      rw [← List.replicate_succ, List.replicate_succ']
    simpa only [hrep, List.append_assoc, List.singleton_append] using ih (true :: tmp) (true :: count)

private theorem payload_runs (base : Stacks InputPort) (t rest tmp result : List Bool) :
    StackRuns prefixCode (3*t.length+1) .nextBit
      (workStacks base (t ++ rest) tmp (List.replicate t.length true) result)
      .restore (workStacks base rest (t.reverse ++ tmp) [] result) := by
  induction t generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, List.replicate_zero, Nat.mul_zero,
      Nat.zero_add]
    prefix_step
    exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, List.cons_append, List.replicate_succ, List.reverse_cons,
      List.append_assoc]
    rw [show 3*(t.length+1)+1 = (3*t.length+1)+1+1+1 by omega]
    prefix_step
    prefix_step
    prefix_step
    exact ih (b :: tmp)

private theorem restore_runs (base : Stacks InputPort) (rest tmp result : List Bool) :
    StackRuns prefixCode (2*tmp.length+1) .restore (workStacks base rest tmp [] result)
      .done (workStacks base rest [] [] (tmp.reverse ++ result)) := by
  induction tmp generalizing result with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    prefix_step
    exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show 2*(tmp.length+1)+1 = (2*tmp.length+1)+1+1 by omega]
    prefix_step
    prefix_step
    exact ih (b :: result)

/-- The machine consumes precisely the self-delimiting table prefix. It leaves
the suffix at the input head, restores both scratch stacks and preserves the
values of every other port. The run length depends only on the table length. -/
theorem prefix_runs (s : Stacks InputPort) (t suffix : List Bool)
    (hin : s .input = (UniversalMachine.unary t.length ++ t) ++ suffix)
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = []) :
    StackRuns prefixCode (10*t.length+6) .entry s .done
      (Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t)) := by
  let digits := List.replicate t.length true
  have h₁ := digits_runs s t.length (t ++ suffix) [] [] []
  have h₂ := payload_runs s t suffix (false :: digits) []
  have h₃ := restore_runs s suffix (t.reverse ++ false :: digits) []
  simp only [List.append_nil] at h₁ h₃
  have h := (h₁.trans h₂).trans h₃
  have hs : workStacks s (digits ++ false :: (t ++ suffix)) [] [] [] = s := by
    funext i
    cases i <;> simp [workStacks, hin, ht, hc, hp, UniversalMachine.unary, digits, List.append_assoc]
  have he : workStacks s suffix [] [] (t.reverse ++ false :: digits).reverse =
      Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t) := by
    funext i
    cases i <;> simp [workStacks, ht, hc, UniversalMachine.unary, digits]
  rw [hs, he] at h
  convert h using 1
  simp [digits]
  omega

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputLength
section
/-!
# Reading the complete input length before parsing the site fields

The size stack acquires one unary mark per input bit, including program-prefix
bits and padding. The control saves each popped bit on a temporary stack and
then transfers the bits back, restoring the original input in head-first order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- States of the length pass that saves every input bit, counts it with a unary mark, and
restores the input. -/
inductive LengthPhase where
  | scan
  | save (bit : Bool)
  | mark
  | restore
  | put (bit : Bool)
  | done
  deriving DecidableEq, Fintype

/-- A fixed control, independent of the length and contents of the physical input. -/
def lengthCode : StackCode InputPort LengthPhase
  | .scan => .pop .input (fun b ↦ b.elim .restore .save)
  | .save b => .push .tmp b .mark
  | .mark => .push .size true .scan
  | .restore => .pop .tmp (fun b ↦ b.elim .done .put)
  | .put b => .push .input b .restore
  | .done => .halt true

private def lengthStore (base : Stacks InputPort) (input tmp size : List Bool) : Stacks InputPort
  | .input => input
  | .tmp => tmp
  | .size => size
  | k => base k

private theorem write_input (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .input v = lengthStore s v t n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

private theorem write_tmp (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .tmp v = lengthStore s x v n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

private theorem write_size (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .size v = lengthStore s x t v := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

local macro "length_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons,
    List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])

private theorem scan_length (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (3 * x.length + 1) .scan (lengthStore s x t n) .restore
      (lengthStore s [] (x.reverse ++ t) (List.replicate x.length true ++ n)) := by
  induction x generalizing t n with
  | nil => length_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ']
    length_step
    length_step
    length_step
    exact ih (b :: t) (true :: n)

private theorem restore_input (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (2 * t.length + 1) .restore (lengthStore s x t n) .done
      (lengthStore s (t.reverse ++ x) [] n) := by
  induction t generalizing x with
  | nil => length_step; exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    length_step
    length_step
    exact ih (b :: x)

/-- Exactly five stack instructions per input bit and two end tests. With an
empty size stack the output is the unary input length. Every other stack,
including the complete input, agrees with its value on entry. -/
theorem length_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    StackRuns lengthCode (5 * (s .input).length + 2) .scan s .done
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) := by
  let x := s .input
  let n := List.replicate x.length true ++ s .size
  have hscan := scan_length s x [] (s .size)
  have hrestore := restore_input s [] x.reverse n
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hscan hrestore
  have hstart : lengthStore s x [] (s .size) = s := by
    funext k
    cases k <;> simp [lengthStore, x, ht]
  have hdone : lengthStore s x [] n = Function.update s .size n := by
    funext k
    cases k <;> simp [lengthStore, Function.update, x, ht]
  have h := hscan.trans hrestore
  rw [hstart, hdone, show 3 * x.length + 1 + (2 * x.length + 1) = 5 * x.length + 2 by omega] at h
  exact h

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputRoutines
section
/-! # Callable length and prefix passes of the physical input reader -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

/-- Callable length-measuring pass from scan entry to its successful return. -/
def lengthRoutine := Routine.ofCode lengthCode .scan .done
/-- Callable self-delimiting prefix reader from entry to its successful return. -/
def prefixRoutine := Routine.ofCode prefixCode .entry .done

theorem lengthRoutine_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    lengthRoutine.Runs (5*(s .input).length+2) s
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) :=
  Routine.runs_ofCode (by decide) rfl (length_runs s ht)

theorem prefixRoutine_runs (s : Stacks InputPort) (t suffix : List Bool)
    (hin : s .input = (UniversalMachine.unary t.length ++ t) ++ suffix)
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = []) :
    prefixRoutine.Runs (10*t.length+6) s
      (Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t)) :=
  Routine.runs_ofCode (by decide) rfl (prefix_runs s t suffix hin ht hc hp)

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMMessageBounds
section
/-!
# Word bounds throughout the distributed RAM sort

Every comparator copies one of its two input records. Thus a pointwise
predicate of the input is preserved both by the pre-comparison blocks sent
between sites and by the last records sent on successor links. Applying this
to the canonical record wires proves representability of all these messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*} [LinearOrder α] {h d : ℕ} {P : α → Prop}

private theorem comparatorLayer_preserves (j : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (i : ℕ) : P (comparatorLayer j direction x i) := by
  simp only [comparatorLayer, lower, upper, min_def, max_def]
  split <;> split <;> split <;> exact hx _

private theorem runStrides_preserves (k : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) : ∀ i, P (runStrides k direction x i) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (comparatorLayer_preserves _ _ hx)

theorem runPhases_preserves (a : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i)) :
    ∀ i, P (runPhases a x i) := by
  induction a with
  | zero => exact hx
  | succ a ih => exact runStrides_preserves _ _ ih

private theorem actual_stage_preserves (ss : List (Stage (h + d))) (hn : ss.Nodup)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (f : ∀ s ∈ ss, Sends h d s α)
    (hf : fieldsOfStages ss hn f = actual ss x) :
    ∀ s hs hc v i, P (f s hs hc v i) := by
  induction ss generalizing x with
  | nil => intro s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    have hhead : f s (List.mem_cons_self ..) = fun _ v ↦ block h v.val x :=
      congrArg Prod.fst hf
    let tail := fun (t : Stage (h + d)) (ht : t ∈ ss) ↦ f t (List.mem_cons_of_mem s ht)
    have htail : fieldsOfStages ss (List.nodup_cons.mp hn).2 tail =
        actual ss (comparatorLayer s.stride (phaseDirection s.phase) x) := congrArg Prod.snd hf
    intro t ht hc v i
    rcases List.mem_cons.mp ht with rfl | hm
    · rw [hhead]
      exact hx _
    · exact ih _ (comparatorLayer_preserves _ _ hx) tail htail t hm hc v i

/-- Every physical sort send is a pre-comparison block whose records retain
any pointwise property shared by all input records. -/
theorem actual_sortSends_preserves (h d : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i))
    (l : RAMLayout.Layer d) (v : Fin (2 ^ d)) (i : Fin (2 ^ h)) :
    P ((physicalFieldsEquiv h d α).symm (actual (phases (h+d) (h+d) le_rfl) x) l v i) := by
  let ss := phases (h+d) (h+d) le_rfl
  let sent := (physicalFieldsEquiv h d α).symm (actual ss x)
  let f := fun (s : Stage (h+d)) (_ : s ∈ ss) (hc : h ≤ s.stride) ↦
    sent ((crossStageEquiv h d).symm ⟨s, hc⟩)
  have hf : fieldsOfStages ss (phases_nodup le_rfl) f = actual ss x :=
    (physicalFieldsEquiv h d α).apply_symm_apply _
  let t := crossStageEquiv h d l
  have ht := actual_stage_preserves ss _ hx f hf t.val (mem_fullPhases _) t.property v i
  change P (sent ((crossStageEquiv h d).symm t) v i) at ht
  simpa only [t, Equiv.symm_apply_apply] using ht

end RAMSort

namespace BurstRAM

open RAMMemory RAMSort

variable {w h d e : ℕ}

/-- Every present record in a sorting message or last-record message has address and timestamp
fields representable at the word width. -/
def MemoryMessages.FitsWord (m : MemoryMessages h d w) : Prop :=
  (∀ l v i t, t ∈ (m.sortSends l v i).record → RecordFitsWord t) ∧
    (∀ j t, t ∈ m.lastRecords j → RecordFitsWord t)

theorem recordWires_fitsWord (header : ℕ → Word w) {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e) (hword : 2^d * 2^e < 2^w) :
    ∀ i t, t ∈ (recordWires header d e rs i).record → RecordFitsWord t := by
  let slots := (canonicalRecordBlocks header (2^d) (2^e) rs).flatten
  intro i t ht
  change (slots[i]?).getD none = some t at ht
  by_cases hi : i < slots.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some] at ht
    exact canonicalRecordBlocks_fitsWord header (Nat.two_pow_pos e) hcap hword
      (ht ▸ List.getElem_mem hi)
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at ht

/-- For an execution within the cost cap, every occupied record sent by a
sort stage or a predecessor fits in the three address and timestamp words. -/
theorem actualMemoryMessages_fitsWord (header : ℕ → Word w) {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e) (hword : 2^d * 2^e < 2^w) :
    (actualMemoryMessages (2+e) d (recordWires header d e rs)).FitsWord := by
  let x := recordWires header d e rs
  let P := fun a : OrderedSlot (Word w) ↦ ∀ t ∈ a.record, RecordFitsWord t
  have hx : ∀ i, P (x i) := recordWires_fitsWord header hcap hword
  constructor
  · intro l v i
    exact actual_sortSends_preserves _ _ hx l v i
  · intro j
    exact runPhases_preserves _ hx _

end BurstRAM

end VPVNP
end Computability
end OAI
end
