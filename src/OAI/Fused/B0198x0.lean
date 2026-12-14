-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0179
import OAI.Fused.B0181
import OAI.Fused.B0137

-- SOURCE OAI.Computability.BorderVNP.TeamLocalClockPC
section
/-!
# Restoring the program counter from a checked successor frame

A live receiver reverses the little-endian PC onto a scratch stack. As it
restores the bits, a finite table accumulates their value in most-significant
order. An out-of-range prefix stays out of range. An accepted halt requires
only the status bit and returns directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClockPC

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {w p k : ℕ}

/-- The machine reads the status, PC and an empty scratch stack. -/
inductive Port where
  | tag | pc | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- A fixed instruction label, a propagated halt or a rejecting bad PC. -/
inductive Outcome (p : ℕ) where
  | live (pc : Fin p) | accepted | reject
  deriving DecidableEq, Fintype

/-- The PC accumulator is a fixed program label or the out-of-range marker. -/
inductive State (p : ℕ) where
  | status | restoreTag (b : Bool) | reverse | save (b : Bool)
  | read (acc : Option (Fin p)) | put (acc : Option (Fin p)) (b : Bool)
  | done (result : Outcome p)
  deriving DecidableEq, Fintype

private def clip (p n : ℕ) : Option (Fin p) :=
  if h : n < p then some ⟨n, h⟩ else none

private def extend (b : Bool) : Option (Fin p) → Option (Fin p)
  | some i => clip p (2 * i.val + b.toNat)
  | none => none

private theorem extend_clip (p n : ℕ) (b : Bool) :
    extend b (clip p n) = clip p (2 * n + b.toNat) := by
  by_cases h : n < p
  · simp [clip, h, extend]
  · have h' : ¬ 2 * n + b.toNat < p := by omega
    simp [clip, h, h', extend]

private def outcome : Option (Fin p) → Outcome p
  | none => .reject
  | some i => .live i

/-- Exact program-label dispatch on the unsigned value of a word. -/
def lookup (p n : ℕ) : Outcome p := outcome (clip p n)

theorem lookup_reject_iff (p n : ℕ) : lookup p n = .reject ↔ p ≤ n := by
  by_cases h : n < p
  · simp [lookup, clip, outcome, h, Nat.not_le.mpr h]
  · simp [lookup, clip, outcome, h, Nat.not_lt.mp h]

/-- This finite table depends on the instruction count and works for every width. -/
def code (p : ℕ) : StackCode Port (State p)
  | .status => .pop .tag (fun b => b.elim (.done .reject) .restoreTag)
  | .restoreTag b => .push .tag b (if b then .done .accepted else .reverse)
  | .reverse => .pop .pc (fun b => b.elim (.read (clip p 0)) .save)
  | .save b => .push .tmp b .reverse
  | .read a => .pop .tmp (fun b => b.elim (.done (outcome a)) (fun bit => .put (extend bit a) bit))
  | .put a b => .push .pc b (.read a)
  | .done .reject => .halt false
  | .done _ => .halt true

private def pcBank (tag pc tmp : List Bool) : Stacks Port
  | .tag => tag
  | .pc => pc
  | .tmp => tmp

private theorem update_stacks (tag pc tmp bits : List Bool) (port : Port) :
    Function.update (pcBank tag pc tmp) port bits = match port with
      | .tag => pcBank bits pc tmp
      | .pc => pcBank tag bits tmp
      | .tmp => pcBank tag pc bits := by
  funext j
  cases port <;> cases j <;> rfl

local macro "pc_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil,
    update_stacks, Option.elim_none, Option.elim_some])

private theorem reverse_run (p : ℕ) (tag pc tmp : List Bool) :
    StackRuns (code p) (2 * pc.length + 1) .reverse (pcBank tag pc tmp)
      (.read (clip p 0)) (pcBank tag [] (pc.reverse ++ tmp)) := by
  induction pc generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    pc_step
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc]
    pc_step
    pc_step
    exact ih (b :: tmp)

private def digit (n : ℕ) (b : Bool) := 2 * n + b.toNat

private theorem fold_digits (xs : List Bool) :
    xs.reverse.foldl digit 0 = TapeWord.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [List.reverse_cons, List.foldl_append, ih, digit, TapeWord.value, Nat.add_comm]

private theorem restore_run (p : ℕ) (tag pc tmp : List Bool) (acc : ℕ) :
    StackRuns (code p) (2 * tmp.length + 1) (.read (clip p acc)) (pcBank tag pc tmp)
      (.done (lookup p (tmp.foldl digit acc))) (pcBank tag (tmp.reverse ++ pc) []) := by
  induction tmp generalizing pc acc with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    pc_step
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.foldl_cons]
    pc_step
    pc_step
    rw [extend_clip]
    exact ih (b :: pc) (digit acc b)

private theorem status_run (p : ℕ) (b : Bool) (tag pc tmp : List Bool) :
    StackRuns (code p) 2 .status (pcBank (b :: tag) pc tmp)
      (if b then .done .accepted else .reverse) (pcBank (b :: tag) pc tmp) := by
  pc_step
  pc_step
  exact .nil ..

private theorem stack_eta (s : Stacks Port) : pcBank (s .tag) (s .pc) (s .tmp) = s := by
  funext i
  cases i <;> rfl

/-- On a live tag, decode any PC bit list and restore all three stacks exactly.
The same running time covers out-of-range PC values and an empty program. -/
theorem live_run (p : ℕ) (s : Stacks Port) (tail : List Bool)
    (tag : s .tag = false :: tail) (scratch : s .tmp = []) :
    StackRuns (code p) (4 * (s .pc).length + 4) .status s
      (.done (lookup p (TapeWord.value (s .pc)))) s := by
  have start := status_run p false tail (s .pc) []
  have scan := reverse_run p (false :: tail) (s .pc) []
  have restore := restore_run p (false :: tail) [] (s .pc).reverse 0
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, fold_digits] at restore
  rw [List.append_nil] at scan
  have he : pcBank (false :: tail) (s .pc) [] = s := by rw [← tag, ← scratch, stack_eta]
  rw [he] at start scan restore
  rw [show 4 * (s .pc).length + 4 =
    (2 + (2 * (s .pc).length + 1)) + (2 * (s .pc).length + 1) by omega]
  exact (start.trans scan).trans restore

/-- Halt propagation preserves the decoded frame without looking up an instruction. -/
theorem halted_run (p : ℕ) (s : Stacks Port) (tail : List Bool) (tag : s .tag = true :: tail) :
    StackRuns (code p) 2 .status s (.done .accepted) s := by
  simpa only [← tag, stack_eta, ite_true] using status_run p true tail (s .pc) (s .tmp)

/-- The names of the three physical stacks in the receiver's decoded bank. -/
def framePorts : Port → Codec.Port k
  | .tag => .tag
  | .pc => .field 0
  | .tmp => .tmp

theorem framePorts_injective : Function.Injective (@framePorts k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The actual live PC occupies field zero of the decoded bank. -/
theorem frame_pc (pc ticks : Word w) (regs : Fin k → Word w) (suffix : List Bool) :
    Codec.bank (.live pc regs ticks) suffix (framePorts .pc) = wordBits pc := rfl

/-- On an incoming live frame, the exact program label is recovered if it fits the program.
The caller can redirect the terminal labels, and its full bank is preserved. -/
theorem frame_live_run {Q : Type} (p : ℕ) (pc ticks : Word w) (regs : Fin k → Word w)
    (suffix : List Bool) (labels : State p → Q) (target : StackCode (Codec.Port k) Q)
    (rows : ∀ q, ((code p) q).returns = false →
      target (labels q) = ((code p) q).rename framePorts labels) :
    let s := Codec.bank (.live pc regs ticks) suffix
    StackRuns target (4 * w + 4) (labels .status) s (labels (.done (lookup p pc.val))) s := by
  let s := Codec.bank (.live pc regs ticks) suffix
  have base := live_run p (s ∘ framePorts) [] rfl rfl
  have h := base.lift framePorts framePorts_injective labels s rows
  have he := installStacks_eq framePorts_injective s (s ∘ framePorts) (fun _ => rfl)
  simpa only [he, Function.comp_apply, s, frame_pc, length_wordBits,
    TapeWord.value_wordBits] using h

/-- A PC packed from any actual label is recovered exactly when the program fits the width. -/
theorem lookup_packed (pc : Fin p) (fits : p ≤ 2 ^ w) :
    lookup p (PublicExprMachine.packed w pc.val).val = .live pc := by
  rw [PublicExprMachine.packed_val (pc.isLt.trans_le fits)]
  simp [lookup, outcome, clip, pc.isLt]

/-- The accepted frame takes the short halt branch on any caller continuation. -/
theorem frame_halted_run {Q : Type} (p : ℕ) (ticks : Word w) (suffix : List Bool)
    (labels : State p → Q) (target : StackCode (Codec.Port k) Q)
    (rows : ∀ q, ((code p) q).returns = false →
      target (labels q) = ((code p) q).rename framePorts labels) :
    let s := Codec.bank (.accepted ticks) suffix
    StackRuns target 2 (labels .status) s (labels (.done .accepted)) s := by
  let s : Stacks (Codec.Port k) := Codec.bank (.accepted ticks) suffix
  have h := (halted_run p (s ∘ framePorts) [] rfl).lift
    framePorts framePorts_injective labels s rows
  simpa only [installStacks_eq framePorts_injective s (s ∘ framePorts) (fun _ => rfl)] using h

end TeamLocalClockPC

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamOpcodeSelect
section
/-! # Selecting a private routine by its live register word

The finite routine table has one label per routine. Its selector scans the
logical word in the named register and rejects indices outside that table. The
input register and both scratch stacks are restored before returning a label.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcodeSelect

open VPVNP BurstRAM RAMTape

variable {r k w a : ℕ}

/-- A word names a routine exactly when its unsigned value is in the fixed library. -/
def select (a n : ℕ) : Option (Fin a) := if h : n < a then some ⟨n,h⟩ else none

/-- The selected routine has exactly the register's unsigned index. -/
@[simp] theorem select_some_iff (a n : ℕ) (j : Fin a) : select a n = some j ↔ n = j.val := by
  by_cases h : n < a
  · simp [select,h,Fin.ext_iff]
  · have ne : n ≠ j.val := fun eq => h (eq ▸ j.isLt)
    simp [select,h,ne]

/-- Indices outside the fixed table always return the rejecting continuation. -/
@[simp] theorem select_none_iff (a n : ℕ) : select a n = none ↔ a ≤ n := by
  by_cases h : n < a <;> simp [select,h,not_le.mpr,not_lt.mp]

private def routine : TeamLocalClockPC.Outcome a → Option (Fin a)
  | .live j => some j
  | .accepted | .reject => none

private theorem routine_lookup (a n : ℕ) : routine (TeamLocalClockPC.lookup a n) = select a n := by
  let clipped := select a n
  change routine (match clipped with | none => .reject | some j => .live j) = clipped
  cases clipped <;> rfl

/-- Selector entry, the finite index decoder, and the possibly missing routine label. -/
inductive State (a : ℕ) where
  | enter
  | scan (q : TeamLocalClockPC.State a)
  | done (j : Option (Fin a))
  deriving Fintype

/-- The temporary live-status bit and reversal scratch use separate ISA work
ports. The decoded word is the opcode's designated live RAM register. -/
def ports (idReg : Fin r) : TeamLocalClockPC.Port → ISA.Port r k
  | .tag => .work 14
  | .pc => .reg idReg
  | .tmp => .work 15

theorem ports_injective (idReg : Fin r) : Function.Injective (ports (k := k) idReg) := by
  intro i j h; cases i <;> cases j <;> simp_all [ports, show (14 : Fin 16) ≠ 15 by decide, show (15 : Fin 16) ≠ 14 by decide]

/-- Push a live-status bit, decode the complete word, then pop just that status
bit before continuing. The library size and register label are fixed in the code. -/
def code (a : ℕ) (idReg : Fin r) : StackCode (ISA.Port r k) (State a)
  | .enter => .push (.work 14) false (.scan .status)
  | .scan (.done out) => .pop (.work 14) (fun _ => .done (routine out))
  | .scan q => (TeamLocalClockPC.code a q).rename (ports idReg) State.scan
  | .done j => .halt j.isSome

/-- The real finite selector takes four stack operations per bit and six fixed
operations. An empty library and a zero-width word obey the same bound. The
original contents of the tag scratch and every architectural port are restored. -/
theorem run (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k)) (idWord : Word w)
    (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = []) :
    StackRuns (code a idReg) (4*w+6) .enter bank (.done (select a idWord.val)) bank := by
  let s := Function.update bank (.work 14) (false :: bank (.work 14))
  have first : StackRuns (code a idReg) 1 .enter bank (.scan .status) s :=
    .cons (.push rfl) (.nil ..)
  have tag : s (ports idReg .tag) = false :: bank (.work 14) := Function.update_self ..
  have ne : (ISA.Port.work 15 : ISA.Port r k) ≠ .work 14 := fun he =>
    (by decide : (15 : Fin 16) ≠ 14) (ISA.Port.work.inj he)
  have tmp : s (ports idReg .tmp) = [] := (Function.update_of_ne ne ..).trans scratch
  have word : s (ports idReg .pc) = wordBits idWord :=
    (Function.update_of_ne (by simp : (ISA.Port.reg idReg : ISA.Port r k) ≠ .work 14) ..).trans register
  have inner := TeamLocalClockPC.live_run a (s ∘ ports idReg) (bank (.work 14)) tag tmp
  have lifted := inner.lift (ports idReg) (ports_injective idReg) State.scan s (target := code a idReg) (by
    intro q h
    cases q with
    | done out => cases out <;> contradiction
    | _ => rfl)
  rw [installStacks_eq (ports_injective idReg) s (s ∘ ports idReg) (fun _ => rfl)] at lifted
  simp only [Function.comp_apply,word,length_wordBits,TapeWord.value_wordBits] at lifted
  let out := TeamLocalClockPC.lookup a idWord.val
  have endStep := StackStep.pop (k := ISA.Port.work 14) (s := s)
    (f := fun _ => State.done (routine out)) (q := State.scan (.done out)) (code := code a idReg) rfl
  have done : Function.update s (.work 14) (s (.work 14)).tail = bank := by
    change Function.update s (.work 14) (s (ports idReg .tag)).tail = bank
    rw [tag,List.tail_cons,Function.update_idem,Function.update_eq_self]
  rw [done] at endStep
  have last : StackRuns (code a idReg) 1 (.scan (.done out)) s (.done (select a idWord.val)) bank := by
    rw [← routine_lookup]
    exact .cons endStep (.nil ..)
  simpa only [show 1+(4*w+4)+1 = 4*w+6 by omega] using (first.trans lifted).trans last

/-- The selector embedded at arbitrary caller labels returns the dynamic routine
identifier on the original ISA bank. The caller chooses the actions for both
an out-of-range index and a valid routine. -/
theorem run_linked {Z : Type} (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k))
    (idWord : Word w) (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = [])
    (target : StackCode (ISA.Port r k) Z) (label : State a → Z)
    (rows : ∀ q, ((code (k := k) a idReg) q).returns = false →
      target (label q) = ((code a idReg) q).rename id label) :
    StackRuns target (4*w+6) (label .enter) bank (label (.done (select a idWord.val))) bank := by
  have h := (run a idReg bank idWord register scratch).lift id Function.injective_id label bank rows
  have eq : installStacks id bank bank = bank := funext (installStacks_at Function.injective_id bank bank)
  simpa only [eq] using h

end TeamOpcodeSelect

end BorderVNP
end Computability
end OAI
end
