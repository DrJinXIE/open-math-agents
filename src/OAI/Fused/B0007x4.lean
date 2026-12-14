-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.UniversalMachine
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import OAI.Computability.VPVNP.RAMTape
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- SOURCE OAI.Computability.VPVNP.VerifierMachineRowCount
section
/-!
# Counting literal machine rows

Each instruction chooses a target state and four ternary fields. A transition
row contains zero, one, or two ordered instructions, and a repeated instruction
in a two-branch row is allowed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

private def instructionEquiv (extra : ℕ) :
    Instruction extra ≃ Fin (extra + 2) × Fin 3 × Fin 3 × Fin 3 × Fin 3 where
  toFun a := (a.target, a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove)
  invFun := fun (q, x, u, y, v) => ⟨q, x, u, y, v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (extra : ℕ) : Fintype (Instruction extra) :=
  Fintype.ofEquiv _ (instructionEquiv extra).symm

@[simp] theorem card_instruction (extra : ℕ) :
    Fintype.card (Instruction extra) = (extra + 2) * 81 := by
  rw [Fintype.card_congr (instructionEquiv extra)]
  simp

private def branchesEquiv (extra : ℕ) :
    Branches extra ≃ Unit ⊕ Instruction extra ⊕ Instruction extra × Instruction extra where
  toFun
    | .stop => .inl ()
    | .one a => .inr (.inl a)
    | .two a b => .inr (.inr (a, b))
  invFun
    | .inl () => .stop
    | .inr (.inl a) => .one a
    | .inr (.inr (a, b)) => .two a b
  left_inv b := by cases b <;> rfl
  right_inv b := by rcases b with ⟨⟩ | a | ⟨a, c⟩ <;> rfl

instance (extra : ℕ) : Fintype (Branches extra) :=
  Fintype.ofEquiv _ (branchesEquiv extra).symm

@[simp] theorem card_branches (extra : ℕ) :
    Fintype.card (Branches extra) = 1 + (extra + 2) * 81 + ((extra + 2) * 81) ^ 2 := by
  rw [Fintype.card_congr (branchesEquiv extra)]
  simp [pow_two, Nat.add_assoc]

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.QueryTape
section
/-!
# Scanning the input tape of the universal coefficient machine

Moving the head preserves the input. After scanning the program prefix, the cell
at offset `i` contains the symbol encoding the `i`th payload bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryTape

open Turing

/-- Input tape with its head at cell `pos`, counting from the first input bit. -/
def atPosition (input : List Bool) (pos : ℕ) : Tape (Fin 3) :=
  (Tape.move Dir.right)^[pos] (Tape.mk₁ (input.map fun b => if b then 2 else 1))

theorem atPosition_zero (input : List Bool) :
    atPosition input 0 = Tape.mk₁ (input.map fun b => if b then 2 else 1) := rfl

theorem move_right_atPosition (input : List Bool) (pos : ℕ) :
    (atPosition input pos).move .right = atPosition input (pos + 1) :=
  (Function.iterate_succ_apply' _ _ _).symm

theorem move_left_atPosition_succ (input : List Bool) (pos : ℕ) :
    (atPosition input (pos + 1)).move .left = atPosition input pos := by
  rw [← move_right_atPosition, Tape.move_right_left]

private theorem head_atPosition (input : List Bool) (pos : ℕ) :
    (atPosition input pos).head = (input.map fun b => if b then 2 else 1).getI pos := by
  simp only [atPosition, Tape.move_right_n_head, Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat,
    ListBlank.nth_mk]

theorem head_atPosition_of_lt (input : List Bool) (pos : ℕ) (hp : pos < input.length) :
    (atPosition input pos).head = if input[pos] then 2 else 1 := by
  rw [head_atPosition, List.getI_eq_getElem _ (by simpa using hp), List.getElem_map]

theorem head_atPosition_length (input : List Bool) :
    (atPosition input input.length).head = 0 := by
  rw [head_atPosition, List.getI_eq_default _ (by simp)]
  rfl

theorem head_atPosition_suffix {k : ℕ} (pre : List Bool) (x : Fin k → Bool) (i : Fin k) :
    (atPosition (pre ++ List.ofFn x) (pre.length + i.val)).head = if x i then 2 else 1 := by
  rw [head_atPosition_of_lt _ _ (by simp),
    List.getElem_append_right (by omega)]
  simp

end QueryTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.QueryClock
section
/-!
# Clock and length bounds for compiled payload queries

Each query can scan the full input and then move at most the length of the
payload to reach the addressed bit. The literal table contributes enough
prefix bits for a cubic bound on the total number of steps.
-/

namespace OAI
namespace Computability
namespace VPVNP

open UniversalMachine

/-- The unary state-count header alone has one bit for each running state. -/
theorem queryPrefix_lower {p : Program} {t : ℕ} (ht : t + 1 ≤ p.extra) :
    t + 2 ≤ (programPrefix p).length := by
  have hpos : p.extra ≠ 0 := by omega
  have htable : p.extra ≤ (tableBits p).length := by
    simp [tableBits, hpos, unary]
    omega
  simp [programPrefix, unary]
  omega

/-- The fixed clock of §1.1 allows a full scan and a payload traversal for
each query, plus the halting instruction. -/
theorem querySteps_le_clock {t k ℓ n : ℕ} (hn : n = ℓ + k) (ht : t + 2 ≤ ℓ) :
    t * (n + k + 1) + 1 ≤ n ^ clockExponent := by
  have hn2 : 2 ≤ n := by omega
  calc
    t * (n + k + 1) + 1 ≤ (t + 1) * (n + k + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ n * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn2)
    _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ n ^ clockExponent := Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ clockExponent)

/-- A quadratic table encoding preserves polynomial bounds on the number of
queries, the number of query-program states, and the payload length. -/
theorem queryInputLength_le {t q k ℓ A B : ℕ}
    (hprefix : ℓ ≤ A * ((t + 1) * q * (k + 1) + 1) ^ 2)
    (ht : t + 1 ≤ B) (hq : q ≤ B) (hk : k + 1 ≤ B) :
    ℓ + k ≤ (4 * A + 1) * B ^ 6 := by
  have hpos : 0 < B := by omega
  have hcontrols : (t + 1) * q * (k + 1) ≤ B ^ 3 := by
    simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul ht hq) hk
  have hplus : (t + 1) * q * (k + 1) + 1 ≤ 2 * B ^ 3 := by
    have := Nat.pow_pos hpos (n := 3)
    omega
  have hsq := Nat.pow_le_pow_left hplus 2
  have hk6 : k ≤ B ^ 6 := calc
    k ≤ B ^ 1 := by simpa using (show k ≤ B by omega)
    _ ≤ B ^ 6 := Nat.pow_le_pow_right hpos (by decide)
  calc
    ℓ + k ≤ A * (2 * B ^ 3) ^ 2 + B ^ 6 :=
      Nat.add_le_add (hprefix.trans (Nat.mul_le_mul_left _ hsq)) hk6
    _ = (4 * A + 1) * B ^ 6 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm A]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ProgramLength
section
/-!
# Length of a literal coefficient-machine program

There are nine table rows per running state, each with at most two transition
records. A unary target takes at most one bit per state including the halting
states. This gives a quadratic bound for the self-delimiting program prefix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

private theorem unary_length (k : ℕ) : (unary k).length = k + 1 := by simp [unary]

private theorem instructionBits_length_le {extra : ℕ} (a : Instruction extra) :
    ((instructionFields a).flatMap unary).length ≤ extra + 14 := by
  simp only [instructionFields, List.flatMap_cons, List.flatMap_nil, List.length_append,
    unary_length, List.length_nil]
  have := a.target.isLt
  have := a.firstSymbol.isLt
  have := a.secondSymbol.isLt
  have := a.firstMove.isLt
  have := a.secondMove.isLt
  omega

private theorem branchBits_length_le {extra : ℕ} (b : Branches extra) :
    ((branchFields b).flatMap unary).length ≤ 2 * extra + 31 := by
  cases b with
  | stop => simp [branchFields, unary_length]
  | one a =>
    simp only [branchFields, List.flatMap_cons, List.length_append, unary_length]
    have := instructionBits_length_le a
    omega
  | two a b =>
    simp only [branchFields, List.flatMap_cons, List.flatMap_append, List.length_append,
      unary_length]
    have := instructionBits_length_le a
    have := instructionBits_length_le b
    omega

private theorem rowsBits_length_le {extra : ℕ} (rows : List (Branches extra)) :
    ((rows.flatMap branchFields).flatMap unary).length ≤ rows.length * (2 * extra + 31) := by
  induction rows with
  | nil => simp
  | cons b rows ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (branchBits_length_le b) ih).trans_eq (Nat.add_comm ..)

/-- Including its unary length header, a literal table has polynomial size in its state count. -/
theorem programPrefix_length_le (p : Program) :
    (programPrefix p).length ≤ 1000 * (p.extra + 1) ^ 2 := by
  have hrows := rowsBits_length_le p.rows
  rw [p.rows_length] at hrows
  simp only [programPrefix, List.length_append, unary_length, tableBits]
  split
  · simp_all
  · simp only [List.flatMap_cons, List.length_append, unary_length]
    have hsub : p.extra - 1 + 1 = p.extra := by omega
    rw [hsub]
    nlinarith [Nat.zero_le (p.extra ^ 2)]

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStacks
section
/-!
# Elementary bit-stack instructions

A stack step changes at most one bit. All unbounded data belong to the stacks.
The named control can inspect a popped bit, including the empty-stack case.
Binary choices preserve their two branch slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- One finite-control instruction acting on a named stack bank. -/
inductive StackOp (K Q : Type*) where
  | push (k : K) (b : Bool) (next : Q)
  | pop (k : K) (next : Option Bool → Q)
  | goto (next : Q)
  | choose (low high : Q)
  | halt (accept : Bool)

/-- Instruction table for the bit-stack machine. -/
abbrev StackCode (K Q : Type*) := Q → StackOp K Q
/-- A bit list for each named stack, with its top at the head. -/
abbrev Stacks (K : Type*) := K → List Bool

variable {K Q : Type*} [DecidableEq K]

/-- A single deterministic, continuing instruction. The stored pop
continuation branches on its actual symbol. -/
inductive StackStep (code : StackCode K Q) : Q → Stacks K → Q → Stacks K → Prop
  | push {q s k b q'} (h : code q = .push k b q') :
      StackStep code q s q' (Function.update s k (b :: s k))
  | pop {q s k f} (h : code q = .pop k f) :
      StackStep code q s (f (s k).head?) (Function.update s k (s k).tail)
  | goto {q s q'} (h : code q = .goto q') : StackStep code q s q' s

/-- A deterministic sequence of exactly the given number of stack instructions. -/
inductive StackRuns (code : StackCode K Q) : ℕ → Q → Stacks K → Q → Stacks K → Prop
  | nil (q s) : StackRuns code 0 q s q s
  | cons {q s q' s' t u n} :
      StackStep code q s q' s' → StackRuns code n q' s' t u →
      StackRuns code (n + 1) q s t u

theorem StackRuns.trans {code : StackCode K Q} {a b q s q' s' t u}
    (h₁ : StackRuns code a q s q' s') (h₂ : StackRuns code b q' s' t u) :
    StackRuns code (a + b) q s t u := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => simpa [Nat.succ_add] using StackRuns.cons hs (ih h₂)

/-- Accepting leaf multiplicity up to a stack instruction bound. -/
def stackPaths (code : StackCode K Q) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | n + 1, q, s =>
    match code q with
    | .push k b q' => stackPaths code n q' (Function.update s k (b :: s k))
    | .pop k f => stackPaths code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => stackPaths code n q' s
    | .choose low high => stackPaths code n low s + stackPaths code n high s
    | .halt b => b.toNat

theorem StackRuns.paths {code : StackCode K Q} {n q s t u}
    (h : StackRuns code n q s t u) (fuel : ℕ) :
    stackPaths code (fuel + n) q s = stackPaths code fuel t u := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [stackPaths]

/-- Every branch halts within the stated number of elementary instructions. -/
def StopsWithin (code : StackCode K Q) : ℕ → Q → Stacks K → Prop
  | 0, _, _ => False
  | n + 1, q, s =>
    match code q with
    | .push k b q' => StopsWithin code n q' (Function.update s k (b :: s k))
    | .pop k f => StopsWithin code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => StopsWithin code n q' s
    | .choose low high => StopsWithin code n low s ∧ StopsWithin code n high s
    | .halt _ => True

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRun
section
/-!
# Deterministic routines inside a branching tape program

A run contains only one-record rows. Executing it consumes its recorded number
of transitions and preserves the multiplicity of all continuations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine Turing

variable {Q : Type*}

/-- An exact finite run of deterministic two-tape commands between named configurations. -/
inductive Runs (code : Control Q) :
    ℕ → Q → Tape Symbol → Tape Symbol → Q → Tape Symbol → Tape Symbol → Prop
  | nil (q t u) : Runs code 0 q t u q t u
  | cons {q t u q' a d b e n r x y}
      (h : code q t.head u.head = .one (.next q' a d b e))
      (tail : Runs code n q' (updateTape t a d) (updateTape u b e) r x y) :
      Runs code (n+1) q t u r x y

theorem Runs.single {code : Control Q} {q t u q' a d b e}
    (h : code q t.head u.head = .one (.next q' a d b e)) :
    Runs code 1 q t u q' (updateTape t a d) (updateTape u b e) :=
  .cons h (.nil ..)

theorem Runs.trans {code : Control Q} {a b q t u q' x y r x' y'}
    (h : Runs code a q t u q' x y) (g : Runs code b q' x y r x' y') :
    Runs code (a+b) q t u r x' y' := by
  induction h with
  | nil => simpa using g
  | cons hs _ ih => simpa [Nat.succ_add] using Runs.cons hs (ih g)

theorem Runs.count [Fintype Q] {code : Control Q} {n q t u q' x y}
    (h : Runs code n q t u q' x y) (start : Q) (fuel : ℕ) :
    RAMTape.count start code (fuel+n) q t u = RAMTape.count start code fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [Nat.add_succ, paths_step, hs]; exact ih

/-- A two-way tape specified by the cells to the left and at or to the right of the head. -/
abbrev cells := Tape.mk₂ (Γ := Symbol)

@[simp] theorem cells_head (l : List Symbol) (x : Symbol) (r : List Symbol) :
    (cells l (x :: r)).head = x := rfl

@[simp] theorem cells_head_nil (l : List Symbol) : (cells l []).head = 0 := rfl

@[simp] theorem update_stay (t : Tape Symbol) : updateTape t t.head 0 = t := Tape.write_self t

theorem update_right (l r : List Symbol) (x y : Symbol) :
    updateTape (cells l (x :: r)) y 2 = cells (y :: l) r := rfl

theorem update_left (l r : List Symbol) (x z y : Symbol) :
    updateTape (cells (z :: l) (x :: r)) y 1 = cells l (z :: y :: r) := rfl

theorem cells_nil_cons_blank (l r : List Symbol) :
    cells l (r ++ [0]) = cells l r := by
  have he : ListBlank.mk (r ++ [(0 : Symbol)]) = ListBlank.mk r :=
    Quotient.sound (Or.inr ⟨1, rfl⟩)
  exact congrArg (Tape.mk' (ListBlank.mk l)) he

/-- The head points to the stack top and every cell on its left is blank. -/
abbrev tapeList (s : List Symbol) := cells [] s

theorem cells_blank_left (s : List Symbol) : cells [0] s = tapeList s :=
  congrArg (fun l => Tape.mk' l (ListBlank.mk s))
    (show ListBlank.mk [(0 : Symbol)] = ListBlank.mk [] from Quotient.sound (Or.inr ⟨1, rfl⟩))

@[simp] theorem pop_cell (a : Symbol) (s : List Symbol) :
    updateTape (tapeList (a :: s)) 0 2 = tapeList s := cells_blank_left s

theorem left_for_push (s : List Symbol) :
    updateTape (tapeList s) (tapeList s).head 1 = tapeList (0 :: s) := by
  change ((tapeList s).write (tapeList s).head).move .left = _
  rw [Tape.write_self]
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk s)).move .left = _
  rw [Tape.move_left_mk']
  rfl

@[simp] theorem replace_top (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 0 = tapeList (a :: s) := rfl

@[simp] theorem write_left (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 1 = tapeList (0 :: a :: s) := rfl

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackLift
section
/-!
# Installing a stack routine in a larger machine

Stack labels may be renamed into any disjoint set of ports. Control labels
may name states of the caller. Deterministic executions can be installed even
when a terminal state of the subroutine is used as a continuation by the caller.
Only the installed stacks can change during such an execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

/-- Relabel the stack and control references of an instruction, preserving its operation and
its halt verdict. -/
@[simp] def StackOp.rename (ports : K → L) (labels : Q → R) : StackOp K Q → StackOp L R
  | .push k b q => .push (ports k) b (labels q)
  | .pop k f => .pop (ports k) (labels ∘ f)
  | .goto q => .goto (labels q)
  | .choose a b => .choose (labels a) (labels b)
  | .halt b => .halt b

/-- A source `halt` can be a return boundary for the linked machine. -/
@[simp] def StackOp.returns : StackOp K Q → Bool
  | .halt _ => true
  | _ => false

/-- Replace the stacks at installed ports and retain the ambient values at all
other labels. The injection hypothesis is used in the restriction theorems. -/
noncomputable def installStacks (ports : K → L) (base : Stacks L) (small : Stacks K) : Stacks L :=
  fun l => open Classical in if h : ∃ k, ports k = l then small h.choose else base l

@[simp] theorem installStacks_at {ports : K → L} (hp : Function.Injective ports)
    (base : Stacks L) (small : Stacks K) (k : K) :
    installStacks ports base small (ports k) = small k := by
  unfold installStacks
  split
  · rename_i h
    rw [hp h.choose_spec]
  · rename_i h
    exact (h ⟨k, rfl⟩).elim

theorem installStacks_outside {ports : K → L} (base : Stacks L) (small : Stacks K) {l : L}
    (hl : ∀ k, ports k ≠ l) : installStacks ports base small l = base l := by
  simp [installStacks, not_exists.mpr hl]

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

theorem installStacks_update [DecidableEq K] [DecidableEq L] {ports : K → L}
    (hp : Function.Injective ports) (base : Stacks L) (small : Stacks K) (k : K) (v : List Bool) :
    Function.update (installStacks ports base small) (ports k) v =
      installStacks ports base (Function.update small k v) := by
  funext l
  by_cases hm : ∃ j, ports j = l
  · obtain ⟨j, rfl⟩ := hm
    by_cases hj : j = k
    · subst j
      simp [installStacks_at hp]
    · simp [Function.update_of_ne (fun h => hj (hp h)), Function.update_of_ne hj, installStacks_at hp]
  · have hl := not_exists.mp hm
    rw [Function.update_of_ne (Ne.symm (hl k)), installStacks_outside _ _ hl,
      installStacks_outside _ _ hl]

variable [DecidableEq K] [DecidableEq L]

/-- Lift one deterministic source instruction with exactly the same cost. -/
theorem StackStep.lift {src : StackCode K Q} {target : StackCode L R} {q s q' s'}
    (run : StackStep src q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackStep target (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  cases run with
  | push h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [installStacks_at hp, installStacks_update hp] using
      (StackStep.push (s := installStacks ports base s) he)
  | pop h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [Function.comp_apply, installStacks_at hp, installStacks_update hp] using
      (StackStep.pop (s := installStacks ports base s) he)
  | goto h => exact .goto ((hc _ (by simp [h])).trans (by simp [h]))

/-- Linking preserves each step and each ambient stack outside the routine.
No control equality is required at the final state if it returns. -/
theorem StackRuns.lift {src : StackCode K Q} {target : StackCode L R} {n q s q' s'}
    (run : StackRuns src n q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackRuns target n (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  induction run with
  | nil => exact .nil ..
  | cons hs _ ih => exact .cons (hs.lift ports hp labels base hc) ih

/-- If all rows, including halts and choices, are renamed, the bounded path
counts agree on every installed stack. Control names need only agree on the
states used by the source. -/
theorem stackPaths_lift {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (n : ℕ) (q : Q) (s : Stacks K) :
    stackPaths target n (labels q) (installStacks ports base s) = stackPaths src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [stackPaths, hc, stackPaths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackControl
section
/-!
# Two physical tapes for a fixed finite bank of bit stacks

The first tape lists the stacks in order, each terminated by a blank.
To reach stack `i`, move the preceding symbols onto the second tape. Each
saved symbol gets a nonblank tag, so a stored delimiter is distinguishable
from the empty scratch tape. A push or pop takes place at the exposed top.
Then restore the saved prefix, clearing every scratch cell as it is consumed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

/-- Control states used to scan to one stack and restore the packed tape. -/
inductive Phase (k : ℕ) (Q : Type*) where
  | ready (q : Q)
  | seek (q : Q) (remaining : Fin (k+1))
  | stash (q : Q) (remaining : Fin (k+1)) (value : Symbol)
  | tag (q : Q) (remaining : Fin (k+1))
  | pushing (q : Q) (bit : Bool)
  | restore (q : Q)
  | value (q : Q)
  | write (q : Q) (value : Symbol)
  deriving Fintype

/-- Encode a Boolean by one of the two nonblank tape symbols. -/
def bit (b : Bool) : Symbol := if b then 2 else 1

variable {k : ℕ} {Q : Type*}

/-- Number of further stack separators to cross after reading this symbol. -/
def remaining (i : Fin (k+1)) (x : Symbol) : Fin (k+1) :=
  if x = 0 then ⟨i.val-1, by omega⟩ else i

/-- The physical two-tape instructions implementing the given stack table. -/
def rows (code : StackCode (Fin k) Q) : Control (Phase k Q)
  | .ready q, x, y =>
    match code q with
    | .push i .. | .pop i .. => .one (.next (.seek q i.castSucc) x 0 y 0)
    | .goto q' => .one (.next (.ready q') x 0 y 0)
    | .choose low high => .two (.next (.ready low) x 0 y 0) (.next (.ready high) x 0 y 0)
    | .halt b => .one (.halt b)
  | .seek q i, x, y =>
    if i.val = 0 then match code q with
      | .push _ b q' => .one (.next (.pushing q' b) x 1 y 0)
      | .pop _ f => if x = 0 then .one (.next (.restore (f none)) x 0 y 0)
        else .one (.next (.restore (f (some (x = 2)))) 0 2 y 0)
      | _ => .stop
    else .one (.next (.stash q (remaining i x) x) 0 2 y 1)
  | .stash q i x, a, _ => .one (.next (.tag q i) a 0 x 1)
  | .tag q i, x, _ => .one (.next (.seek q i) x 0 2 0)
  | .pushing q b, _, y => .one (.next (.restore q) (bit b) 0 y 0)
  | .restore q, x, y => if y = 0 then .one (.next (.ready q) x 0 y 0)
      else .one (.next (.value q) x 0 0 2)
  | .value q, x, y => .one (.next (.write q y) x 1 0 2)
  | .write q x, _, y => .one (.next (.restore q) x 0 y 0)

/-- Store the nearest saved symbol first. -/
def scratch (saved : List Symbol) : List Symbol :=
  saved.flatMap fun x => [2, x]

variable (code : StackCode (Fin k) Q)

theorem restore_run (q : Q) (saved data : List Symbol) :
    Runs (rows code) (3 * saved.length + 1) (.restore q) (tapeList data)
      (tapeList (scratch saved)) (.ready q) (tapeList (saved.reverse ++ data)) (tapeList []) := by
  induction saved generalizing data with
  | nil =>
    change Runs (rows code) 1 (.restore q) (tapeList data) (tapeList []) (.ready q) (tapeList data) (tapeList [])
    apply Runs.cons rfl
    rw [update_stay]
    exact .nil ..
  | cons x xs ih =>
    have h := ih (x :: data)
    simp only [scratch, List.flatMap_cons, List.cons_append, List.nil_append,
      List.reverse_cons, List.append_assoc, List.length_cons, Nat.mul_succ] at *
    rw [show 3 * xs.length + 3 + 1 = ((3 * xs.length + 1 + 1) + 1) + 1 by omega]
    apply Runs.cons rfl
    simp only [update_stay, pop_cell]
    apply Runs.cons rfl
    simp only [left_for_push, pop_cell]
    apply Runs.cons rfl
    simpa only [replace_top, update_stay, cells_head] using h

/-- The byte stream of a block of consecutive stacks. -/
def fields (ss : List (List Bool)) : List Symbol :=
  ss.flatMap fun s => s.map bit ++ [0]

@[simp] theorem fields_cons (s : List Bool) (ss : List (List Bool)) :
    fields (s :: ss) = s.map bit ++ 0 :: fields ss := by simp [fields, List.append_assoc]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersBucket
section
/-!
# Computing a unary bucket size from the rounded binary exponent

The denominator is fixed in the finite control. For each nonempty block of at
most `q` input bits the machine doubles its unary output, using a third stack
temporarily. Every instruction reads or writes a single stack bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputBucket

/-- Stack labels for the logarithm marks, unary bucket, and temporary doubling stack. -/
inductive Port
  | src | out | tmp
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.src, .out, .tmp}, fun p => by cases p <;> simp⟩

/-- States that double the unary bucket once per block and count the remaining skips within a
block of size at most the fixed denominator. -/
inductive State (q : ℕ)
  | init | block | copy | pushFirst | pushSecond | restore | putBack | skip (r : Fin q) | done
  deriving DecidableEq, Fintype

/-- Start with one bucket mark and double its unary value once for every nonempty block of at
most the denominator’s number of input marks. -/
def code (q : ℕ) (hq : 0 < q) : StackCode Port (State q)
  | .init => .push .out true .block
  | .block => .pop .src (fun b => b.elim .done (fun _ => .copy))
  | .copy => .pop .out (fun b => b.elim .restore (fun _ => .pushFirst))
  | .pushFirst => .push .tmp true .pushSecond
  | .pushSecond => .push .tmp true .copy
  | .restore => .pop .tmp (fun b => b.elim (.skip ⟨q - 1, by omega⟩) (fun _ => .putBack))
  | .putBack => .push .out true .restore
  | .skip r => if r.val = 0 then .goto .block else
      .pop .src (fun b => b.elim .block (fun _ => .skip ⟨r.val - 1, by have := r.isLt; omega⟩))
  | .done => .halt true

/-- Represent the input, output, and scratch tallies of the bucket routine as stacks of true
bits. -/
def store (src out tmp : ℕ) : Stacks Port
  | .src => List.replicate src true
  | .out => List.replicate out true
  | .tmp => List.replicate tmp true

private theorem set_store (src out tmp v : ℕ) (k : Port) :
    Function.update (store src out tmp) k (List.replicate v true) = match k with
      | .src => store v out tmp
      | .out => store src v tmp
      | .tmp => store src out v := by
  cases k <;> funext j <;> cases j <;> simp [store]

variable {q : ℕ} (hq : 0 < q)

private theorem pop_src_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .src f) :
    StackStep (code q hq) s (store (n + 1) a t) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store (n + 1) a t) h

private theorem pop_src_zero {a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .src f) :
    StackStep (code q hq) s (store 0 a t) (f none) (store 0 a t) := by
  have he := StackStep.pop (s := store 0 a t) h
  change StackStep _ _ _ (f none) (Function.update (store 0 a t) .src (List.replicate 0 true)) at he
  simpa only [set_store] using he

private theorem pop_out_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .out f) :
    StackStep (code q hq) s (store n (a + 1) t) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store n (a + 1) t) h

private theorem pop_tmp_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .tmp f) :
    StackStep (code q hq) s (store n a (t + 1)) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store n a (t + 1)) h

private theorem push_tmp {n a t : ℕ} {s s' : State q} (h : code q hq s = .push .tmp true s') :
    StackStep (code q hq) s (store n a t) s' (store n a (t + 1)) := by
  have he := StackStep.push (s := store n a t) h
  change StackStep _ _ _ _ (Function.update (store n a t) .tmp (List.replicate (t+1) true)) at he
  simpa only [set_store] using he

private theorem push_out {n a t : ℕ} {s s' : State q} (h : code q hq s = .push .out true s') :
    StackStep (code q hq) s (store n a t) s' (store n (a + 1) t) := by
  have he := StackStep.push (s := store n a t) h
  change StackStep _ _ _ _ (Function.update (store n a t) .out (List.replicate (a+1) true)) at he
  simpa only [set_store] using he

private theorem copy_run (n a t : ℕ) :
    StackRuns (code q hq) (3*a+1) .copy (store n a t) .restore (store n 0 (t+2*a)) := by
  induction a generalizing t with
  | zero =>
    have he := StackStep.pop (s := store n 0 t) (show code q hq .copy = .pop .out _ from rfl)
    change StackStep (code q hq) _ _ .restore (Function.update (store n 0 t) .out (List.replicate 0 true)) at he
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, set_store] using
      StackRuns.cons he (StackRuns.nil _ _)
  | succ a ih =>
    have h := StackRuns.cons (pop_out_succ hq (show code q hq .copy = .pop .out _ from rfl))
      (StackRuns.cons (push_tmp hq (show code q hq .pushFirst = .push .tmp true _ from rfl))
      (StackRuns.cons (push_tmp hq (show code q hq .pushSecond = .push .tmp true _ from rfl))
      (ih (t + 1 + 1))))
    convert h using 1
    congr 1
    omega

private theorem restore_run (n a t : ℕ) :
    StackRuns (code q hq) (2*t+1) .restore (store n a t) (.skip ⟨q-1, by omega⟩) (store n (a+t) 0) := by
  induction t generalizing a with
  | zero =>
    have he := StackStep.pop (s := store n a 0) (show code q hq .restore = .pop .tmp _ from rfl)
    change StackStep (code q hq) _ _ (.skip ⟨q-1, by omega⟩)
      (Function.update (store n a 0) .tmp (List.replicate 0 true)) at he
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, set_store] using
      StackRuns.cons he (StackRuns.nil _ _)
  | succ t ih =>
    have h := StackRuns.cons (pop_tmp_succ hq (show code q hq .restore = .pop .tmp _ from rfl))
      (StackRuns.cons (push_out hq (show code q hq .putBack = .push .out true _ from rfl)) (ih (a+1)))
    convert h using 1
    congr 1
    omega

private theorem skip_run (r : Fin q) (n a : ℕ) : ∃ u ≤ r.val + 1,
    StackRuns (code q hq) u (.skip r) (store n a 0) .block (store (n-r.val) a 0) := by
  obtain ⟨r,hr⟩ := r
  induction r generalizing n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    exact .cons (.goto (by simp [code])) (.nil ..)
  | succ r ih =>
    have hc : code q hq (.skip ⟨r+1,hr⟩) = .pop .src
        (fun b => b.elim .block (fun _ => .skip ⟨r, by omega⟩)) := by simp [code]
    cases n with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.zero_sub]
      exact .cons (pop_src_zero hq hc) (.nil ..)
    | succ n =>
      obtain ⟨u, hu, run⟩ := ih n (by omega)
      refine ⟨u+1, by simp at hu ⊢; omega, ?_⟩
      simpa using StackRuns.cons (pop_src_succ hq hc) run

private def rounds (k q : ℕ) := (k + (q - 1)) / q

private theorem rounds_zero (hq : 0 < q) : rounds 0 q = 0 := by
  simp only [rounds, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

private theorem rounds_succ (hq : 0 < q) (k : ℕ) : rounds (k+1) q = rounds (k - (q-1)) q + 1 := by
  unfold rounds
  by_cases h : q - 1 ≤ k
  · have h₁ : k + 1 + (q - 1) = k + q := by omega
    have h₂ : k - (q - 1) + (q - 1) = k := by omega
    rw [h₁, h₂, Nat.add_div_right _ hq]
  · have h₁ : k + 1 + (q - 1) = k + q := by omega
    have h₂ : k - (q - 1) = 0 := by omega
    rw [h₁, h₂, Nat.zero_add, Nat.add_div_right _ hq, Nat.div_eq_of_lt (by omega : k < q),
      Nat.div_eq_of_lt (by omega : q-1 < q)]

private theorem loop_run (k a : ℕ) : ∃ t ≤ (k+1)*(q+10)*(a * 2^rounds k q+1),
    StackRuns (code q hq) t .block (store k a 0) .done (store 0 (a * 2^rounds k q) 0) := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    cases k with
    | zero =>
      rw [rounds_zero hq, pow_zero, Nat.mul_one]
      refine ⟨1, Nat.succ_le_iff.mpr (by positivity), ?_⟩
      exact .cons (pop_src_zero hq (show code q hq .block = .pop .src _ from rfl)) (.nil ..)
    | succ k =>
      let r := k - (q-1)
      have hr : r < k+1 := by dsimp [r]; omega
      obtain ⟨s, hs, scan⟩ := skip_run hq ⟨q-1, by omega⟩ k (2*a)
      have hfirst := StackRuns.cons (pop_src_succ hq (show code q hq .block = .pop .src _ from rfl))
        (((copy_run hq k a 0).trans (by simpa using restore_run hq k 0 (2*a))).trans scan)
      obtain ⟨t,ht,run⟩ := ih r hr (2*a)
      have he : a*2^rounds (k+1) q = (2*a)*2^rounds r q := by
        rw [rounds_succ hq, pow_succ]; dsimp [r]; ring
      rw [he]
      refine ⟨_, ?_, hfirst.trans run⟩
      have hs' : s ≤ q := by change s ≤ q-1+1 at hs; omega
      let A := (2*a)*2^rounds r q+1
      have ha : a ≤ A := by
        have he' := Nat.mul_le_mul_left (2*a) (Nat.one_le_two_pow (n := rounds r q))
        dsimp [A]
        omega
      have hround : (3*a+1 + (2*(2*a)+1) + s + 1) ≤ (q+10)*A := by
        have h₁ := Nat.mul_le_mul_left 10 ha
        have h₂ := Nat.mul_le_mul_left q (by dsimp [A]; omega : 1 ≤ A)
        rw [Nat.add_mul]
        dsimp [A] at *
        omega
      have hremain : t ≤ (k+1)*(q+10)*A :=
        ht.trans (Nat.mul_le_mul_right A (Nat.mul_le_mul_right (q+10) (by omega)))
      calc
        _ ≤ (q+10)*A + (k+1)*(q+10)*A := Nat.add_le_add hround hremain
        _ = _ := by ring

/-- From initially empty work stacks, compute the unary bucket size and clear the input. -/
theorem bucket_run (q k : ℕ) (hq : 0 < q) :
    ∃ t ≤ (k+1)*(q+10)*(2^((k+(q-1))/q)+1)+1,
      StackRuns (code q hq) t .init (store k 0 0) .done (store 0 (2^((k+(q-1))/q)) 0) := by
  obtain ⟨t, ht, h⟩ := loop_run hq k 1
  simp only [Nat.one_mul, rounds] at ht h
  exact ⟨t+1, Nat.add_le_add_right ht 1,
    .cons (push_out hq (show code q hq .init = .push .out true _ from rfl)) h⟩

end RAMTape.InputBucket

end VPVNP
end Computability
end OAI
end
