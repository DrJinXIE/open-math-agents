-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0178x0
import OAI.Fused.B0074x0
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Nat.Bits
import OAI.Fused.B0022
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

-- SOURCE OAI.Computability.BorderVNP.CellBytecode
section
/-! # Elementary private instructions for the cell validator

The instruction stream and all intermediate Boolean values live on stacks. Offsets count
backwards from the most recently produced value. A read scans the stack and restores it.
One guess is one genuine binary branch, even if the bit is never used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

open VPVNP.RAMTape

/-- Instructions for Boolean tests and signed weights inside one cell. -/
inductive Op where
  | literal (bit : Bool)
  | guess
  | read (offset : ℕ)
  | nand
  | guard
  | sign
  deriving DecidableEq

/-- Prefix code for a single instruction. A read offset is unary in the private working copy. -/
def Op.bits : Op → List Bool
  | .literal b => [false, b]
  | .guess => [true, false]
  | .read k => [true, true, false] ++ List.replicate k true ++ [false]
  | .nand => [true, true, true, false]
  | .guard => [true, true, true, true, false]
  | .sign => [true, true, true, true, true]

/-- Three independent bit stacks used by the finite instruction interpreter. -/
inductive Port where
  | stream | values | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Accumulated guard and sign, retained across all instructions. -/
structure Flags where
  /-- All checks up to this point passed. -/
  ok : Bool
  /-- Parity of the selected negative factors. -/
  minus : Bool
  deriving DecidableEq, Fintype

/-- Finite control for prefix decoding, a temporary Boolean, and the two sweeps of a read. -/
inductive Phase where
  | fetch | literal | second | third | fourth | fifth
  | choose | emit (b : Bool) | seek | advance | save (b : Bool)
  | restore (b : Bool) | putBack (value bit : Bool) | pick | replace (b : Bool)
  | nandFirst | nandSecond (b : Bool) | guard | sign | stop | bad
  deriving DecidableEq, Fintype

/-- A complete instruction-boundary control label. -/
abbrev State := Flags × Phase

private def decode (f : Flags) (lo hi : Phase) : Option Bool → State
  | none => (f, .bad)
  | some false => (f, lo)
  | some true => (f, hi)

/-- Fixed signed stack machine. Unused suffixes of a truncated instruction reject. -/
def code : StackCode Port State
  | (f, .fetch) => .pop .stream fun v => v.elim (f,.stop) (fun b => (f, if b then .second else .literal))
  | (f, .literal) => .pop .stream fun v => v.elim (f,.bad) (fun b => (f,.emit b))
  | (f, .second) => .pop .stream (decode f .choose .third)
  | (f, .third) => .pop .stream (decode f .seek .fourth)
  | (f, .fourth) => .pop .stream (decode f .nandFirst .fifth)
  | (f, .fifth) => .pop .stream (decode f .guard .sign)
  | (f, .choose) => .choose (f,.emit false) (f,.emit true)
  | (f, .emit b) => .push .values b (f,.fetch)
  | (f, .seek) => .pop .stream (decode f .pick .advance)
  | (f, .advance) => .pop .values fun v => v.elim (f,.seek) (fun b => (f,.save b))
  | (f, .save b) => .push .scratch b (f,.seek)
  | (f, .pick) => .pop .values fun v => v.elim (f,.restore false) (fun b => (f,.replace b))
  | (f, .replace b) => .push .values b (f,.restore b)
  | (f, .restore b) => .pop .scratch fun v => v.elim (f,.emit b) (fun x => (f,.putBack b x))
  | (f, .putBack b x) => .push .values x (f,.restore b)
  | (f, .nandFirst) => .pop .values fun v => (f, .nandSecond (v.getD false))
  | (f, .nandSecond b) => .pop .values fun v => (f, .emit (!(b && v.getD false)))
  | (f, .guard) => .pop .values fun v => (⟨f.ok && v.getD false, f.minus⟩,.fetch)
  | (f, .sign) => .pop .values fun v => (⟨f.ok, f.minus ^^ v.getD false⟩,.fetch)
  | (f, .stop) => .halt f.ok
  | (_, .bad) => .halt false

/-- Only a successful terminal contributes its accumulated sign. -/
def negative : State → Bool := fun q => q.1.minus

/-- Input stream, persistent Boolean values and scan scratch. -/
def bank (stream values scratch : List Bool) : Stacks Port
  | .stream => stream
  | .values => values
  | .scratch => scratch

@[simp] private theorem setStream (s v a s' : List Bool) :
    Function.update (bank s v a) .stream s' = bank s' v a := by funext i; cases i <;> simp [bank]

@[simp] private theorem setValues (s v a v' : List Bool) :
    Function.update (bank s v a) .values v' = bank s v' a := by funext i; cases i <;> simp [bank]

@[simp] private theorem setScratch (s v a a' : List Bool) :
    Function.update (bank s v a) .scratch a' = bank s v a' := by funext i; cases i <;> simp [bank]

local macro "machine_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
    Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode,
    Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])

private theorem seek_run (f : Flags) (s a : List Bool) (k : ℕ) (v : List Bool) :
    ∃ t ≤ 3*k+1, StackRuns code t (f,.seek) (bank (List.replicate k true ++ false :: s) v a)
      (f,.pick) (bank s (v.drop k) ((v.take k).reverse ++ a)) := by
  induction k generalizing v a with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
    machine_step
    exact .nil ..
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases v with
    | nil =>
      obtain ⟨t, ht, h⟩ := ih a []
      refine ⟨t+1+1, by omega, ?_⟩
      machine_step
      machine_step
      simpa using h
    | cons x v =>
      obtain ⟨t, ht, h⟩ := ih (x::a) v
      refine ⟨t+1+1+1, by omega, ?_⟩
      machine_step
      machine_step
      machine_step
      simpa using h

private theorem restore_run (f : Flags) (s : List Bool) (b : Bool) (a v : List Bool) :
    StackRuns code (2*a.length+1) (f,.restore b) (bank s v a)
      (f,.emit b) (bank s (a.reverse ++ v) []) := by
  induction a generalizing v with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    machine_step
    exact .nil ..
  | cons x a ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*a.length+2+1=(2*a.length+1)+1+1 by omega]
    machine_step
    machine_step
    simpa using ih (x::v)

private theorem pick_run (f : Flags) (s a v : List Bool) :
    ∃ t ≤ 2, StackRuns code t (f,.pick) (bank s v a) (f,.restore (v.head?.getD false)) (bank s v a) := by
  cases v with
  | nil => refine ⟨1, by decide, ?_⟩; machine_step; exact .nil ..
  | cons b v => refine ⟨2, by decide, ?_⟩; machine_step; machine_step; exact .nil ..

/-- A read copies the selected bit and leaves all earlier bits at their original addresses
under the new top. Out-of-range reads copy a zero. -/
theorem read_run (f : Flags) (s v : List Bool) (k : ℕ) :
    ∃ t ≤ 5*k+8, StackRuns code t (f,.fetch) (bank ((Op.read k).bits ++ s) v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by
  obtain ⟨t, ht, h⟩ := seek_run f s [] k v
  rw [List.append_nil] at h
  obtain ⟨u, hu, hp⟩ := pick_run f s (v.take k).reverse (v.drop k)
  have r := restore_run f s ((v.drop k).head?.getD false) (v.take k).reverse (v.drop k)
  rw [List.length_reverse, List.reverse_reverse, List.take_append_drop] at r
  have emit : StackRuns code 1 (f,.emit ((v.drop k).head?.getD false)) (bank s v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by machine_step; exact .nil ..
  have all := (((h.trans hp).trans r).trans emit)
  have hk : (v.take k).length ≤ k := by simp
  refine ⟨t+u+(2*(v.take k).length+1)+1+1+1+1, ?_, ?_⟩
  · exact show t+u+(2*(v.take k).length+1)+1+1+1+1 ≤ 5*k+8 by omega
  simp [Op.bits]
  machine_step
  machine_step
  machine_step
  simpa using all


/-- Stack and flag effect of one private instruction with its choice bit supplied. -/
def Op.effect (f : Flags) (v : List Bool) (choice : Bool) : Op → Flags × List Bool
  | .literal b => (f, b :: v)
  | .guess => (f, choice :: v)
  | .read k => (f, (v.drop k).head?.getD false :: v)
  | .nand => (f, (!(v.head?.getD false && v.tail.head?.getD false)) :: v.tail.tail)
  | .guard => (⟨f.ok && v.head?.getD false, f.minus⟩, v.tail)
  | .sign => (⟨f.ok, f.minus ^^ v.head?.getD false⟩, v.tail)

/-- A uniform branch clock for one instruction at any initial stack contents. -/
def Op.ticks : Op → ℕ
  | .literal _ => 3
  | .guess => 4
  | .read k => 5*k+8
  | .nand => 7
  | .guard | .sign => 6

private theorem deterministic_run (o : Op) (ho : o ≠ .guess) (f : Flags) (s v : List Bool) :
    ∃ t ≤ o.ticks, StackRuns code t (f,.fetch) (bank (o.bits ++ s) v [])
      ((o.effect f v false).1,.fetch) (bank s (o.effect f v false).2 []) := by
  cases o with
  | guess => exact (ho rfl).elim
  | read k => exact read_run f s v k
  | literal b =>
    refine ⟨3, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 3 machine_step
    exact .nil ..
  | nand =>
    refine ⟨7, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 7 machine_step
    exact .nil ..
  | guard | sign =>
    refine ⟨6, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 6 machine_step
    exact .nil ..

private theorem guess_decode (f : Flags) (s v : List Bool) :
    StackRuns code 2 (f,.fetch) (bank (Op.guess.bits ++ s) v []) (f,.choose) (bank s v []) := by
  simp only [Op.bits, List.cons_append, List.nil_append]
  iterate 2 machine_step
  exact .nil ..

/-- Contiguous binary encoding of the whole working instruction stream. -/
def stream (program : List Op) : List Bool := program.flatMap Op.bits

/-- Worst-case branch clock, including the end-of-stream test and terminal instruction. -/
def budget (program : List Op) : ℕ := (program.map Op.ticks).sum + 2

/-- Signed private multiplicity, summing both children only at genuine fresh guesses. -/
def value : List Op → Flags → List Bool → ℤ
  | [], f, _ => TeamTape.haltWeight f.ok f.minus
  | .guess :: ops, f, v => value ops f (false :: v) + value ops f (true :: v)
  | o :: ops, f, v => let (f', v') := o.effect f v false; value ops f' v'

private theorem value_deterministic {o : Op} (h : o ≠ .guess) (ops : List Op)
    (f : Flags) (v : List Bool) :
    value (o :: ops) f v = value ops (o.effect f v false).1 (o.effect f v false).2 := by
  cases o <;> first | rfl | exact (h rfl).elim

/-- On every initial value stack every branch of the actual finite machine stops at this
clock and its signed sum is exactly the instruction-stream semantics. -/
theorem execute (ops : List Op) (f : Flags) (v : List Bool) (t : ℕ) (ht : budget ops ≤ t) :
    StopsWithin code t (f,.fetch) (bank (stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (stream ops) v []) = value ops f v := by
  induction ops generalizing f v t with
  | nil =>
    have h : 2 ≤ t := ht
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2 l]
    simp only [stream, List.flatMap_nil, StopsWithin, code, bank, TeamStack.paths,
      List.head?_nil, Option.elim_none, negative, value, true_and]
  | cons o ops ih =>
    have h : o.ticks + budget ops ≤ t := by simpa [budget, Nat.add_assoc] using ht
    change StopsWithin code t (f,.fetch) (bank (o.bits ++ stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (o.bits ++ stream ops) v []) = _
    by_cases hg : o = .guess
    · subst o
      change 4 + budget ops ≤ t at h
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
      have hb : budget ops ≤ l := by omega
      have hlo := ih f (false::v) l hb
      have hhi := ih f (true::v) l hb
      have hd := guess_decode f (stream ops) v
      rw [show t = (l+1+1)+2 by omega, hd.stopsWithin_iff, TeamGuard.runs_paths hd negative]
      simp only [StopsWithin, code, TeamStack.paths, setValues, bank, value]
      exact ⟨⟨hlo.1, hhi.1⟩, congrArg₂ (·+·) hlo.2 hhi.2⟩
    · obtain ⟨d, hd, run⟩ := deterministic_run o hg f (stream ops) v
      have he : t = t-d+d := by omega
      rw [he, run.stopsWithin_iff, TeamGuard.runs_paths run negative, value_deterministic hg]
      exact ih _ _ _ (by omega)

/-- The physical cost of decoding the bytecode is linear in the length of its private
working stream. The read offset is paid for on each use. -/
theorem budget_le (ops : List Op) : budget ops ≤ 5*(stream ops).length+2 := by
  induction ops with
  | nil => simp [budget, stream]
  | cons o ops ih =>
    have h : o.ticks ≤ 5*o.bits.length := by
      cases o <;> simp [Op.ticks, Op.bits]
      omega
    change (o.ticks + (ops.map Op.ticks).sum) + 2 ≤ 5*(o.bits ++ stream ops).length+2
    rw [List.length_append, Nat.mul_add]
    unfold budget at ih
    omega

end CellMacro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseGenerator
section
/-! # Private bounded-loop generators for sparse cell records

Loop variables are lexical indices, with index zero for the innermost copy or lane.
The generator describes private instructions before their reads are expanded into unary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- An integer expression over constants and enclosing loop counters. -/
inductive NatExpr where
  | lit (n : ℕ)
  | index (depth : ℕ)
  | add (a b : NatExpr)
  | mul (a b : NatExpr)
  | sub (a b : NatExpr)
  deriving DecidableEq

/-- Evaluate a generator address without reading any nondeterministic wire bits. -/
def NatExpr.eval (env : List ℕ) : NatExpr → ℕ
  | .lit n => n
  | .index i => env.getD i 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .sub a b => a.eval env - b.eval env

/-- Instructions in the private generator, with lexical bounds and addresses.
`bit` extracts a bit of an index or a parameter at expansion time. `fixed` emits
one instruction without inspecting the value bank. -/
inductive Stmt where
  | nil
  | fixed (op : Op)
  | read (address : NatExpr)
  | bit (value index : NatExpr)
  | seq (left right : Stmt)
  | loop (bound : NatExpr) (body : Stmt)
  | ifEq (a b : NatExpr) (yes no : Stmt)
  deriving DecidableEq

/-- Privately unfold the loops, emitting the elementary stack instructions in order. -/
def Stmt.expand (s : Stmt) (env : List ℕ) : List Op :=
  match s with
  | .nil => []
  | .fixed op => [op]
  | .read a => [.read (a.eval env)]
  | .bit v i => [.literal ((v.eval env).testBit (i.eval env))]
  | .seq a b => a.expand env ++ b.expand env
  | .loop bound body => (List.range (bound.eval env)).flatMap fun i => body.expand (i :: env)
  | .ifEq a b yes no => if a.eval env = b.eval env then yes.expand env else no.expand env

/-- Concatenate generator fragments without duplicating either branch of an iteration. -/
def sequence (fs : List Stmt) : Stmt := fs.foldr Stmt.seq .nil

/-- Concatenation emits each component's working bytecode consecutively. -/
theorem expand_sequence (fs : List Stmt) (env : List ℕ) :
    (sequence fs).expand env = fs.flatMap (fun s => s.expand env) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sequence, Stmt.expand] at ih ⊢; exact ih

/-- Prefix framing used for natural-number fields in private generator literals. -/
def encodeNat (n : ℕ) : List Bool := n.bits.flatMap (fun b => [true, b]) ++ [false]

/-- Binary-tagged prefix representation of an address expression. -/
def NatExpr.code : NatExpr → List Bool
  | .lit n => [false, false, false] ++ encodeNat n
  | .index d => [false, false, true] ++ encodeNat d
  | .add a b => [false, true, false] ++ a.code ++ b.code
  | .mul a b => [false, true, true] ++ a.code ++ b.code
  | .sub a b => [true, false, false] ++ a.code ++ b.code

/-- Compact command encoding. A loop stores its body only once and uses binary
integer fields in read offsets, including offsets of fixed read instructions. -/
def Stmt.code : Stmt → List Bool
  | .nil => [false, false, false]
  | .fixed (.read k) => [false, true, false] ++ (NatExpr.lit k).code
  | .fixed op => [false, false, true] ++ op.bits
  | .read a => [false, true, false] ++ a.code
  | .bit a b => [false, true, true] ++ a.code ++ b.code
  | .seq a b => [true, false, false] ++ a.code ++ b.code
  | .loop n body => [true, false, true] ++ n.code ++ body.code
  | .ifEq a b yes no => [true, true, false] ++ a.code ++ b.code ++ yes.code ++ no.code

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBooleanBytecode
section
/-! # Boolean constraints in the bounded-loop cell compiler

A formula leaves one result above the original bank. Every argument is evaluated once.
Negation duplicates the result by a read of stack offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Boolean expressions used in a sparse guard, with parameter-dependent static addresses. -/
inductive Term where
  | lit (b : Bool)
  | wire (a : NatExpr)
  | paramBit (a i : NatExpr)
  | not (a : Term)
  | and (a b : Term)
  | or (a b : Term)
  deriving DecidableEq

/-- Value of a guard at its lexical counters and immutable wire bank. -/
def Term.eval (env : List ℕ) (bank : ℕ → Bool) : Term → Bool
  | .lit b => b
  | .wire a => bank (a.eval env)
  | .paramBit a i => (a.eval env).testBit (i.eval env)
  | .not a => !(a.eval env bank)
  | .and a b => a.eval env bank && b.eval env bank
  | .or a b => a.eval env bank || b.eval env bank

/-- Value of the named wire, with the zero extension used by the private machine. -/
def lookup (v : List Bool) (i : ℕ) : Bool := (v.drop i).head?.getD false

/-- Negate the top of the value stack. -/
def flip : Stmt := .seq (.fixed (.read 0)) (.fixed .nand)

/-- Emit an arithmetic-indexed Boolean expression above `d` scratch values. -/
def Term.emit : Term → ℕ → Stmt
  | .lit b, _ => .fixed (.literal b)
  | .wire a, d => .read (.add (.lit d) a)
  | .paramBit a i, _ => .bit a i
  | .not a, d => .seq (a.emit d) flip
  | .and a b, d => sequence [a.emit d, b.emit (d + 1), .fixed .nand, flip]
  | .or a b, d => sequence [a.emit d, flip, b.emit (d + 1), flip, .fixed .nand]

private theorem value_flip (ops : List Op) (f : Flags) (b : Bool) (v : List Bool) :
    value (.read 0 :: .nand :: ops) f (b :: v) = value ops f ((!b) :: v) := by
  cases b <;> rfl

private theorem drop_prefix (tmp v : List Bool) (i : ℕ) :
    (tmp ++ v).drop (tmp.length + i) = v.drop i := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The emitted instructions produce exactly one result and restore every earlier
stack bit. The continuation can be arbitrary, including further private choices. -/
theorem Term.value_emit (a : Term) (env : List ℕ) (ops : List Op)
    (f : Flags) (tmp bank : List Bool) :
    value (((a.emit tmp.length).expand env) ++ ops) f (tmp ++ bank) =
      value ops f (a.eval env (lookup bank) :: (tmp ++ bank)) := by
  induction a generalizing tmp ops with
  | lit b => rfl
  | paramBit a i => rfl
  | wire a =>
    change value ops f (((tmp ++ bank).drop (tmp.length + a.eval env)).head?.getD false :: _) = _
    rw [drop_prefix]
    rfl
  | not a ih =>
    simp only [emit, Stmt.expand, List.append_assoc, flip, List.singleton_append, eval]
    rw [ih]
    apply value_flip
  | and a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha]
    have h := hb (.nand :: .read 0 :: .nand :: ops) (a.eval env (lookup bank) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl
  | or a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha, value_flip]
    have h := hb (.read 0 :: .nand :: .nand :: ops) ((!(a.eval env (lookup bank))) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h, value_flip]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl

/-- Boolean equality, used for cable and transcript checks. -/
def Term.equal (a b : Term) : Term := .or (.and a b) (.and (.not a) (.not b))

/-- Boolean implication, used to guard a routing equality by a selector code. -/
def Term.implies (a b : Term) : Term := .or (.not a) b

/-- Conjunction of a list of local tests. -/
def Term.all (xs : List Term) : Term := xs.foldr Term.and (.lit true)

/-- Disjunction of a list of local tests. -/
def Term.any (xs : List Term) : Term := xs.foldr Term.or (.lit false)

@[simp] theorem Term.eval_equal (a b : Term) (env : List ℕ) (bank : ℕ → Bool) :
    (a.equal b).eval env bank = decide (a.eval env bank = b.eval env bank) := by
  simp only [equal, eval]
  cases a.eval env bank <;> cases b.eval env bank <;> rfl

@[simp] theorem Term.eval_all (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.all xs).eval env bank = xs.all (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.all, eval] at ih ⊢; rw [ih]

@[simp] theorem Term.eval_any (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.any xs).eval env bank = xs.any (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.any, eval] at ih ⊢; rw [ih]

/-- Compile a guard while preserving the immutable bank. -/
def Term.guard (a : Term) : Stmt := .seq (a.emit 0) (.fixed .guard)

/-- Multiply the private sign by minus one exactly when the expression holds. -/
def Term.sign (a : Term) : Stmt := .seq (a.emit 0) (.fixed .sign)

/-- Failed guards propagate to the signed halt, with all input bits restored. -/
theorem Term.value_guard (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.guard.expand env) ++ ops) f v =
      value ops ⟨f.ok && a.eval env (lookup v), f.minus⟩ v := by
  simpa [guard, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.guard :: ops) f [] v

/-- A sign instruction toggles parity without consuming a wire assignment. -/
theorem Term.value_sign (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.sign.expand env) ++ ops) f v =
      value ops ⟨f.ok, f.minus ^^ a.eval env (lookup v)⟩ v := by
  simpa [sign, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.sign :: ops) f [] v

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseChecks
section
/-! # Compiling sparse equality ranges and zero pins into private instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Symbolic bit address of a copy and lane inside a bounded generator loop. -/
def Port.expr (p : Port) (i k : NatExpr) : NatExpr :=
  .add (.add (.lit p.base) (.mul i (.lit p.copyStride))) (.mul k (.lit p.laneStride))

@[simp] theorem Port.eval_expr (p : Port) (i k : NatExpr) (e : List ℕ) :
    (p.expr i k).eval e = p.atBit (i.eval e) (k.eval e) := rfl

/-- A deterministic compiler fragment checks a Boolean property and preserves the
value bank and accumulated sign for every following instruction stream. -/
def Checks (s : Stmt) (e : List ℕ) (test : (ℕ → Bool) → Bool) : Prop :=
  ∀ (ops : List Op) (f : Flags) (v : List Bool),
    value (s.expand e ++ ops) f v = value ops ⟨f.ok && test (lookup v), f.minus⟩ v

/-- A single expression guard checks precisely its truth value. -/
theorem term_checks (a : Term) (e : List ℕ) : Checks a.guard e (fun bank => a.eval e bank) :=
  a.value_guard e

private theorem flat_checks {α : Type*} (rows : List α) (emit : α → List Op)
    (test : α → (ℕ → Bool) → Bool)
    (h : ∀ i ∈ rows, ∀ ops (f : Flags) v, value (emit i ++ ops) f v =
      value ops ⟨f.ok && test i (lookup v), f.minus⟩ v) (ops : List Op) (f : Flags) (v : List Bool) :
    value (rows.flatMap emit ++ ops) f v =
      value ops ⟨f.ok && rows.all (fun i => test i (lookup v)), f.minus⟩ v := by
  induction rows generalizing f with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.all_cons]
    rw [h i (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [Bool.and_assoc]

/-- Repeating a guard over an interval checks all copies in their original order. -/
theorem loop_checks (b : NatExpr) (s : Stmt) (e : List ℕ) (test : ℕ → (ℕ → Bool) → Bool)
    (h : ∀ i < b.eval e, Checks s (i :: e) (test i)) :
    Checks (.loop b s) e (fun bank => (List.range (b.eval e)).all fun i => test i bank) :=
  fun ops f v => flat_checks (List.range (b.eval e)) (fun i => s.expand (i :: e)) test
    (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- Concatenating a list of guard fragments conjoins their checks. -/
theorem sequence_checks {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (test : α → (ℕ → Bool) → Bool) (h : ∀ x ∈ xs, Checks (s x) e (test x)) :
    Checks (sequence (xs.map s)) e (fun bank => xs.all fun x => test x bank) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flat_checks xs _ test h ops f v

/-- One generator row handles every copy and lane of a zero-pinned range. -/
def zeroRow (copies lanes : ℕ) (p : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes) ((Term.wire (p.expr (.index 1) (.index 0))).not.guard))

/-- One generator row joins two repeated ranges lane for lane. -/
def equalRow (copies lanes : ℕ) (p q : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes)
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))).guard)

/-- Acceptance of the emitted zero-pinning instructions is equivalent to the
pointwise condition on all designated addresses. -/
theorem zeroRow_correct (copies lanes : ℕ) (p : Port) (e : List ℕ) :
    Checks (zeroRow copies lanes p) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  apply term_checks

/-- Compiled equality rows test all designated bit equalities and leave every wire intact. -/
theorem equalRow_correct (copies lanes : ℕ) (p q : Port) (e : List ℕ) :
    Checks (equalRow copies lanes p q) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k =>
        decide (bank (p.atBit i k) = bank (q.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  simpa only [Term.eval_equal, Term.eval, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
    List.getD_cons_succ] using term_checks
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))) (k :: i :: e)

/-- The Boolean zero test is the semantic zero-pin record. -/
theorem zero_checks_iff (copies lanes : ℕ) (p : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) =
      true ↔ zeroValid bank copies lanes p := by simp [zeroValid]

/-- The Boolean wire-pairing test is the semantic interval equality. -/
theorem equal_checks_iff (copies lanes : ℕ) (p q : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k =>
      decide (bank (p.atBit i k) = bank (q.atBit i k))) = true ↔ equalValid bank copies lanes p q := by
  simp [equalValid]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTermCost
section
/-! # Costs of Boolean tests in a private cell program

The private interpreter pays for the unary representation of every read offset.
Temporary stack positions are included in the read bound. Boolean syntax is
compiled linearly without expanding an already-emitted subterm twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in a local Boolean expression. -/
def Term.nodes : Term → ℕ
  | .lit _ | .wire _ | .paramBit .. => 1
  | .not a => a.nodes+1
  | .and a b | .or a b => a.nodes+b.nodes+1

/-- Every named wire read by the expression lies at most at address `A`. -/
def Term.Bounded (e : List ℕ) (A : ℕ) : Term → Prop
  | .lit _ | .paramBit .. => True
  | .wire x => x.eval e ≤ A
  | .not a => a.Bounded e A
  | .and a b | .or a b => a.Bounded e A ∧ b.Bounded e A

/-- Length of the fully expanded private instruction stream in binary symbols. -/
def work (s : Stmt) (e : List ℕ) := (stream (s.expand e)).length

@[simp] theorem work_seq (a b : Stmt) (e : List ℕ) : work (.seq a b) e = work a e + work b e := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_fixed (o : Op) (e : List ℕ) : work (.fixed o) e = o.bits.length := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_flip (e : List ℕ) : work flip e = 8 := rfl

private theorem stream_flatMap {α : Type*} (l : List α) (f : α → List Op) :
    (stream (l.flatMap f)).length = (l.map fun i => (stream (f i)).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stream] at ih ⊢; omega

/-- Public sequence concatenation adds the lengths of the emitted binary programs. -/
theorem work_sequence (l : List Stmt) (e : List ℕ) :
    work (sequence l) e = (l.map fun s => work s e).sum := by
  simp [work,expand_sequence,stream_flatMap]

/-- The cost of a private lexical loop is the sum over its concrete iterations. -/
theorem work_loop (bound : NatExpr) (s : Stmt) (e : List ℕ) :
    work (.loop bound s) e = ((List.range (bound.eval e)).map (fun i => work s (i::e))).sum := by
  simp [work,Stmt.expand,stream_flatMap]

/-- Uniform per-element cost implies a linear bound on the summed loop work. -/
theorem sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ i ∈ l, f i ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun a ha => h _ (.tail _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Bound a compiled loop by its number of iterations times a uniform body bound. -/
theorem work_loop_le (bound : NatExpr) (s : Stmt) (e : List ℕ) (B : ℕ)
    (h : ∀ i < bound.eval e, work s (i::e) ≤ B) : work (.loop bound s) e ≤ bound.eval e * B := by
  rw [work_loop]
  simpa using sum_map_le (List.range (bound.eval e)) _ B (fun i hi => h _ (List.mem_range.mp hi))

/-- Every emitted wire read is at the true offset including all pushed scratch
values. The private binary program has the following uniform length bound. -/
theorem Term.work_emit_le (t : Term) (e : List ℕ) (A d : ℕ) (h : t.Bounded e A) :
    work (t.emit d) e ≤ t.nodes * (A+d+t.nodes+20) := by
  induction t generalizing d with
  | lit b => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | paramBit a i => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | wire a =>
    change a.eval e ≤ A at h
    simp [emit,work,Stmt.expand,stream,Op.bits,NatExpr.eval,nodes]; omega
  | not a ih =>
    rw [emit,work_seq,work_flip]
    have ha := ih d h
    simp only [nodes]; nlinarith
  | and a b ha hb | or a b ha hb =>
    have h₁ := ha d h.1
    have h₂ := hb (d+1) h.2
    simp only [emit,work_sequence,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      work_fixed,work_flip,nodes]
    change _ ≤ (a.nodes+b.nodes+1)*(A+d+(a.nodes+b.nodes+1)+20)
    simp [Op.bits]
    nlinarith

/-- In a guard, all expression operands are private instructions; the final test adds
five binary symbols and does not move an external cable. -/
theorem Term.work_guard_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.guard e ≤ N*(A+N+20)+5 := by
  rw [guard,work_seq,work_fixed]
  have h := t.work_emit_le e A 0 hA
  have hh := Nat.mul_le_mul hN (show A+0+t.nodes+20 ≤ A+N+20 by omega)
  change _ + 5 ≤ _
  omega

/-- A conjunction or disjunction of independently bounded tests has the same
address bound as its constituent tests. -/
theorem Term.bounded_any (ts : List Term) (e : List ℕ) (A : ℕ)
    (h : ∀ t ∈ ts, t.Bounded e A) : (Term.any ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun j hj => h _ (.tail _ hj))⟩

/-- Node count for a disjunction with its terminal false leaf. -/
theorem Term.nodes_any (ts : List Term) : (Term.any ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.nodes] at ih ⊢; omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGuessBlock
section
/-! # Guessing and discharging finite private flag blocks

Guesses push bits in temporal order. Enumerating the resulting stacks instead
of the temporal words is a bijection. After checking a block the deterministic
discard code removes its slots without changing the sign or guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

/-- A block of actual binary guess instructions sums once over every physical
top-of-stack vector, in the order in which offsets subsequently address it. -/
theorem value_guessBlock (n : ℕ) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (List.replicate n .guess ++ ops) f bank =
      ∑ x : Fin n → Bool, value ops f (List.ofFn x ++ bank) := by
  induction n generalizing ops with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, ih,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [value, Fin.consEquiv, Finset.sum_add_distrib, add_comm]

/-- Failed acceptance remains zero through arbitrary guesses and later tests. -/
theorem value_failed (ops : List Op) (minus : Bool) (v : List Bool) :
    value ops ⟨false, minus⟩ v = 0 := by
  induction ops generalizing minus v with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [value, Op.effect, ih]

/-- One three-instruction fragment discards a top slot by replacing it with
the constant truth value and consuming that truth value as a successful guard. -/
def discardBlock (n : ℕ) : List Op :=
  (List.replicate n [.literal false, .nand, .guard]).flatten

/-- Discarding a block restores the untouched data and preserves both flags. -/
theorem value_discardBlock (pushed bank : List Bool) (ops : List Op) (f : Flags) :
    value (discardBlock pushed.length ++ ops) f (pushed ++ bank) = value ops f bank := by
  induction pushed with
  | nil => rfl
  | cons b xs ih =>
    change value (([.literal false, .nand, .guard] ++ discardBlock xs.length) ++ ops) f
      (b :: xs ++ bank) = _
    rw [List.append_assoc]
    cases b <;> cases f with | mk ok minus => cases ok <;> exact ih

end CellMacro

namespace CellSparse

/-- Stack lookup agrees with a finite vector at every address in the freshly
guessed prefix. The remaining stack may have arbitrary contents. -/
theorem lookup_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    lookup (List.ofFn x ++ tail) i.val = x i := by
  simp [lookup, List.head?_drop, List.getElem?_append_left, i.isLt]

/-- An offset past the guessed prefix reads the untouched continuation bank,
including the zero extension past its end. -/
theorem lookup_after_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : ℕ) :
    lookup (List.ofFn x ++ tail) (n + i) = lookup tail i := by
  simp [lookup, List.drop_append, List.drop_eq_nil_of_le]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixCount
section
/-!
# Unique prefix counts in the cell's Boolean witness bank

The row for prefix length `i` has one flag for each integer count from zero to the
cap. If a count exceeds the cap, all those flags are false. The transition checks
force every auxiliary bit, including flags on overflowed prefixes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Prefix

/-- Number of matches among the first `i` entries of a fixed assignment. -/
def count (m : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => count m i + (m i).toNat

/-- There is at most one contribution per position. -/
theorem count_le (m : ℕ → Bool) (i : ℕ) : count m i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : m i <;> simp [count,h] <;> omega

/-- Row-major address of a prefix flag. -/
def address (base cap i k : ℕ) : ℕ := base + i*(cap+1) + k

/-- The Boolean transition at count `k`; count zero has no predecessor on a match. -/
def next (m : Bool) (f : ℕ → Bool) (k : ℕ) : Bool :=
  ((!m) && f k) || (m && (if k = 0 then false else f (k-1)))

/-- Initial row: only zero matches occur in the empty prefix. -/
def Initial (cap : ℕ) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags 0 k = decide (k=0)

/-- A single row is obtained from its predecessor by a conditional unit shift. -/
def Step (cap i : ℕ) (m : Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags (i+1) k = next m (flags i) k

/-- The auxiliary flags pass their initialization and all prefix transitions. -/
def Valid (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  Initial cap flags ∧ ∀ i < copies, Step cap i (m i) flags

private theorem next_canonical (m : ℕ → Bool) (i k : ℕ) :
    next (m i) (fun s => decide (count m i = s)) k = decide (count m (i+1) = k) := by
  cases hm : m i <;> cases k <;> simp [next,count,hm]

/-- Each auxiliary bit has the unique value prescribed by the true prefix count. -/
theorem valid_iff (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) :
    Valid copies cap m flags ↔ ∀ i ≤ copies, ∀ k ≤ cap, flags i k = decide (count m i = k) := by
  constructor
  · rintro ⟨h₀,hs⟩ i
    induction i with
    | zero =>
      intro _ k hk
      simpa [count, eq_comm] using h₀ k hk
    | succ i ih =>
      intro hi k hk
      rw [hs i (by omega) k hk, ← next_canonical, next, next, ih (by omega) k hk, ih (by omega) (k-1) (by omega)]
  · intro h
    refine ⟨fun k hk => ?_, fun i hi k hk => ?_⟩
    · simpa [count, eq_comm] using h 0 (Nat.zero_le _) k hk
    · rw [h (i+1) (by omega) k hk, ← next_canonical, next, next, h i hi.le k hk, h i hi.le (k-1) (by omega)]

/-- Zero-extend a finite flag table for the natural-index recurrence. -/
def getFlags {copies cap : ℕ} (f : Fin (copies+1) → Fin (cap+1) → Bool) (i k : ℕ) : Bool :=
  if hi : i ≤ copies then if hk : k ≤ cap then f ⟨i, by omega⟩ ⟨k,by omega⟩ else false else false

/-- The rectangular auxiliary bank has exactly one satisfying assignment for each
input match sequence. The finite indices cover every bit in the allocated block. -/
theorem existsUnique_flags (copies cap : ℕ) (m : ℕ → Bool) :
    ∃! f : Fin (copies+1) → Fin (cap+1) → Bool, Valid copies cap m (getFlags f) := by
  refine ⟨fun i k => decide (count m i.val = k.val), (valid_iff ..).mpr ?_, ?_⟩
  · intro i hi k hk
    simp [getFlags,hi,hk]
  · intro f h
    funext i k
    have hi : i.val ≤ copies := by omega
    have hk : k.val ≤ cap := by omega
    simpa [getFlags,hi,hk] using (valid_iff copies cap m (getFlags f)).mp h i.val hi k.val hk

end CellSparse.Prefix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseTable
section
/-! # Boolean tests for one-copy private truth tables and gadget positions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Test a little-endian bit word against a fixed nonnegative integer. The
empty suffix also checks that no high bit of the integer remains. -/
def wordIs : List NatExpr → ℕ → Term
  | [], j => .lit (decide (j = 0))
  | a :: as, j => .and ((Term.wire a).equal (.lit (decide (j % 2 = 1)))) (wordIs as (j / 2))

/-- This test includes the full range check, so out-of-width rows cannot alias
in-range rows. -/
theorem wordIs_correct (as : List NatExpr) (j : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    (wordIs as j).eval e bank = true ↔ word bank (as.map (NatExpr.eval e)) = j := by
  induction as generalizing j with
  | nil => simp [wordIs, Term.eval, word, eq_comm]
  | cons a as ih =>
    simp only [wordIs, Term.eval, Bool.and_eq_true, Term.eval_equal,
      List.map_cons, word]
    rw [ih]
    by_cases hb : bank (a.eval e) = true
    · simp [hb]; omega
    · have hz := Bool.eq_false_iff.mpr hb
      simp [hz]; omega

/-- Select the truth-table rows satisfying the requested test. Each row is emitted
once, with its actual integer row number. -/
def rowTest {α : Type} (as : List NatExpr) (test : α → Bool) (rows : List α) : Term :=
  Term.any (rows.zipIdx.filterMap fun r => if test r.1 then some (wordIs as r.2) else none)

/-- Table selection reads precisely the row addressed by the local bits. -/
theorem rowTest_correct {α : Type} (as : List NatExpr) (test : α → Bool) (rows : List α)
    (e : List ℕ) (bank : ℕ → Bool) :
    (rowTest as test rows).eval e bank = true ↔
      ∃ v, rows[word bank (as.map (NatExpr.eval e))]? = some v ∧ test v = true := by
  simp only [rowTest, Term.eval_any, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨⟨v, i⟩, hm, hv⟩, ht⟩
    cases h : test v <;> simp [h] at hv
    subst_vars
    rw [wordIs_correct] at ht
    refine ⟨v, ?_, h⟩
    simpa [ht] using (List.mem_zipIdx_iff_getElem?.mp hm)
  · rintro ⟨v, hv, h⟩
    let i := word bank (as.map (NatExpr.eval e))
    exact ⟨wordIs as i, ⟨(v, i), List.mem_zipIdx_iff_getElem?.mpr hv, by simp [h]⟩,
      (wordIs_correct ..).mpr rfl⟩

/-- Shift each local wire offset into its physical copy in the assignment bank. -/
def tableWires (offset : NatExpr) (wires : List ℕ) : List NatExpr :=
  wires.map fun i => .add offset (.lit i)

/-- The selected row address uses the same actual wire numbers as the one-copy
table's denotation. -/
theorem tableWires_eval (offset : NatExpr) (wires : List ℕ) (e : List ℕ) :
    (tableWires offset wires).map (NatExpr.eval e) = wires.map (offset.eval e + ·) := by
  simp [tableWires, List.map_map, Function.comp_def, NatExpr.eval]

/-- First conjunct for a one-copy table: its Boolean read passes, or its signed
or gadget row exists. A unary weight checks exactly its announced use bit. -/
def factorPass (offset copy : NatExpr) : Factor → Term
  | .truth wires rows => rowTest (tableWires offset wires) id rows
  | .sign wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .gadget wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .unary i p => (Term.wire (.add offset (.lit i))).equal (.wire (p.expr copy (.lit 0)))

/-- Local negative weight for a passing entry. -/
def factorSign (offset : NatExpr) : Factor → Term
  | .sign wires rows => rowTest (tableWires offset wires) id rows
  | _ => .lit false

/-- Whether the observed table position names this gadget. The test reads the
ID, and never consults the corresponding field scalar. -/
def factorSelect (offset : NatExpr) (id : ℕ) : Factor → Term
  | .gadget wires rows => rowTest (tableWires offset wires) (fun r => decide (r = id)) rows
  | _ => .lit false

/-- The compiled validity check accepts just the successful one-copy reads. -/
theorem factorPass_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorPass off copy f).eval e bank = true ↔
      (f.observe bank (off.eval e) (copy.eval e)).isSome := by
  cases f with
  | truth wires rows => simp [factorPass, Factor.observe, rowTest_correct, tableWires_eval]
  | sign wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | gadget wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | unary i p => simp [factorPass, Factor.observe, Term.eval, NatExpr.eval]; exact decide_eq_true_iff

/-- The bit emitted into the sign accumulator is the sign of the selected row. -/
theorem factorSign_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (b : Bool) (g : Option ℕ) (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSign off f).eval e bank = b := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSign, rowTest_correct, tableWires_eval, hv]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]

/-- The selected gadget flag counts each genuine row, including any zero-valued row. -/
theorem factorSelect_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (id : ℕ) (b : Bool) (g : Option ℕ)
    (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSelect off id f).eval e bank = true ↔ g = some id := by
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSelect, Term.eval] ; simp [← h.2]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSelect, Term.eval]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSelect, rowTest_correct, tableWires_eval, hv]
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSelect, Term.eval] ; simp [← h.2]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLiteralLoops
section
/-! # Statically literal repetition counts in a cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Each loop count occurs literally in the finite descriptor, including in unchosen branches. -/
def Stmt.LiteralLoops : Stmt → Prop
  | .seq a b => a.LiteralLoops ∧ b.LiteralLoops
  | .loop e b => (∃ k, e = .lit k) ∧ b.LiteralLoops
  | .ifEq _ _ y n => y.LiteralLoops ∧ n.LiteralLoops
  | _ => True

/-- Scanning a finite sequence preserves literal bounds. -/
theorem sequence_literalLoops (ss : List Stmt) (h : ∀ s ∈ ss, s.LiteralLoops) :
    (sequence ss).LiteralLoops := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨h _ List.mem_cons_self, ih (fun x hx => h x (.tail _ hx))⟩

/-- Emitting a Boolean expression introduces no computed repeat count. -/
theorem Term.emit_literalLoops (t : Term) (d : ℕ) : (t.emit d).LiteralLoops := by
  induction t generalizing d with
  | lit | wire | paramBit => trivial
  | not a ha => simp [emit,Stmt.LiteralLoops,ha,flip]
  | and a b ha hb | or a b ha hb =>
    simp [emit,sequence,Stmt.LiteralLoops,ha,hb,flip]

/-- The final guard instruction introduces no loop. -/
theorem Term.guard_literalLoops (t : Term) : t.guard.LiteralLoops := ⟨t.emit_literalLoops 0,trivial⟩

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixGenerator
section
/-!
# Bounded-loop bytecode for one-hot prefix recurrences

Each row is a single loop over candidate counts. A caller can supply the row index
and the match predicate from an enclosing box/copy loop. Entering the candidate
loop shifts those lexical counters by one, preserving their denotations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Embed an address expression under a fresh innermost lexical counter. -/
def NatExpr.weaken : NatExpr → NatExpr
  | .lit n => .lit n
  | .index d => .index (d+1)
  | .add a b => .add a.weaken b.weaken
  | .mul a b => .mul a.weaken b.weaken
  | .sub a b => .sub a.weaken b.weaken

@[simp] theorem NatExpr.eval_weaken (a : NatExpr) (k : ℕ) (e : List ℕ) :
    a.weaken.eval (k :: e) = a.eval e := by
  induction a <;> simp [weaken, eval, *]

/-- Move a Boolean test under one new lexical loop, without changing its bank reads. -/
def Term.weaken : Term → Term
  | .lit b => .lit b
  | .wire a => .wire a.weaken
  | .paramBit a i => .paramBit a.weaken i.weaken
  | .not a => .not a.weaken
  | .and a b => .and a.weaken b.weaken
  | .or a b => .or a.weaken b.weaken

@[simp] theorem Term.eval_weaken (a : Term) (k : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    a.weaken.eval (k :: e) bank = a.eval e bank := by
  induction a <;> simp [weaken, eval, *]

namespace Prefix

/-- Address of a single Boolean prefix flag in a symbolic row and column. -/
def flagTerm (base cap : ℕ) (i k : NatExpr) : Term :=
  .wire (.add (.add (.lit base) (.mul i (.lit (cap+1)))) k)

@[simp] theorem eval_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (flagTerm base cap i k).eval e bank = bank (address base cap (i.eval e) (k.eval e)) := rfl

/-- Initialization of the entire zero-prefix row from a single descriptor body. -/
def initGen (base cap : ℕ) : Stmt :=
  let f := flagTerm base cap (.lit 0) (.index 0)
  .loop (.lit (cap+1)) (.ifEq (.index 0) (.lit 0) f.guard f.not.guard)

/-- Compare one next-row flag to the selected preceding candidate. -/
def rowTest (base cap : ℕ) (i k : NatExpr) (m : Term) (prior : Term) : Term :=
  (flagTerm base cap (.add i (.lit 1)) k).equal
    (.or (.and m.not (flagTerm base cap i k)) (.and m prior))

/-- Verify one row at a symbolic prefix index; only the match predicate for this
one occurrence is embedded, independent of the number of preceding occurrences. -/
def stepGen (base cap : ℕ) (i : NatExpr) (m : Term) : Stmt :=
  let j := i.weaken
  let t := m.weaken
  let k := NatExpr.index 0
  .loop (.lit (cap+1)) (.ifEq k (.lit 0)
    (rowTest base cap j k t (.lit false)).guard
    (rowTest base cap j k t (flagTerm base cap j (.sub k (.lit 1)))).guard)

/-- The complete two-loop check with a caller-supplied match predicate. -/
def generator (base copies cap : ℕ) (matched : NatExpr → Term) : Stmt :=
  .seq (initGen base cap) (.loop (.lit copies) (stepGen base cap (.index 0) (matched (.index 0))))

/-- Replacing a guard's predicate by a pointwise equal predicate preserves its bytecode semantics. -/
theorem checks_congr {a : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (h : Checks a e p) (he : ∀ bank, p bank = q bank) : Checks a e q := fun ops f v =>
  (h ops f v).trans (by rw [he])

/-- Sequencing two compiled guard blocks conjoins the two checks. -/
theorem seq_checks {a b : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (ha : Checks a e p) (hb : Checks b e q) : Checks (.seq a b) e (fun bank => p bank && q bank) := by
  intro ops f v
  rw [Stmt.expand, List.append_assoc, ha, hb]
  simp [Bool.and_assoc]

open scoped Classical

/-- Initialization checks the exact initial row, with the value and sign stacks restored. -/
theorem initGen_checks (base cap : ℕ) (e : List ℕ) :
    Checks (initGen base cap) e (fun bank => decide (Initial cap fun i k => bank (address base cap i k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap 0 k) = decide (k=0))
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k = 0 <;> simp [Stmt.expand,NatExpr.eval,hk,Term.guard,
      CellMacro.value, CellMacro.Op.effect, flagTerm,Term.emit,flip,t,address,lookup]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Initial]

/-- Each generated row checks the exact prefix-count recurrence for the indicated
symbolic index and the indicated Boolean expression. -/
theorem stepGen_checks (base cap : ℕ) (i : NatExpr) (m : Term) (e : List ℕ) :
    Checks (stepGen base cap i m) e (fun bank => decide (Step cap (i.eval e) (m.eval e bank)
      fun j k => bank (address base cap j k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap (i.eval e + 1) k) =
    next (m.eval e bank) (fun j => bank (address base cap (i.eval e) j)) k)
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k=0 <;> simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, ite_true,
      ite_false, Term.value_guard, rowTest, Term.eval_equal, Term.eval, eval_flagTerm, NatExpr.eval_weaken,
      Term.eval_weaken, NatExpr.eval, List.getD_cons_zero, t, next, hk]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Step]

/-- The full generator enforces exactly the unique prefix-count flag table. -/
theorem generator_checks (base copies cap : ℕ) (matched : NatExpr → Term) (e : List ℕ)
    (m : (ℕ → Bool) → ℕ → Bool)
    (hm : ∀ bank i, (matched (.index 0)).eval (i :: e) bank = m bank i) :
    Checks (generator base copies cap matched) e (fun bank =>
      decide (Valid copies cap (m bank) fun i k => bank (address base cap i k))) := by
  apply checks_congr (seq_checks (initGen_checks base cap e)
    (loop_checks (.lit copies) _ e (fun i bank => decide (Step cap i (m bank i)
      fun j k => bank (address base cap j k))) ?_))
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Valid,NatExpr.eval]
  · intro i _
    apply checks_congr (stepGen_checks base cap (.index 0) (matched (.index 0)) (i :: e))
    intro bank
    simp [NatExpr.eval, hm]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixCost
section
/-! # Explicit private clock bounds for one-hot prefix tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse
open CellMacro (stream)

@[simp] theorem Term.nodes_weaken (t : Term) : t.weaken.nodes = t.nodes := by
  induction t <;> simp [weaken,nodes, *]

@[simp] theorem Term.bounded_weaken (t : Term) (e : List ℕ) (k A : ℕ) :
    t.weaken.Bounded (k::e) A ↔ t.Bounded e A := by
  induction t <;> simp [weaken,Bounded, *]

@[simp] theorem Term.nodes_equal (a b : Term) : (a.equal b).nodes = 2*a.nodes+2*b.nodes+5 := by
  simp [equal,nodes]; omega

@[simp] theorem Term.bounded_equal (a b : Term) (e : List ℕ) (A : ℕ) :
    (a.equal b).Bounded e A ↔ a.Bounded e A ∧ b.Bounded e A := by
  simp [equal,Bounded]

/-- Uniform cost of one expression guard in a private program. -/
def guardCost (A N : ℕ) := N*(A+N+20)+5

namespace Prefix

@[simp] theorem nodes_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).nodes = 1 := rfl

@[simp] theorem bounded_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (A : ℕ) :
    (flagTerm base cap i k).Bounded e A ↔ address base cap (i.eval e) (k.eval e) ≤ A := Iff.rfl

/-- Initialize a complete row in one guard per candidate. -/
theorem initGen_work_le (base cap A N : ℕ) (e : List ℕ) (hN : 2 ≤ N)
    (hA : ∀ k ≤ cap, address base cap 0 k ≤ A) :
    work (initGen base cap) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if k=0 then _ else _)).length ≤ _
  split
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp; omega
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp [Term.nodes]; omega

/-- Each count candidate of a single symbolic row costs one local expression
guard. The bound charges the true address of every selected flag. -/
theorem stepGen_work_le (base cap A N : ℕ) (i : NatExpr) (m : Term) (e : List ℕ)
    (hm : m.Bounded e A) (hn : 4*m.nodes+19 ≤ N)
    (ha : ∀ k ≤ cap, address base cap (i.eval e) k ≤ A ∧ address base cap (i.eval e+1) k ≤ A) :
    work (stepGen base cap i m) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  have h₁ := (ha k (by omega)).1
  have h₂ := (ha k (by omega)).2
  have h₃ := (ha (k-1) (by omega)).1
  change (stream (if k=0 then _ else _)).length ≤ _
  split <;> apply Term.work_guard_le
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,h₃,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega

/-- A complete prefix table requires exactly one guard per rectangular candidate
slot, with the same upper bound for initialization and each transition. -/
theorem generator_work_le (base copies cap A N : ℕ) (m : NatExpr → Term) (e : List ℕ)
    (hm : ∀ i < copies, (m (.index 0)).Bounded (i::e) A) (hn : 4*(m (.index 0)).nodes+19 ≤ N)
    (ha : ∀ i ≤ copies, ∀ k ≤ cap, address base cap i k ≤ A) :
    work (generator base copies cap m) e ≤ (copies+1)*(cap+1)*guardCost A N := by
  rw [generator, work_seq]
  have h₀ := initGen_work_le base cap A N e (by omega) (ha 0 (Nat.zero_le _))
  have hs := work_loop_le (.lit copies) (stepGen base cap (.index 0) (m (.index 0))) e
    ((cap+1)*guardCost A N) (fun i hi => stepGen_work_le base cap A N _ _ _ (hm i hi) hn
      (fun k hk => ⟨ha i hi.le k hk, ha (i+1) hi k hk⟩))
  change _ ≤ copies*((cap+1)*guardCost A N) at hs
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end
