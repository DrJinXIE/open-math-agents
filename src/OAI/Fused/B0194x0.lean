-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0178x2
import Mathlib.Data.Nat.Size
import OAI.Computability.BorderVNP.TeamClockedProgram
import OAI.Computability.BorderVNP.FiniteOutput

-- SOURCE OAI.Computability.BorderVNP.CellCompactSize
section
/-! # Binary descriptor length for the private bounded-loop language

Each syntax node has a fixed tag and at most one binary numeric field. A loop
contributes one copy of its body, independent of the run-time iteration count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in an address expression, with binary fields counted as leaves. -/
def NatExpr.mass : NatExpr → ℕ
  | .lit _ | .index _ => 1
  | .add a b | .mul a b | .sub a b => 1+a.mass+b.mass

/-- Largest numeral or lexical depth in an address expression. -/
def NatExpr.field : NatExpr → ℕ
  | .lit n | .index n => n
  | .add a b | .mul a b | .sub a b => max a.field b.field

/-- Node count in the serialized command tree; address subtrees are included. -/
def Stmt.mass : Stmt → ℕ
  | .nil | .fixed _ => 1
  | .read a => 1+a.mass
  | .bit a i => 1+a.mass+i.mass
  | .seq a b => 1+a.mass+b.mass
  | .loop a s => 1+a.mass+s.mass
  | .ifEq a b s t => 1+a.mass+b.mass+s.mass+t.mass

/-- Largest binary literal in the finite descriptor. -/
def Stmt.field : Stmt → ℕ
  | .nil => 0
  | .fixed (.read j) => j
  | .fixed _ => 0
  | .read a => a.field
  | .bit a b => max a.field b.field
  | .seq a b => max a.field b.field
  | .loop a b => max a.field b.field
  | .ifEq a b s t => max (max a.field b.field) (max s.field t.field)

/-- The self-delimiting field uses two symbols per binary digit and an end marker. -/
theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2*n.size+1 := by
  have h (xs : List Bool) : (xs.flatMap (fun b => [true,b])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [ih,Nat.mul_succ]
  simp [encodeNat,h,Nat.size_eq_bits_len]

private theorem nat_code_le (a : NatExpr) (M : ℕ) (h : a.field ≤ M) :
    a.code.length ≤ a.mass * (2*M.size+10) := by
  induction a with
  | lit n | index n =>
    change n ≤ M at h
    have hs := Nat.size_le_size h
    simp [NatExpr.code, NatExpr.mass, encodeNat_length]; omega
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have he := ha h₁
    have hf := hb h₂
    simp [NatExpr.code,NatExpr.mass,Nat.add_mul]; omega

private theorem stmt_code_le (s : Stmt) (M : ℕ) (h : s.field ≤ M) :
    s.code.length ≤ s.mass * (2*M.size+10) := by
  induction s with
  | nil => simp [Stmt.code,Stmt.mass]
  | fixed op =>
    cases op <;> simp [Stmt.code,Stmt.mass,Op.bits,NatExpr.code,encodeNat_length]
    case read k => exact (by have := Nat.size_le_size (show k ≤ M from h); omega)
  | read a =>
    have hh := nat_code_le a M h
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | bit a b =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | seq a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := ha h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | loop a b hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | ifEq a b s t hs ht =>
    obtain ⟨hab,hst⟩ := max_le_iff.mp h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hab
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp hst
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    have g := hs h₃
    have j := ht h₄
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega

/-- Binary public descriptor size is linear in static syntax times the binary
length of the largest numeric field. -/
theorem Stmt.code_length_le (s : Stmt) : s.code.length ≤ s.mass*(2*s.field.size+10) :=
  stmt_code_le s _ le_rfl

/-- Static size of a list of compiled fragments counts only their single copies. -/
theorem mass_sequence (xs : List Stmt) : (sequence xs).mass = xs.length + (xs.map Stmt.mass).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sequence,Stmt.mass] at ih ⊢; omega

/-- Boolean syntax including all named arithmetic address expressions. -/
def Term.mass : Term → ℕ
  | .lit _ => 1
  | .wire a => 1+a.mass
  | .paramBit a b => 1+a.mass+b.mass
  | .not a => 1+a.mass
  | .and a b | .or a b => 1+a.mass+b.mass

/-- The compiled syntax contains only a constant number of nodes per source node,
even inside an expression with dynamic addresses. -/
theorem Term.emit_mass_le (t : Term) (d : ℕ) : (t.emit d).mass ≤ 14*t.mass := by
  induction t generalizing d with
  | lit b => simp [emit,Stmt.mass,Term.mass]
  | wire a => simp [emit,Stmt.mass,Term.mass,NatExpr.mass]; omega
  | paramBit a b => simp [emit,Stmt.mass,Term.mass]
  | not a ha =>
    have h := ha d
    simp [emit,Term.mass,Stmt.mass,flip]; omega
  | and a b ha hb | or a b ha hb =>
    have he := ha d
    have hf := hb (d+1)
    simp [emit,Term.mass,Stmt.mass,mass_sequence,flip]; omega

/-- Compiling a guard adds its test and sequence nodes to the local expression. -/
theorem Term.guard_mass_le (t : Term) : t.guard.mass ≤ 14*t.mass+2 := by
  have h := t.emit_mass_le 0
  simp [guard,Stmt.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteOutputStack
section
/-! # Field weights of elementary stack executions

A finite stack program may select its accepting weight from the final control
label. Counts of individual field values are recovered over the integers,
before reduction to the coefficient field. This transports the clock and
named-register proofs also in characteristic two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine
open scoped BigOperators

variable {K Q F : Type*} [DecidableEq K] [Field F]

/-- Field-valued accepting leaves of the bounded stack computation. -/
def paths (c : StackCode K Q) (weight : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => paths c weight t r (Function.update s k (b :: s k))
    | .pop k f => paths c weight t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => paths c weight t r s
    | .choose l r => paths c weight t l s + paths c weight t r s
    | .halt b => if b then weight q else 0

private def count (c : StackCode K Q) (test : Q → Bool) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => count c test t r (Function.update s k (b :: s k))
    | .pop k f => count c test t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => count c test t r s
    | .choose l r => count c test t l s + count c test t r s
    | .halt b => (b && test q).toNat

private theorem sign_difference (c : StackCode K Q) (test : Q → Bool) (t : ℕ)
    (q : Q) (s : Stacks K) :
    TeamStack.paths c (fun _ => false) t q s - TeamStack.paths c test t q s =
      2 * (count c test t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [TeamStack.paths, count, hc] using ih _ _
    | choose l r =>
      simp only [TeamStack.paths, count, hc, Nat.cast_add]
      linarith only [ih l s, ih r s]
    | halt b => cases b <;> cases h : test q <;> simp [TeamStack.paths, count, hc, h, TeamTape.haltWeight]

private theorem paths_eq_count_sum [Fintype F] [DecidableEq F] (c : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths c w t q s = ∑ v : F, (count c (fun r => decide (w r = v)) t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [paths, count, hc] using ih _ _
    | choose l r =>
      simp only [paths, count, hc, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]
    | halt b =>
      cases b <;> simp [paths, count, hc, Bool.toNat, ite_mul]

/-- Relabeling a stack bank and its finite control preserves the field value with
arbitrary accepting weights. -/
theorem paths_lift {L R : Type*} [DecidableEq L] {src : StackCode K Q} {target : StackCode L R}
    {w : Q → F} {w' : R → F} (ports : K → L) (hp : Function.Injective ports)
    (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hv : ∀ q, w' (labels q) = w q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths target w' t (labels q) (installStacks ports base s) = paths src w t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [paths, hc, paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hv]

variable {Port State : Type} [DecidableEq Port]

/-- Clock machinery returns zero at all its own states. The accepting source label
carries the original field weight. -/
def clockWeight (input : Port) (u : ℕ) (w : State → F) :
    (TeamClocked.startup input u).State ⊕ TeamGuard.Phase State → F
  | .inr (.execute q) => w q
  | _ => 0

/-- The named clock wrapper produces the genuine field-valued sum at the chosen
source fuel limit, even for malformed physical inputs. -/
theorem clock_value [Fintype F] (input : Port) (u : ℕ) (src : StackCode Port State)
    (w : State → F) (start : State) (raw : Word) :
    let T := 2 * raw.length^u + 2 + TeamClocked.prepSteps u raw.length
    let P := TeamClocked.code input u src start
    let q := Sum.inl (TeamClocked.startup input u).body.entry
    let s := StackCompiler.labeledInput (TeamClocked.Port.user input) raw
    paths P (clockWeight input u w) T q s =
      paths src w (raw.length^u) start (StackCompiler.labeledInput input raw) := by
  classical
  intro T P q s
  have test (neg : State → Bool) : TeamStack.paths P (TeamClocked.negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (StackCompiler.labeledInput input raw) :=
    (TeamClocked.stack_run input u src neg start raw).2
  have hzero : TeamClocked.negative input u (fun _ : State => false) = fun _ => false := by
    funext z
    rcases z with _ | (_ | _ | _) <;> rfl
  rw [paths_eq_count_sum, paths_eq_count_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 ≠ v := Ne.symm hv
  let neg := fun z => decide (w z = v)
  have hneg : TeamClocked.negative input u neg = fun z => decide (clockWeight input u w z = v) := by
    funext z
    rcases z with _ | (_ | _ | _) <;> simp [TeamClocked.negative, TeamGuard.negative, clockWeight, neg, hv']
    exact decide_eq_decide.mpr Iff.rfl
  have htotal := test (fun _ => false)
  rw [hzero] at htotal
  have htest := test neg
  rw [hneg] at htest
  have h₁ := sign_difference P (fun z => decide (clockWeight input u w z = v)) T q s
  have h₂ := sign_difference src neg (raw.length^u) start (StackCompiler.labeledInput input raw)
  have hcount : count P (fun z => decide (clockWeight input u w z = v)) T q s =
      count src neg (raw.length^u) start (StackCompiler.labeledInput input raw) := by omega
  rw [hcount]

end FieldStack

end BorderVNP
end Computability
end OAI
end
