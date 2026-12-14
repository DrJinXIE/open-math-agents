-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0224x1
import OAI.Fused.B0023
import OAI.Fused.B0068
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Lean.Meta.Tactic.Apply
import OAI.Fused.B0095
import OAI.Fused.B0125
import OAI.Fused.B0096

-- SOURCE OAI.Computability.BorderVNP.CellExpressionCall
section
/-! # Calling binary address procedures with an enclosing loop environment

The caller frames the row, copies the environment, and runs a fixed procedure in its own
register bank. Returning its binary result to the row preserves the environment and every
previously emitted bit. This also applies when the procedure uses the same register for its
input and output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage VPVNP.RAMTape

variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A × B → C}

/-- Call a clean pair-input procedure on the row and environment and place its result on the row. -/
def pairCall (p : Procedure (pairCode ca cb) cc f) : Fragment IO :=
  let copyEnv := Fragment.copyWord (.inl IO.env) (.inr p.input)
  let packRow := Fragment.prepend (.inl IO.row) (.inr p.input)
  let call := (Fragment.plain (Structured.lower p.program)).mount (Sum.inr (α := IO))
  let ret := Fragment.moveWord (.inr p.output) (.inl IO.row)
  (copyEnv.seq (packRow.seq (call.seq ret))).hide

/-- A polynomial in the framed input length bounds the call, including register transfers. -/
def pairClock (p : Procedure (pairCode ca cb) cc f) : TimeBound :=
  32 * .variable + 32 + 10 * p.bound

private theorem io_set_row (row env out newRow : List Bool) :
    Function.update (io row env out) IO.row newRow = io newRow env out := by
  funext k; cases k <;> rfl

private theorem single_set {K : Type} [DecidableEq K] (k : K) (xs ys : List Bool) :
    Function.update (single k xs) k ys = single k ys := Function.update_idem ..

/-- Actual elementary steps, with empty private registers on both ends of the call. -/
theorem pairCall_run (p : Procedure (pairCode ca cb) cc f) (a : A) (b : B) (out : List Bool) :
    ∃ t ≤ (pairClock p).eval ((pairCode ca cb (a,b)).length+1),
      (pairCall p).Runs t (io (ca a) (cb b) out) (io (cc (f (a,b))) (cb b) out) := by
  let s₀ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (fun _ => [])
  let s₁ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (single p.input (cb b))
  let s₂ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.input (pairCode ca cb (a,b)))
  let s₃ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.output (cc (f (a,b))))
  let s₄ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (cc (f (a,b))) (cb b) out) (fun _ => [])
  obtain ⟨t₁, ht₁, h₁⟩ := Fragment.copyWord_run (src := Sum.inl IO.env) (dst := Sum.inr p.input)
    (by simp) s₀
  have e₁ : Function.update s₀ (.inr p.input) (s₀ (.inl .env)) = s₁ := Fragment.update_right ..
  rw [e₁] at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := Fragment.prepend_run (src := Sum.inl IO.row) (dst := Sum.inr p.input)
    (by simp) s₁
  have e₂ : Function.update (Function.update s₁ (.inl .row) []) (.inr p.input)
      (codeWord (s₁ (.inl .row)) ++ s₁ (.inr p.input)) = s₂ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (codeWord (ca a) ++ single p.input (cb b) p.input) = _
    rw [Fragment.update_left, io_set_row, Fragment.update_right, single_self, single_set]
    rfl
  rw [e₂] at h₂
  obtain ⟨v, hv, h⟩ := p.correct (a,b)
  obtain ⟨t₃, ht₃, h₃⟩ := Structured.run h
  let call := Fragment.plain (Structured.lower p.program)
  have hcall : (call.mount Sum.inr).Runs t₃ s₂ s₃ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain h₃)
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₄, ht₄, h₄⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl IO.row)
    (by simp) s₃ rfl
  have e₄ : Function.update (Function.update s₃ (.inr p.output) []) (.inl .row) (s₃ (.inr p.output)) = s₄ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (single p.output (cc (f (a,b))) p.output) = _
    rw [Fragment.update_right, single_set, single_nil, Fragment.update_left, single_self, io_set_row]
  rw [e₄] at h₄
  refine ⟨t₁+(t₂+(t₃+t₄)), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁
    (Fragment.runs_seq _ _ h₂ (Fragment.runs_seq _ _ hcall h₄)))⟩
  change t₁ ≤ 2*(7*(cb b).length+2*0+7) at ht₁
  change t₂ ≤ 2*(6*(ca a).length+5) at ht₂
  change t₄ ≤ 2*(4*(single p.output (cc (f (a,b))) p.output).length+3) at ht₄
  rw [single_self] at ht₄
  have hsize := p.size (a,b)
  simp only [pairClock, TimeBound.eval_add, TimeBound.eval_mul, TimeBound.eval_variable,
    TimeBound.eval_numeral, pairCode_length] at *
  omega

/-- Fixed-depth private expression evaluator, with binary result on the row register. -/
noncomputable def eval (d : ℕ) : Fragment IO := pairCall (Address.machine d).choose

/-- The time bound depends only on the fixed expression depth and the encoded input length. -/
noncomputable def evalClock (d : ℕ) : TimeBound := pairClock (Address.machine d).choose

/-- Evaluate the packed syntax tree in its original lexical environment. -/
theorem eval_run (d : ℕ) (e : CellSparse.NatExpr) (env : List ℕ) (out : List Bool)
    (hd : Address.depth e ≤ d) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d e,env)).length+1),
      (eval d).Runs t (io (Coding.code (Address.pack d e)) (Coding.code env) out)
        (io (e.eval env).bits (Coding.code env) out) := by
  have h := pairCall_run (Address.machine d).choose (Address.pack d e) env out
  rw [Address.eval_pack e env hd] at h
  exact h

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrivateProcedure
section
/-! # Calling a finite Boolean-stack procedure inside a private cell

The source branch and loop both consume their tested symbol. They lower directly
to the native returning pop instructions, preserving their exact operational
step counts. An isolated call moves the encoded input and output through a private
register bank and clears every scratch stack at return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.PrivateProcedure

open VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

variable {K : Type} [DecidableEq K]

/-- Compile a deterministic Boolean-stack program to a finite native instruction table. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => .ofRoutine (.push k b)
  | .seq p q => (lower p).followedBy (lower q)
  | .cases k p q r => .ofRoutine (Routine.popCase k (lower p).body (lower q).body (lower r).body)
  | .loop k p q => .ofRoutine (Routine.popLoop k (fun _ => true) (lower p).body (lower q).body)

/-- All source derivations lower to native returning stack traces with exactly the original clock. -/
theorem lower_runs {p : Program K} {s u : Store K} {t : ℕ} (h : Runs p s u t) :
    (lower p).Runs t s u := by
  induction h with
  | skip s => exact Routine.runs_ret s
  | push s k b => exact Routine.runs_push k b s
  | seq _ _ ih₁ ih₂ => rw [Nat.add_comm]; exact FiniteRoutine.Runs.followedBy ih₁ ih₂
  | cases_nil hs _ ih => exact Routine.runs_popCase_empty _ _ _ _ hs ih
  | cases_false hs _ ih => exact Routine.runs_popCase_false _ _ _ _ hs ih
  | cases_true hs _ ih => exact Routine.runs_popCase_true _ _ _ _ hs ih
  | @loop_nil k p q s hs => exact Routine.Runs.popLoop_empty k (fun _ => true) (lower p).body (lower q).body hs
  | @loop_false k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_false_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂
  | @loop_true k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_true_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f : A → B}

/-- Run the procedure using its own finite registers and replace one public argument word with its result. -/
def call (p : Procedure ea eb f) (port : K) : Fragment K :=
  let enter := Fragment.moveWord (.inl port) (.inr p.input)
  let body := (Fragment.plain (lower p.program)).mount (Sum.inr (α := K))
  let leave := Fragment.moveWord (.inr p.output) (.inl port)
  (enter.seq (body.seq leave)).hide

/-- The private invocation executes the source trace and spends at most eight
steps per input and output symbol plus twelve boundary steps for the two moves. -/
theorem call_runs (p : Procedure ea eb f) (port : K) {x y : List Bool} {c : ℕ}
    (h : Runs p.program (singletonStore p.input x) (singletonStore p.output y) c)
    (s : Stacks K) (hs : s port = x) :
    ∃ t ≤ c+8*x.length+8*y.length+12, (call p port).Runs t s (Function.update s port y) := by
  let cleared := Function.update s port []
  let s₀ : Stacks (K ⊕ p.K) := Sum.elim s (fun _ => [])
  let s₁ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.input x)
  let s₂ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.output y)
  let s₃ : Stacks (K ⊕ p.K) := Sum.elim (Function.update s port y) (fun _ => [])
  obtain ⟨t₁,ht₁,h₁⟩ := Fragment.moveWord_run (src := Sum.inl port) (dst := Sum.inr p.input) (by simp) s₀ rfl
  have e₁ : Function.update (Function.update s₀ (.inl port) []) (.inr p.input) (s₀ (.inl port)) = s₁ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (s port) = _
    rw [Fragment.update_left,Fragment.update_right,hs]
    rfl
  rw [e₁] at h₁
  let body := Fragment.plain (lower p.program)
  have h₂ : (body.mount Sum.inr).Runs c s₁ s₂ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain (lower_runs h))
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₃,ht₃,h₃⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl port) (by simp) s₂
    (Function.update_self ..)
  have hy : s₂ (.inr p.output) = y := by
    change singletonStore p.output y p.output = y
    rw [singletonStore,Function.update_self]
  have e₃ : Function.update (Function.update s₂ (.inr p.output) []) (.inl port) (s₂ (.inr p.output)) = s₃ := by
    rw [hy]
    dsimp only [s₂,s₃,cleared,singletonStore]
    rw [Fragment.update_right, Function.update_idem, Function.update_eq_self, Fragment.update_left, Function.update_idem]
  rw [e₃] at h₃
  refine ⟨t₁+(c+t₃), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁ (Fragment.runs_seq _ _ h₂ h₃))⟩
  change t₁ ≤ 2*(4*(s port).length+3) at ht₁
  rw [hs] at ht₁
  rw [hy] at ht₃
  omega

/-- An isolated compiled call has a polynomial clock evaluated at the original input length. -/
noncomputable def clock (p : Procedure ea eb f) : Polynomial ℕ := 16*Polynomial.X + 9*p.bound + 12

/-- The source procedure guarantee implies a total native run and a polynomial
bound, with all caller stacks except the argument preserved verbatim. -/
theorem call_run (p : Procedure ea eb f) (port : K) (a : A) (s : Stacks K) (hs : s port = ea a) :
    ∃ t ≤ (clock p).eval (ea a).length, (call p port).Runs t s (Function.update s port (eb (f a))) := by
  obtain ⟨c,hc,hr⟩ := p.runs a
  obtain ⟨t,ht,he⟩ := call_runs p port hr s hs
  refine ⟨t,?_,he⟩
  have := p.output_length_le a
  simp only [clock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  omega

end CellMacro.Generator.PrivateProcedure

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFCost
section
/-! # Input-specific execution time of private Boolean-stack subroutines

The polynomial bundled with a procedure bounds every input of the specified length.
For the cell compiler, composition is charged at the actual intermediate words and only
the selected branch is executed. These bounds refer to runs of the installed program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f g : A → B}

/-- A clean execution of a procedure on one particular encoded input. -/
abbrev Ticks (p : Procedure ea eb f) (a : A) (t : ℕ) : Prop :=
  Runs p.program (singletonStore p.input (ea a)) (singletonStore p.output (eb (f a))) t

private theorem exists_ticks (p : Procedure ea eb f) (a : A) : ∃ t, Ticks p a t := by
  obtain ⟨t,_,ht⟩ := p.runs a
  exact ⟨t,ht⟩

/-- Actual number of finite-program transitions on this specific input. -/
noncomputable def cost (p : Procedure ea eb f) (a : A) : ℕ := by
  classical
  exact Nat.find (exists_ticks p a)

/-- The input-specific clock always comes with a clean operational derivation. -/
theorem ticks_cost (p : Procedure ea eb f) (a : A) : Ticks p a (cost p a) := by
  classical
  exact Nat.find_spec (exists_ticks p a)

/-- Any derived operational run is an upper bound for the input-specific clock. -/
theorem cost_le_of_ticks (p : Procedure ea eb f) {a : A} {t : ℕ} (h : Ticks p a t) : cost p a ≤ t := by
  classical
  exact Nat.find_min' (exists_ticks p a) h

/-- The declared worst-case polynomial remains available for genuinely small primitive inputs. -/
theorem cost_le_bound (p : Procedure ea eb f) (a : A) : cost p a ≤ p.bound.eval (ea a).length := by
  obtain ⟨t,ht,run⟩ := p.runs a
  exact (cost_le_of_ticks p run).trans ht

/-- Reuse the identical finite program on a single specified argument. The polynomial
certificate is the constant true time of this input. This permits reusing checked wrapper
bounds locally while charging the actual length of every intermediate word. -/
noncomputable def atInput (p : Procedure ea eb f) (a : A) :
    Procedure (fun _ : Unit => ea a) (fun _ : Unit => eb (f a)) (id : Unit → Unit) where
  K := p.K
  finiteK := p.finiteK
  decideK := p.decideK
  input := p.input
  output := p.output
  program := p.program
  bound := Polynomial.C (cost p a)
  runs _ := ⟨cost p a, by simp, ticks_cost p a⟩

/-- Rewriting the denotation leaves the installed procedure and exact clock untouched. -/
@[simp] theorem cost_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = g a) (a : A) :
    cost (p.congrFun h) a = cost p a := by
  apply le_antisymm
  · apply cost_le_of_ticks
    change Runs p.program _ (singletonStore p.output (eb (g a))) _
    rw [← h a]
    exact ticks_cost p a
  · apply cost_le_of_ticks
    have ht := ticks_cost (p.congrFun h) a
    change Runs p.program _ (singletonStore p.output (eb (g a))) _ at ht
    rwa [← h a] at ht

/-- The actual word produced by the first procedure is what the composition copies.
All other transition counts add. -/
theorem cost_comp {C : Type} {ec : C → List Bool} {g : B → C} (q : Procedure eb ec g)
    (p : Procedure ea eb f) (a : A) :
    cost (q.comp p) a ≤ cost q (f a) + (4*(eb (f a)).length+2) + cost p a := by
  have hp := (ticks_cost p a).relabel (joinLeft p.K q.K) (fun _ => [])
  have hq := (ticks_cost q (f a)).relabel (joinRight p.K q.K) (fun _ => [])
  simp only [overlay_singleton] at hp hq
  have move := moveWord_runs (K := p.K ⊕ (q.K ⊕ Unit)) (Sum.inl p.output) (Sum.inr (Sum.inl q.input))
    (Sum.inr (Sum.inr ())) (by simp) (by simp) (by simp) (eb (f a))
  exact cost_le_of_ticks (q.comp p) (Runs.seq hp (Runs.seq move hq))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Ticks
  cost
  ticks_cost
  cost_le_of_ticks
  cost_le_bound
  atInput
  cost_congrFun
  cost_comp)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFPairCost
section
/-! # Actual costs of fixed Boolean-stack pairing and projections

Repricing a subprocedure on one input leaves its finite program identical. The installed
pair compiler consequently has an affine bound in the input length and the two real
subroutine times. Composition copies only the actual intermediate word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
  {f : A → B} {g : A → C}

/-- An actual clean execution bounds the number of bits appearing on its output port. -/
theorem output_length_le_cost (p : Procedure ea eb f) (a : A) :
    (eb (f a)).length ≤ (ea a).length + p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases same : p.output = p.input
  · simpa only [same,Function.update_self] using h
  · simp only [Function.update_of_ne same,List.length_nil,Nat.zero_add] at h
    omega

/-- Calling the first component of a pair while the second word is retained in place
charges the original runtime, the decoded input and the returned word. -/
theorem cost_left (p : Procedure ea eb f) (ec : C → List Bool) (x : A × C) :
    (p.left ec).cost x ≤ 14*(prodCode ea ec x).length+8*p.cost x.1+11 := by
  obtain ⟨t,ht,run⟩ := ((p.atInput x.1).left (fun _ : Unit => ec x.2)).runs ((),())
  apply ((p.left ec).cost_le_of_ticks run).trans
  change t ≤ (Polynomial.C 14*Polynomial.X + Polynomial.C 8*Polynomial.C (p.cost x.1)+Polynomial.C 11).eval
    (prodCode ea ec x).length at ht
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using ht

private theorem cost_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (swap ea eb).cost x ≤ 7*(prodCode ea eb x).length+11 := by
  apply ((swap ea eb).cost_le_bound x).trans
  change (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ ≤ _
  simp

/-- Acting separately on two words by the native split, swap, and join routines pays an
affine amount in the original word lengths and the two particular executions. -/
theorem cost_parallel {D : Type} {ed : D → List Bool} {h : C → D}
    (p : Procedure ea eb f) (q : Procedure ec ed h) (a : A) (c : C) :
    (p.parallel q).cost (a,c) ≤ 1000*((ea a).length+(ec c).length+p.cost a+q.cost c+1) := by
  unfold parallel
  rw [cost_congrFun]
  have hl := cost_left p ec (a,c)
  have hm := cost_comp (swap eb ec) (p.left ec) (a,c)
  have hr := cost_comp (q.left eb) ((swap eb ec).comp (p.left ec)) (a,c)
  have hs := cost_comp (swap ed eb) ((q.left eb).comp ((swap eb ec).comp (p.left ec))) (a,c)
  have hsl := cost_swap eb ec (f a,c)
  have hsr := cost_swap ed eb (h c,f a)
  have hrl := cost_left q eb (c,f a)
  have ha := output_length_le_cost p a
  have hc := output_length_le_cost q c
  simp only [prodCode,pairBits_length,Function.comp_apply,Prod.swap_prod_mk] at *
  omega

/-- The two real invocations plus the finite pairing wrapper have linear total cost. -/
theorem cost_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).cost a ≤ 10^9*(p.cost a+q.cost a+(ea a).length+1) := by
  unfold pair
  apply (cost_comp _ _ a).trans
  have hp := cost_parallel p q a a
  have hd := (duplicate ea).cost_le_bound a
  change _ ≤ (Polynomial.C 14*Polynomial.X+Polynomial.C 8).eval _ at hd
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at hd
  simp only [prodCode,pairBits_length]
  omega

/-- Identity returns its input immediately. -/
theorem cost_identity (ea : A → List Bool) (a : A) : (identity ea).cost a ≤ 1 := by
  simpa [identity] using (identity ea).cost_le_bound a

/-- Copying out the first component and clearing the second costs linearly many transitions. -/
theorem cost_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (first ea eb).cost x ≤ 16*((prodCode ea eb x).length+1) := by
  apply ( (first ea eb).cost_le_bound x).trans
  simp only [first,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- A second-component projection swaps the actual pair and copies its actual swapped encoding. -/
theorem cost_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (second ea eb).cost x ≤ 64*((prodCode ea eb x).length+1) := by
  unfold second
  rw [cost_congrFun]
  apply (cost_comp _ _ x).trans
  have hf := cost_first eb ea x.swap
  have hs := (swap ea eb).cost_le_bound x
  simp only [swap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at *
  omega

/-- A constant word is printed after clearing the actual argument word. -/
theorem cost_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    (constant ea eb b).cost a ≤ 16*((ea a).length+(eb b).length+1) := by
  apply ( (constant ea eb b).cost_le_bound a).trans
  simp only [constant,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Concatenating the two encoded words costs linearly many transitions. -/
theorem cost_append (x : List Bool × List Bool) :
    append.cost x ≤ 16*((prodCode id id x).length+1) := by
  apply ( append.cost_le_bound x).trans
  simp only [append,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Reinterpreting the domain of a procedure preserves each individual running time. -/
@[simp] theorem cost_precompose (p : Procedure ea eb f) (h : C → A) (c : C) :
    (p.precompose h).cost c = p.cost (h c) := by
  apply le_antisymm
  · exact cost_le_of_ticks _ (p.ticks_cost (h c))
  · exact cost_le_of_ticks _ ((p.precompose h).ticks_cost c)

/-- Changing only the proof of the input and output encodings has no operational charge. -/
@[simp] theorem cost_congrEncoding (p : Procedure ea eb f) {ea' : A → List Bool} {eb' : B → List Bool}
    (ha : ∀ a, ea a = ea' a) (hb : ∀ b, eb b = eb' b) (a : A) :
    (p.congrEncoding ha hb).cost a = p.cost a := by
  have iff (t : ℕ) : (p.congrEncoding ha hb).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program (singletonStore p.input (ea' a)) (singletonStore p.output (eb' (f a))) t ↔ _
    rw [← ha a,← hb (f a)]
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.congrEncoding ha hb).ticks_cost a)))

/-- Reinterpreting a mathematical result with the same exact output word costs nothing. -/
@[simp] theorem cost_result (p : Procedure ea eb f) (h : ∀ a, eb (f a) = ec (g a)) (a : A) :
    (p.result h).cost a = p.cost a := by
  have iff (t : ℕ) : (p.result h).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program _ (singletonStore p.output (ec (g a))) t ↔ _
    rw [← h a]
    rfl
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.result h).ticks_cost a)))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  output_length_le_cost
  cost_left
  cost_parallel
  cost_pair
  cost_identity
  cost_first
  cost_second
  cost_constant
  cost_append
  cost_precompose
  cost_congrEncoding
  cost_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFMeter
section
/-! # Actual input, output, and running costs of a cell compiler subroutine

A composition only moves the intermediate word produced on this input. Charging
its length beside the operational time lets fixed command constructors add these
quantities without evaluating a worst-case clock at another worst-case clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f f' : A → B} {g : B → C}

/-- Input-specific operational cost together with the lengths of the two words
physically handled by the caller. -/
noncomputable def meter (p : Procedure ea eb f) (a : A) :=
  p.cost a + (ea a).length + (eb (f a)).length + 1

/-- The measured clean run fits in the charge for the procedure on that input. -/
theorem cost_le_meter (p : Procedure ea eb f) (a : A) : p.cost a ≤ meter p a := by
  unfold meter; omega

/-- The input and output words, with one separator, fit in the charge. -/
theorem words_le_meter (p : Procedure ea eb f) (a : A) :
    (ea a).length + (eb (f a)).length + 1 ≤ meter p a := by unfold meter; omega

/-- Changing the mathematical presentation of the same output changes no cost. -/
@[simp] theorem meter_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = f' a) (a : A) :
    meter (p.congrFun h) a = meter p a := by
  simp only [meter,cost_congrFun,h]

/-- A sequential call pays the two actual child charges and a linear copy of the
particular intermediate word. -/
theorem meter_comp (q : Procedure eb ec g) (p : Procedure ea eb f) (a : A) :
    meter (q.comp p) a ≤ 6*(meter p a + meter q (f a)) := by
  have h := cost_comp q p a
  simp only [meter,Function.comp_apply]
  omega

/-- The identity program already has a single native step. -/
theorem meter_identity (ea : A → List Bool) (a : A) :
    meter (identity ea) a ≤ 2*((ea a).length+1) := by
  have h := (identity ea).cost_le_bound a
  change _ ≤ (1 : Polynomial ℕ).eval _ at h
  simp only [Polynomial.eval_one] at h
  simp only [meter,id_eq]
  omega

/-- Printing a constant clears the actual input and writes its fixed output. -/
theorem meter_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    meter (constant ea eb b) a ≤ 3*((ea a).length+(eb b).length+1) := by
  have h := (constant ea eb b).cost_le_bound a
  change _ ≤ (Polynomial.C 2*Polynomial.X+Polynomial.C ((eb b).length+2)).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [meter]; omega

/-- Projection parses the first quoted field and clears the trailing field. -/
theorem meter_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (first ea eb) x ≤ 10*((prodCode ea eb x).length+1) := by
  have h := (first ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 7).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length]
  omega

/-- Swapping a pair only parses and requotes its component words. -/
theorem meter_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (swap ea eb) x ≤ 20*((prodCode ea eb x).length+1) := by
  have h := (swap ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap]
  omega

/-- The second projection is the installed swap followed by the first projection. -/
theorem meter_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (second ea eb) x ≤ 300*((prodCode ea eb x).length+1) := by
  unfold second
  rw [meter_congrFun]
  apply (meter_comp _ _ x).trans
  have h := meter_first eb ea x.swap
  have s := meter_swap ea eb x
  simp only [prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at h s ⊢
  omega

/-- Concatenating two raw words has linear operational and framing cost. -/
theorem meter_append (x : List Bool × List Bool) :
    meter append x ≤ 16*((prodCode id id x).length+1) := by
  have h := append.cost_le_bound x
  change _ ≤ (Polynomial.C 11*Polynomial.X+Polynomial.C 8).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,id_eq] at h
  simp only [meter,prodCode,pairBits_length,id_eq,List.length_append]
  omega

/-- Viewing the source through a fixed function preserves the original bit-level program. -/
@[simp] theorem meter_precompose {D : Type} (p : Procedure ea eb f) (q : D → A) (a : D) :
    meter (p.precompose q) a = meter p (q a) := by
  have h : (p.precompose q).cost a = p.cost (q a) := by
    exact le_antisymm ((p.precompose q).cost_le_of_ticks (p.ticks_cost (q a)))
      (p.cost_le_of_ticks ((p.precompose q).ticks_cost a))
  simp only [meter,h]

/-- Changing the mathematical result while retaining the exact same encoded word
preserves the actual charge. -/
@[simp] theorem meter_result {u : A → C} (p : Procedure ea eb f)
    (h : ∀ a, eb (f a) = ec (u a)) (a : A) :
    meter (p.result h) a = meter p a := by
  have hk : (p.result h).cost a = p.cost a := by
    apply le_antisymm
    · apply cost_le_of_ticks
      change Runs p.program _ (singletonStore p.output (ec (u a))) _
      rw [← h a]
      exact p.ticks_cost a
    · apply cost_le_of_ticks
      have hp := (p.result h).ticks_cost a
      change Runs p.program _ (singletonStore p.output (ec (u a))) _ at hp
      rwa [← h a] at hp
  simp only [meter,hk,h]

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter
  cost_le_meter
  words_le_meter
  meter_congrFun
  meter_comp
  meter_identity
  meter_constant
  meter_first
  meter_swap
  meter_second
  meter_append
  meter_precompose
  meter_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFPolynomialDegree
section
/-! # Polynomial clocks of the concrete stack library

A procedure's certified clock can be used at the exact input length when the primitive already
has sufficiently small degree. The tactic below unfolds the actual clock, and constructs an
ordinary kernel proof using Mathlib's degree inequalities. Memoization avoids re-proving the
same polynomial estimate for repeated subroutines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- Evaluate a fixed nonnegative clock with its own coefficient sum and degree. -/
theorem clock_eval_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1*(n+1)^p.natDegree := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum,one_pow,Nat.mul_one,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (by omega) (p.le_natDegree_of_mem_supp i hi))

/-- An actual run bound at an explicit certified clock degree. -/
theorem cost_pow {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (p : Procedure ea eb f) (a : α) {d : ℕ} (h : p.bound.natDegree ≤ d) :
    p.cost a ≤ p.bound.eval 1*((ea a).length+1)^d :=
  (p.cost_le_bound a).trans ((clock_eval_pow ..).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) h)))

namespace DegreeCertificate

private theorem add (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p+q).natDegree ≤ max i j := (Polynomial.natDegree_add_le p q).trans (max_le_max h k)

private theorem mul (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p*q).natDegree ≤ i+j := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h k)

private theorem comp (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p.comp q).natDegree ≤ i*j := Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul h k)

private theorem power (p : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) :
    (p^j).natDegree ≤ j*i := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j h)

private theorem c (k : ℕ) : (Polynomial.C k).natDegree ≤ 0 := (Polynomial.natDegree_C _).le

private theorem x : (Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := Polynomial.natDegree_X.le

private theorem numeral (k : ℕ) : (k : Polynomial ℕ).natDegree ≤ 0 := by simp

open Lean Meta Elab Tactic

private def isC (e : Expr) : Bool := e.getAppArgs.any fun a => a.isAppOf ``Polynomial.C

private partial def headClock (e : Expr) : MetaM Expr := do
  let t := e.consumeMData.headBeta
  if isC t || [``Polynomial.X,``HAdd.hAdd,``HMul.hMul,``Polynomial.comp,``HPow.hPow,``OfNat.ofNat].any
      (fun n => t.isAppOf n) then return t
  if let .proj .. := t then
    if let some u ← reduceProj? t then return ← headClock u
  if let .letE _ _ v b _ := t then return ← headClock (b.instantiate1 v)
  if let some u ← unfoldDefinition? t (ignoreTransparency := true) then return ← headClock u
  throwError "expected a certified clock formed from natural polynomials, encountered {t.getAppFn}"

private partial def derive (e : Expr) (cache : IO.Ref (Std.HashMap Expr (Nat × Expr))) :
    MetaM (Nat × Expr) := do
  if let some h := (← cache.get)[e]? then return h
  let t ← headClock e
  let as := t.getAppArgs
  let h ← if isC t then pure (0, mkApp (mkConst ``c) as.back!)
    else if t.isAppOf ``Polynomial.X then pure (1, mkConst ``x)
    else if t.isAppOf ``OfNat.ofNat then pure (0, mkApp (mkConst ``numeral) as[1]!)
    else do
      let a := as[as.size-2]!
      let b := as.back!
      let (i, hi) ← derive a cache
      if t.isAppOf ``HPow.hPow then
        let some j ← getNatValue? b | throwError "expected a constant polynomial exponent"
        pure (j*i,mkAppN (mkConst ``power) #[a,mkNatLit i,b,hi])
      else
        let (j,hj) ← derive b cache
        let (v,decl) := if t.isAppOf ``HAdd.hAdd then (max i j,``add)
          else if t.isAppOf ``HMul.hMul then (i+j,``mul) else (i*j,``comp)
        pure (v,mkAppN (mkConst decl) #[a,b,mkNatLit i,mkNatLit j,hi,hj])
  cache.modify fun m => m.insert e h
  return h

/-- Prove a numeric upper bound on the degree of a concrete stack-program clock. -/
elab (name := cqfDegree) "cqf_degree" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← g.getType
  let some (_,lhs,rhs) := t.le? | throwError "expected a degree inequality"
  unless lhs.isAppOf ``Polynomial.natDegree do throwError "expected a polynomial degree on the left"
  let e := lhs.getAppArgs.back!
  let cache ← IO.mkRef {}
  let (d,proof) ← derive e cache
  let some target ← getNatValue? rhs | throwError "expected a numerical upper bound"
  if d > target then throwError "certified structural degree is {d}; requested {target}"
  let result ← if d == target then pure proof else do
    let small := mkAppN t.getAppFn (t.getAppArgs.set! (t.getAppArgs.size-2) (mkNatLit d))
    let h ← mkDecideProof small
    pure (mkAppN (mkConst ``Nat.le_trans) #[lhs,mkNatLit d,rhs,proof,h])
  g.assign result
  replaceMainGoal []

end DegreeCertificate
end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  clock_eval_pow
  cost_pow)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFIterationCost
section
/-! # Actual cost of bounded iteration in the private packet compiler

One unary loop token pays one dispatch and one invocation of the body. The
two moves into and out of the fixed in-place register are charged at the
lengths of the *actual* intermediate values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type} {ea : α → List Bool} {f : α → α}

/-- Reusing a designated argument register incurs two linear word moves in addition to the native call. -/
theorem cost_inplace (p : Procedure ea ea f) (a : α) :
    p.inplace.cost a ≤ p.cost a + 4*(ea a).length + 4*(ea (f a)).length + 4 := by
  have h₁ := moveWord_runs (Sum.inr 0 : p.K ⊕ Fin 2) (Sum.inl p.input) (Sum.inr 1) (by simp) (by simp) (by simp) (ea a)
  have h₂ := (p.ticks_cost a).relabel (leftEmbed p.K (Fin 2)) (fun _ => [])
  simp only [overlay_singleton] at h₂
  have h₃ := moveWord_runs (Sum.inl p.output : p.K ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1) (by simp) (by simp) (by simp) (ea (f a))
  exact (p.inplace.cost_le_of_ticks (Runs.seq h₁ (Runs.seq h₂ h₃))).trans (by omega)

private theorem loop_clock {L : Type} [DecidableEq L] (p : Procedure ea ea f)
    (he : p.output=p.input) (k : L) (n : ℕ) (a : α) (C : ℕ)
    (hC : ∀ i<n, p.cost ((f^[i]) a) ≤ C) (s : Store L) (hs : s k=List.replicate n true) :
    ∃ c ≤ n*(C+1)+1, Runs (.loop (Sum.inr k) (p.program.relabel Sum.inl) (p.program.relabel Sum.inl))
        (sumStore (singletonStore p.input (ea a)) s)
        (sumStore (singletonStore p.input (ea ((f^[n]) a))) (Function.update s k [])) c := by
  induction n generalizing a s with
  | zero =>
    have hu : Function.update s k [] = s := by
      change s k = [] at hs
      rw [← hs,Function.update_eq_self]
    rw [Function.iterate_zero_apply,hu]
    exact ⟨1,by simp,Runs.loop_nil hs⟩
  | succ n ih =>
    let t := Function.update s k (List.replicate n true)
    obtain ⟨ct,hct,rest⟩ := ih (f a) (fun i hi => by simpa only [Function.iterate_succ_apply] using hC (i+1) (by omega))
      t (Function.update_self ..)
    have one := p.ticks_cost a
    change Runs p.program _ (singletonStore p.output _) _ at one
    rw [he] at one
    have body := one.left t
    have head : sumStore (singletonStore p.input (ea a)) s (Sum.inr k)=true::List.replicate n true := by
      simpa only [sumStore_right,List.replicate_succ] using hs
    have run := Runs.loop_true head (by simpa only [sumStore_update_right] using body) rest
    refine ⟨ct+p.cost a+1,?_,?_⟩
    · have h := hC 0 (by omega)
      rw [Function.iterate_zero_apply] at h
      rw [Nat.succ_mul]
      omega
    · simpa only [t,Function.update_idem,Function.iterate_succ_apply] using run

private theorem move_on_bank {K : Type} [DecidableEq K] (a b z : K) (hab : a≠b) (haz : a≠z) (hbz : b≠z)
    (s : Store K) (hz : s z = []) (hb : s b = []) :
    Runs (moveWord a b z) s (Function.update (Function.update s a []) b (s a)) (4*(s a).length+2) := by
  let t := Function.update (Function.update s a []) z (s a).reverse
  have h₁ : Runs (reverseMove a z) s t (2*(s a).length+1) := by simpa [t,hz] using reverseMove_runs a z haz s
  have h₂ := reverseMove_runs z b hbz.symm t
  have htz : t z = (s a).reverse := Function.update_self ..
  have htb : t b = [] := by simp [t,hbz,Ne.symm hab,hb]
  rw [htz,htb,List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have he : Function.update t z [] = Function.update s a [] := by
    dsimp [t]
    rw [Function.update_idem]
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne haz.symm,hz]
  rw [he] at h₂
  have hh := Runs.seq h₁ h₂
  unfold moveWord
  rw [← show 2*(s a).length+1+(2*(s a).length+1) = 4*(s a).length+2 by omega]
  exact hh

/-- Charge the actual body on the orbit visited by the installed iterator. The
size invariant in its type can use any growth polynomial. Only visited lengths
and costs enter the displayed estimate. -/
theorem cost_iterate (p : Procedure ea ea f) (q : Polynomial ℕ)
    (growth : ∀ n a i, i ≤ n → (ea ((f^[i]) a)).length ≤ q.eval (n+(ea a).length))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i ≤ n, (ea ((f^[i]) a)).length ≤ L)
    (hC : ∀ i < n, p.cost ((f^[i]) a) ≤ C) :
    (p.iterate q growth).cost (n,a) ≤ n*(C+8*L+5)+7*n+4*(ea a).length+9 := by
  let r := p.inplace
  let s : Store (r.K ⊕ Fin 4) := singletonStore (.inr 0) (prodCode unaryCode ea (n,a))
  let u : Store (r.K ⊕ Fin 4) := Function.update (singletonStore (.inr 0) (ea a)) (.inr 1) (List.replicate n true)
  let v := sumStore (singletonStore r.input (ea a)) (singletonStore (1 : Fin 4) (List.replicate n true))
  have parse : Runs (unquoteMove (.inr 0) (.inr 1) (.inr 2) (.inr 3)) s u (7*n+6) := by
    have run := unquoteMove_runs (Sum.inr 0 : r.K ⊕ Fin 4) (.inr 1) (.inr 2) (.inr 3)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (List.replicate n true) (ea a) s
      (by simp [s,singletonStore,prodCode,pairBits,unaryCode]) (by simp [s,singletonStore]) (by simp [s,singletonStore])
    have h₁ : s (.inr 1) = [] := by simp [s,singletonStore]
    rw [h₁,List.append_nil,List.length_replicate] at run
    simpa only [s,u,singletonStore,Function.update_idem] using run
  have move : Runs (moveWord (.inr 0) (.inl r.input) (.inr 2)) u v (4*(ea a).length+2) := by
    have h := move_on_bank (Sum.inr 0 : r.K ⊕ Fin 4) (.inl r.input) (.inr 2) (by simp) (by simp) (by simp)
      u (by simp [u,singletonStore]) (by simp [u,singletonStore])
    have h₀ : u (.inr 0) = ea a := by simp [u,singletonStore]
    rw [h₀] at h
    convert h using 1
    funext j
    cases j with
    | inl k => by_cases hk : k=r.input <;> simp [v,u,singletonStore,Function.update,hk]
    | inr i => fin_cases i <;> simp [v,u,singletonStore,Function.update]
  have hb (i : ℕ) (hi : i < n) : r.cost ((f^[i]) a) ≤ C+8*L+4 := by
    apply (cost_inplace p _).trans
    have h₀ := hL i hi.le
    have h₁ := hL (i+1) hi
    rw [Function.iterate_succ_apply'] at h₁
    have := hC i hi
    omega
  obtain ⟨cl,hcl,loop⟩ := loop_clock r rfl (1 : Fin 4) n a _ hb (singletonStore 1 (List.replicate n true)) (by simp [singletonStore])
  have final : sumStore (singletonStore r.input (ea ((f^[n]) a)))
      (Function.update (singletonStore (1 : Fin 4) (List.replicate n true)) 1 []) =
      singletonStore (Sum.inl r.input) (ea ((f^[n]) a)) := by
    rw [sumStore_singleton_left]
    congr 1
    funext k
    fin_cases k <;> simp [singletonStore,Function.update]
  rw [final] at loop
  apply ((p.iterate q growth).cost_le_of_ticks (a := (n,a)) (Runs.seq parse (Runs.seq move loop))).trans
  rw [show C+8*L+4+1 = C+8*L+5 by omega] at hcl
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_inplace
  cost_iterate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFMeterPair
section
/-! # Charging a quoted pair at its actual component words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : A → C}

/-- Pairing subroutine results only changes the constant in their summed charge. -/
theorem meter_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).meter a ≤ 2*10^9*(p.meter a + q.meter a) := by
  have h := cost_pair p q a
  simp only [meter,prodCode,pairBits_length]
  omega

/-- The code of a pair fits within twice the two source charges. -/
theorem pair_words_le (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (prodCode eb ec (f a,g a)).length+1 ≤ 2*(p.meter a+q.meter a) := by
  simp only [prodCode,pairBits_length,meter]
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_pair
  pair_words_le)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFPrimitiveCosts
section
/-! # Certified clock degrees of scalar and list primitives for the cell printer

These exponents are upper bounds obtained from the installed stack programs. The coefficient
is the sum of the coefficients of the corresponding certified polynomial clock. Input lengths
are those of the actual words supplied to each primitive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type}

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Actual clean-run time for `binaryAdd` at degree 8 of its input encoding length. -/
theorem cost_binaryAdd (x : ℕ × ℕ) :
    binaryAdd.cost x ≤ binaryAdd.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^8 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binarySub` at degree 8 of its input encoding length. -/
theorem cost_binarySub (x : ℕ × ℕ) :
    binarySub.cost x ≤ binarySub.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^8 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryMul` at degree 9 of its input encoding length. -/
theorem cost_binaryMul (x : ℕ × ℕ) :
    binaryMul.cost x ≤ binaryMul.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryEq` at degree 16 of its input encoding length. -/
theorem cost_binaryEq (x : ℕ × ℕ) :
    binaryEq.cost x ≤ binaryEq.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^16 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryLe` at degree 4 of its input encoding length. -/
theorem cost_binaryLe (x : ℕ × ℕ) :
    binaryLe.cost x ≤ binaryLe.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `binaryLt` at degree 4 of its input encoding length. -/
theorem cost_binaryLt (x : ℕ × ℕ) :
    binaryLt.cost x ≤ binaryLt.bound.eval 1*((prodCode Nat.bits Nat.bits x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `unaryToBits` at degree 2 of its input encoding length. -/
theorem cost_unaryToBits (x : ℕ) :
    unaryToBits.cost x ≤ unaryToBits.bound.eval 1*((unaryCode x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `clippedUnary` at degree 9 of its input encoding length. -/
theorem cost_clippedUnary (x : ℕ × ℕ) :
    clippedUnary.cost x ≤ clippedUnary.bound.eval 1*((prodCode unaryCode Nat.bits x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listHead` at degree 1 of its input encoding length. -/
theorem cost_listHead (ea : α → List Bool) (d : α) (x : List α) :
    (listHead ea d).cost x ≤ (listHead ea d).bound.eval 1*((listCode ea x).length+1)^1 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listTail` at degree 1 of its input encoding length. -/
theorem cost_listTail (ea : α → List Bool) (x : List α) :
    (listTail ea).cost x ≤ (listTail ea).bound.eval 1*((listCode ea x).length+1)^1 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listGet` at degree 9 of its input encoding length. -/
theorem cost_listGet (ea : α → List Bool) (d : α) (x : ℕ × List α) :
    (listGet ea d).cost x ≤ (listGet ea d).bound.eval 1*((prodCode Nat.bits (listCode ea) x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listDrop` at degree 9 of its input encoding length. -/
theorem cost_listDrop (ea : α → List Bool) (x : ℕ × List α) :
    (listDrop ea).cost x ≤ (listDrop ea).bound.eval 1*((prodCode Nat.bits (listCode ea) x).length+1)^9 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listLength` at degree 4 of its input encoding length. -/
theorem cost_listLength (ea : α → List Bool) (d : α) (x : List α) :
    (listLength ea d).cost x ≤ (listLength ea d).bound.eval 1*((listCode ea x).length+1)^4 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listReverse` at degree 2 of its input encoding length. -/
theorem cost_listReverse (ea : α → List Bool) (d : α) (x : List α) :
    (listReverse ea d).cost x ≤ (listReverse ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listRevAppend` at degree 2 of its input encoding length. -/
theorem cost_listRevAppend (ea : α → List Bool) (d : α) (x : List α × List α) :
    (listRevAppend ea d).cost x ≤ (listRevAppend ea d).bound.eval 1*((prodCode (listCode ea) (listCode ea) x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

/-- Actual clean-run time for `listUnaryLength` at degree 2 of its input encoding length. -/
theorem cost_listUnaryLength (ea : α → List Bool) (d : α) (x : List α) :
    (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).cost x ≤ (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by cqf_degree)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_binaryAdd
  cost_binarySub
  cost_binaryMul
  cost_binaryEq
  cost_binaryLe
  cost_binaryLt
  cost_unaryToBits
  cost_clippedUnary
  cost_listHead
  cost_listTail
  cost_listGet
  cost_listDrop
  cost_listLength
  cost_listReverse
  cost_listRevAppend
  cost_listUnaryLength)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFMeasured
section
/-! # Uniform constants for actual cell-printer calls

The parameter `s` measures the particular input and intermediate words of a family of
calls. Keeping it fixed across a composition adds their costs without multiplying degrees.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {I A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : B → C}

/-- A single fixed coefficient bounds every actual call in this family. -/
def Measured (s : I → ℕ) (d : ℕ) (p : Procedure ea eb f) (arg : I → A) : Prop :=
  ∃ K : ℕ, ∀ x, p.meter (arg x) ≤ K*(s x+1)^d

/-- The output word grows by at most one bit per transition in the actual clean run. -/
theorem output_le_cost (p : Procedure ea eb f) (a : A) : (eb (f a)).length ≤ (ea a).length+p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases he : p.output = p.input
  · simpa only [he,Function.update_self] using h
  · simp only [Function.update_of_ne he,List.length_nil,Nat.zero_add] at h
    omega

/-- Bound the full call charge, including input and output lengths, at the degree of the
concrete primitive applied to its actual input encoding. -/
theorem Measured.of_degree (s : I → ℕ) (d : ℕ) (hd : 0 < d) (p : Procedure ea eb f) (arg : I → A)
    (hg : p.bound.natDegree ≤ d) {H : ℕ} (hlen : ∀ x, (ea (arg x)).length+1 ≤ H*(s x+1)) :
    Measured s d p arg := by
  refine ⟨(2*p.bound.eval 1+2)*H^d,fun x => ?_⟩
  have h := p.cost_pow (arg x) hg
  have ho := output_le_cost p (arg x)
  let n := (ea (arg x)).length
  have hbase : n+1 ≤ (n+1)^d := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.zero_lt_succ n) (show 1 ≤ d from hd))
  have hsize := Nat.pow_le_pow_left (hlen x) d
  rw [Nat.mul_pow] at hsize
  have hscaled := Nat.mul_le_mul_left (2*p.bound.eval 1+2) hsize
  rw [Nat.add_mul,Nat.mul_assoc] at hscaled
  unfold meter
  dsimp only [n] at hbase
  rw [Nat.mul_assoc]
  have hh : 2*(p.bound.eval 1*((ea (arg x)).length+1)^d) + 2*((ea (arg x)).length+1)^d ≤
      (2*p.bound.eval 1+2)*(H^d*(s x+1)^d) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hscaled
  omega

/-- Two installed calls with the same physical size parameter preserve their clock degree. -/
theorem Measured.comp {s : I → ℕ} {d : ℕ} (p : Procedure ea eb f) (q : Procedure eb ec g)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q (fun x => f (arg x))) :
    Measured s d (q.comp p) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨6*(P+Q),fun x => (meter_comp q p (arg x)).trans ?_⟩
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Capturing two computed fields shares the clock degree of the two subcalls. -/
theorem Measured.pair {s : I → ℕ} {d : ℕ} {h : A → C} (p : Procedure ea eb f) (q : Procedure ea ec h)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q arg) :
    Measured s d (p.pair q) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨(2*10^9)*(P+Q),fun x => (meter_pair p q (arg x)).trans ?_⟩
  rw [Nat.mul_assoc (2*10^9) (P+Q),Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Semantic rewriting of a fixed program is transparent to the measured charge. -/
@[simp] theorem Measured.congrFun {s : I → ℕ} {d : ℕ} {h : A → B}
    (p : Procedure ea eb f) (eqn : ∀ a, f a = h a) (arg : I → A) :
    Measured s d (p.congrFun eqn) arg ↔ Measured s d p arg := by
  simp only [Measured,meter_congrFun]

/-- Apply a measured routine to a family of actual arguments whose physical sizes
are bounded linearly by the caller's size parameter. -/
theorem Measured.reparam {J : Type} {s : I → ℕ} {t : J → ℕ} {d : ℕ}
    {p : Procedure ea eb f} {arg : I → A} (hp : Measured s d p arg) (u : J → I)
    {H : ℕ} (hu : ∀ j, s (u j)+1 ≤ H*(t j+1)) :
    Measured t d p (fun j => arg (u j)) := by
  obtain ⟨K,hK⟩ := hp
  refine ⟨K*H^d,fun j => (hK (u j)).trans ?_⟩
  have h := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hu j) d)
  simpa only [Nat.mul_pow,Nat.mul_assoc] using h

/-- A clock bound is monotone in its natural exponent. -/
theorem Measured.enlarge {s : I → ℕ} {d e : ℕ} {p : Procedure ea eb f} {arg : I → A}
    (hp : Measured s d p arg) (h : d ≤ e) : Measured s e p arg := by
  obtain ⟨K,hK⟩ := hp
  exact ⟨K,fun x => (hK x).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) h))⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Measured
  output_le_cost
  Measured.of_degree
  Measured.comp
  Measured.pair
  Measured.congrFun
  Measured.reparam
  Measured.enlarge)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFTabStepCost
section
/-! # Cost of the concrete native tabulation body at one actual list prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

private theorem meter_listCons (e : β → List Bool) (b : β) (bs : List β) :
    (listCons e).meter (b,bs) ≤ 3*((prodCode e (listCode e) (b,bs)).length+1) := by
  have ht := (listCons e).cost_le_bound (b,bs)
  change _ ≤ (Polynomial.C (2:ℕ)).eval _ at ht
  rw [Polynomial.eval_C] at ht
  simp only [meter,prodCode,pairBits_length,listCode_length_cons]
  omega

private theorem meter_unarySuccessor (i : ℕ) : unarySuccessor.meter i ≤ 3*(i+1) := by
  have ht := unarySuccessor.cost_le_bound i
  change _ ≤ (1 : Polynomial ℕ).eval _ at ht
  rw [Polynomial.eval_one] at ht
  simp only [meter,unaryCode,List.length_replicate]; omega

/-- Only the actual user-supplied body is invoked. Its input is the original
environment and current unary index; prefix construction and projection cost
linearly in the sizes of that prefix, environment, and new row. -/
theorem meter_tabStepP (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (i : ℕ) (a : α) (ys : List β) :
    (tabStepP p).meter (i,a,ys) ≤ 10^46*(p.meter (i,a) + (listCode eb ys).length + 1) := by
  let lc := listCode eb
  let ctx := prodCode ea lc
  let idx := first unaryCode ctx
  let rest := second unaryCode ctx
  let env := (first ea lc).comp rest
  let prev := (second ea lc).comp rest
  let inp := idx.pair env
  let child := p.comp inp
  let pairList := child.pair prev
  let cons := (listCons eb).comp pairList
  let inner := env.pair cons
  let succ := unarySuccessor.comp idx
  let z := (i,a,ys)
  have hidx := meter_first unaryCode ctx z
  have hrest := meter_second unaryCode ctx z
  have hen := meter_comp (first ea lc) rest z
  have hen' := meter_first ea lc (a,ys)
  have hprev := meter_comp (second ea lc) rest z
  have hprev' := meter_second ea lc (a,ys)
  have hi := meter_pair idx env z
  have hp := meter_comp p inp z
  have hpl := meter_pair child prev z
  have hl := meter_comp (listCons eb) pairList z
  have hl' := meter_listCons eb (f a i) ys
  have hinner := meter_pair env cons z
  have hsucc := meter_comp unarySuccessor idx z
  have hsucc' := meter_unarySuccessor i
  have htop := meter_pair succ inner z
  have hw := p.words_le_meter (i,a)
  change (succ.pair inner).meter z ≤ _
  change idx.meter z ≤ _ at hidx
  change rest.meter z ≤ _ at hrest
  change env.meter z ≤ 6*(rest.meter z+(first ea lc).meter (a,ys)) at hen
  change prev.meter z ≤ 6*(rest.meter z+(second ea lc).meter (a,ys)) at hprev
  change inp.meter z ≤ _ at hi
  change child.meter z ≤ 6*(inp.meter z+p.meter (i,a)) at hp
  change pairList.meter z ≤ _ at hpl
  change cons.meter z ≤ 6*(pairList.meter z+(listCons eb).meter (f a i,ys)) at hl
  change inner.meter z ≤ _ at hinner
  change succ.meter z ≤ 6*(idx.meter z+unarySuccessor.meter i) at hsucc
  simp only [z,ctx,lc,prodCode,pairBits_length,unaryCode,List.length_replicate] at *
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_tabStepP)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFListFlattenCost
section
/-! # Clocks of the physical word and list concatenation procedures

The measured clocks of the installed bit-stack programs depend on the actual encoded
input size. Their fixed clock coefficients are evaluated at one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- The installed word join has a quadratic clock in its list-coded input. -/
theorem listJoinWords_degree : listJoinWords.bound.natDegree ≤ 2 := by cqf_degree

/-- The physical transitions to flatten the supplied list of bit strings. -/
theorem cost_listJoinWords (xs : List (List Bool)) :
    listJoinWords.cost xs ≤ listJoinWords.bound.eval 1 * ((listCode id xs).length+1)^2 :=
  listJoinWords.cost_pow xs listJoinWords_degree

/-- The nested list-code concatenator has clock degree at most five, for any element
encoding and its designated default. -/
theorem listFlatten_degree {α : Type} (ea : α → List Bool) (d : α) :
    (listFlatten ea d).bound.natDegree ≤ 5 := by cqf_degree

/-- The actual transitions on a given nested list are bounded in its own encoded length. -/
theorem cost_listFlatten {α : Type} (ea : α → List Bool) (d : α) (xss : List (List α)) :
    (listFlatten ea d).cost xss ≤ (listFlatten ea d).bound.eval 1 * ((listCode (listCode ea) xss).length+1)^5 :=
  (listFlatten ea d).cost_pow xss (listFlatten_degree ea d)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  listJoinWords_degree
  cost_listJoinWords
  listFlatten_degree
  cost_listFlatten)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFTabulateCost
section
/-! # Pointwise cost of the native indexed table generator

The state contains the actual environment, unary loop index and accumulated
output list. We bound the lengths of those reached prefixes and charge the body
at each of the indices actually requested by the caller.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

/-- An upper bound on the environment, index and stored-prefix sizes. -/
def tabSpan (ea : α → List Bool) (n : ℕ) (a : α) (L : ℕ) :=
  (ea a).length+n+(n+1)*(L+1)+1

private theorem list_prefix {n L : ℕ} (a : α) (h : ∀ i < n, (eb (f a i)).length ≤ L) {i : ℕ} (hi : i ≤ n) :
    (listCode eb (((List.range i).map (f a)).reverse)).length ≤ 2*tabSpan ea n a L := by
  rw [listCode_length_rev]
  have hh := listCode_length_map_bound eb (f a) (List.range i) L
    (fun k hk => h k ((List.mem_range.mp hk).trans_le hi))
  rw [List.length_range] at hh
  have h' := Nat.mul_le_mul_right (L+1) hi
  dsimp [tabSpan]
  rw [Nat.succ_mul n (L+1)]
  rw [show 2*L+2=2*(L+1) by omega,Nat.mul_left_comm i 2] at hh
  omega

private theorem iterated (i : ℕ) (a : α) :
    (tabStep f)^[i] (0,a,[]) = (i,a,((List.range i).map (f a)).reverse) := by
  simp only [tabStep_iterate,Nat.zero_add,List.append_nil,List.range_eq_range']

private theorem iterate_tab_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    ((tabStepP p).iterate q growth).cost (n,0,a,[]) ≤ 10^50*(n+1)*(C+tabSpan ea n a L) := by
  let S := tabSpan ea n a L
  have hs : (ea a).length+n+L+1 ≤ S := by
    dsimp [S,tabSpan]; rw [Nat.succ_mul]; omega
  have span (i : ℕ) (hi : i ≤ n) : (tabCode ea eb ((tabStep f)^[i] (0,a,[]))).length ≤ 5*S := by
    rw [iterated]
    have := list_prefix (ea := ea) a hL hi
    simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
    change _ ≤ 2*S at this
    omega
  have step (i : ℕ) (hi : i < n) : (tabStepP p).cost ((tabStep f)^[i] (0,a,[])) ≤ 10^47*(C+S) := by
    rw [iterated]
    apply ((cost_le_meter ..).trans (meter_tabStepP ..)).trans
    have hlist := list_prefix (ea := ea) a hL hi.le
    change _ ≤ 2*S at hlist
    have hc := hC i hi
    have hl := hL i hi
    simp only [meter,prodCode,pairBits_length,unaryCode,List.length_replicate]
    omega
  have hh := cost_iterate (tabStepP p) q growth n (0,a,[]) span step
  have h₀ := span 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at h₀
  apply hh.trans
  have hs' : n+1 ≤ S := by omega
  have hu : 10^47*(C+S)+8*(5*S)+5 ≤ 10^49*(C+S) := by omega
  have hu' := Nat.mul_le_mul_left n hu
  change _ ≤ 10^50*(n+1)*(C+S)
  rw [Nat.mul_right_comm (10^50) (n+1) (C+S),Nat.mul_succ (10^50*(C+S)) n]
  rw [Nat.mul_comm n (10^49*(C+S)), Nat.mul_assoc (10^49) (C+S) n] at hu'
  rw [Nat.mul_assoc (10^50) (C+S) n]
  omega

private noncomputable def tabOuter {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}
    (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (q : Polynomial ℕ) (growth) (d : β) :=
  let inputN := first unaryCode ea
  let inputA := second unaryCode ea
  let start := (constant (prodCode unaryCode ea) unaryCode 0).pair
    (inputA.pair (constant (prodCode unaryCode ea) (listCode eb) []))
  let rep := (tabStepP p).iterate q growth
  let result := ((second ea (listCode eb)).comp (second unaryCode (prodCode ea (listCode eb)))).comp
    (rep.comp (inputN.pair start))
  (listReverse eb d).comp result

set_option maxHeartbeats 2000000 in
private theorem outer_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (d : β) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabOuter p q growth d).meter (n,a) ≤
      10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  let S := tabSpan ea n a L
  let R := (listReverse eb d).bound.eval 1
  let V := C+S^2+1
  let lc := listCode eb
  let enc := prodCode unaryCode ea
  let inpN := first unaryCode ea
  let inpA := second unaryCode ea
  let z := constant enc unaryCode 0
  let nil := constant enc lc []
  let pairA := inpA.pair nil
  let start := z.pair pairA
  let init := inpN.pair start
  let rep := (tabStepP p).iterate q growth
  let go := rep.comp init
  let get1 := second unaryCode (prodCode ea lc)
  let get2 := second ea lc
  let get := get2.comp get1
  let result := get.comp go
  let rev := listReverse eb d
  let out := ((List.range n).map (f a)).reverse
  have hspan : (ea a).length+n+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hl := list_prefix (ea := ea) a hL (le_rfl : n ≤ n)
  change (lc out).length ≤ 2*S at hl
  have h₁ := meter_first unaryCode ea (n,a)
  have h₂ := meter_second unaryCode ea (n,a)
  have hz := meter_constant enc unaryCode 0 (n,a)
  have hn := meter_constant enc lc [] (n,a)
  have hp := meter_pair inpA nil (n,a)
  have hst := meter_pair z pairA (n,a)
  have hinit := meter_pair inpN start (n,a)
  have hiter := iterate_tab_bound p q growth n a hL hC
  have hgo := meter_comp rep init (n,a)
  have hfirst := meter_second unaryCode (prodCode ea lc) (n,a,out)
  have hsecond := meter_second ea lc (a,out)
  have hget := meter_comp get2 get1 (n,a,out)
  have hresult := meter_comp get go (n,a)
  have hrev := cost_listReverse eb d out
  have htop := meter_comp rev result (n,a)
  have his : rep.meter (n,0,a,[]) ≤ 10^50*(n+1)*(C+S)+12*S := by
    let e := prodCode unaryCode (tabCode ea eb)
    have he : (e (n,0,a,[])).length ≤ 5*S := by
      simp only [e,tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change 2*n+(2*0+(2*(ea a).length+1+1)+1)+1 ≤ 5*S
      omega
    have hv : (tabCode ea eb ((tabStep f)^[n] (0,a,[]))).length ≤ 6*S := by
      rw [iterated]
      simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change (listCode eb (((List.range n).map (f a)).reverse)).length ≤ 2*S at hl
      omega
    unfold meter
    apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hiter he) hv) 1).trans
    change 10^50*(n+1)*(C+S)+5*S+6*S+1 ≤ 10^50*(n+1)*(C+S)+12*S
    omega
  change inpN.meter (n,a) ≤ _ at h₁
  change inpA.meter (n,a) ≤ _ at h₂
  change z.meter (n,a) ≤ _ at hz
  change nil.meter (n,a) ≤ _ at hn
  change pairA.meter (n,a) ≤ _ at hp
  change start.meter (n,a) ≤ _ at hst
  change init.meter (n,a) ≤ _ at hinit
  change go.meter (n,a) ≤ 6*(init.meter (n,a)+rep.meter (n,0,a,[])) at hgo
  change get1.meter (n,a,out) ≤ _ at hfirst
  change get2.meter (a,out) ≤ _ at hsecond
  change get.meter (n,a,out) ≤ 6*(get1.meter (n,a,out)+get2.meter (a,out)) at hget
  have he : (tabStep f)^[n] (0,a,[]) = (n,a,out) := iterated ..
  change result.meter (n,a) ≤ 6*(go.meter (n,a)+get.meter ((tabStep f)^[n] (0,a,[]))) at hresult
  rw [he] at hresult
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter (((tabStep f)^[n] (0,a,[])).2.2)) at htop
  rw [he] at htop
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter out) at htop
  have hsmall : S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hV : C+S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hRV : rev.meter out ≤ 10*(R+1)*V := by
    have hsq : ((lc out).length+1)^2 ≤ (2*S+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have : (2*S+1)^2 ≤ 9*V := by dsimp [V]; nlinarith only [Nat.zero_le C, Nat.zero_le (S^2), (Nat.le_self_pow (by decide : 2 ≠ 0) S)]
    have hh := hrev.trans (Nat.mul_le_mul_left R (hsq.trans this))
    unfold meter
    change rev.cost out + (lc out).length + (listCode eb out.reverse).length + 1 ≤ _
    rw [listCode_length_rev eb out]
    dsimp [lc] at hl
    change rev.cost out ≤ R*(9*V) at hh
    change (listCode eb out).length ≤ 2*S at hl
    change rev.cost out + (listCode eb out).length + (listCode eb out).length + 1 ≤ _
    have hp : 1 ≤ V := by dsimp [V]; omega
    nlinarith only [hh,hl,hsmall,Nat.zero_le (R*V),hp]
  have hgeom : (n+1)*(C+S) ≤ (R+1)*(n+1)*V := by
    calc _ ≤ (n+1)*V := Nat.mul_le_mul_left _ hV
         _ ≤ _ := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_left _ (by omega))
  have hscale : V ≤ (R+1)*(n+1)*V := Nat.le_mul_of_pos_left _ (by positivity)
  have hscaleR : (R+1)*V ≤ (R+1)*(n+1)*V := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_right _ (by omega))
  change (rev.comp result).meter (n,a) ≤ 10^75*(R+1)*(n+1)*V
  rw [Nat.mul_assoc (10^75) (R+1) (n+1), Nat.mul_assoc]
  simp only [enc,lc,prodCode,pairBits_length,unaryCode,List.length_replicate, show (listCode eb []).length = 1 by rfl] at h₁ h₂ hz hn hfirst hsecond
  change (listCode eb out).length ≤ 2*S at hl
  rw [Nat.mul_assoc] at his hRV
  clear hrev hiter
  omega

/-- Actual native tabulation time is polynomial in the table dimensions and
output widths, and linear in the actual bound on a single visited subroutine. -/
theorem cost_tabulate (d : β) (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i < n, (eb (f a i)).length ≤ L)
    (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabulate d p).cost (n,a) ≤ 10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  apply (cost_le_meter ..).trans
  unfold tabulate
  rw [meter_congrFun]
  exact outer_bound p _ _ d n a hL hC

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  tabSpan
  cost_tabulate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBranchPrimitives
section
/-! # Nondestructive empty-stack dispatch for cell fragments

A caller can clear a port or select a returning fragment by testing its
emptiness. On a nonempty port the test restores the popped bit before
the selected fragment starts, preserving all the caller's input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment
open VPVNP.RAMTape
open Structured
open private test test_empty test_false test_true from OAI.Computability.BorderVNP.CellStructured

variable {K : Type} [DecidableEq K]

/-- Discard the entire bit word in a caller stack. -/
abbrev clearStack (k : K) : Fragment K := erase k

/-- The checked clearing loop costs at most four instructions per bit and two at termination. -/
theorem clearStack_run (k : K) (s : Stacks K) :
    ∃ t ≤ 4*(s k).length+2, (clearStack k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, run⟩ := erase_run k s
  exact ⟨t, by omega, run⟩

/-- Test emptiness of a public stack and enter one of two fragments with disjoint scratch registers. -/
def ifEmpty (k : K) (zero nonzero : Fragment K) : Fragment K where
  Scratch := zero.Scratch ⊕ nonzero.Scratch
  body := test (.inl k) (zero.body.onPorts (Sum.map id Sum.inl))
    (nonzero.body.onPorts (Sum.map id Sum.inr)) (nonzero.body.onPorts (Sum.map id Sum.inr))

/-- The empty branch begins with the original bank, costing only the test instruction. -/
theorem ifEmpty_empty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k = []) (h : zero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+1) s u := by
  apply test_empty (s := (ifEmpty k zero nonzero).bank s) (v := (ifEmpty k zero nonzero).bank u)
    (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = [] from hs)
  apply zero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Testing a nonempty stack costs the pop and its restoring push; the called
fragment sees exactly the original state regardless of the leading bit. -/
theorem ifEmpty_nonempty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k ≠ []) (h : nonzero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+2) s u := by
  obtain ⟨bit, rest, hb⟩ := List.exists_cons_of_ne_nil hs
  have branch : (nonzero.body.onPorts (Sum.map id Sum.inr)).Runs t
      ((ifEmpty k zero nonzero).bank s) ((ifEmpty k zero nonzero).bank u) := by
    apply nonzero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl
  rw [show t+2 = 1+t+1 by omega]
  cases bit with
  | false => exact test_false (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = false :: rest from hb) branch
  | true => exact test_true (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = true :: rest from hb) branch

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLoopIteration
section
/-! # Executing one repetition of a sparse private command block

The body stays in one persistent private stack. The current binary index is prepended to
a working copy of the enclosing environment, and the child sees only the copied body,
its extended environment, and the shared reverse-output stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Private registers of one active loop, independent of its trip count. -/
inductive Aux where
  | limit | remaining | index | callRow | callEnv | temp
  deriving DecidableEq

instance : Fintype Aux := derive_fintype% _

/-- Local and enclosing ports used by a loop dispatch. -/
abbrev Ports := IO ⊕ Aux

/-- Stack contents at boundaries inside a repeated invocation. -/
structure Frame where
  /-- Compact repeated command body. -/
  row : List Bool
  /-- Encoded enclosing counter list. -/
  env : List Bool
  /-- Emitted instructions in reverse bit order. -/
  out : List Bool
  /-- Expression staging register. -/
  limit : List Bool := []
  /-- Number of outstanding copies, in unary. -/
  remaining : List Bool := []
  /-- Binary ordinal of the current copy. -/
  index : List Bool := []
  /-- Body copy passed to the child. -/
  callRow : List Bool := []
  /-- Lexical environment passed to the child. -/
  callEnv : List Bool := []
  /-- Temporary copy of the index to frame. -/
  temp : List Bool := []

/-- Port interpretation at an actual loop boundary. -/
def Frame.store (f : Frame) : Stacks Ports
  | .inl .row => f.row
  | .inl .env => f.env
  | .inl .out => f.out
  | .inr .limit => f.limit
  | .inr .remaining => f.remaining
  | .inr .index => f.index
  | .inr .callRow => f.callRow
  | .inr .callEnv => f.callEnv
  | .inr .temp => f.temp

/-- Change one named stack, with the remaining contents kept verbatim. -/
def Frame.set (f : Frame) (k : Ports) (w : List Bool) : Frame :=
  match k with
  | .inl .row => {f with row := w}
  | .inl .env => {f with env := w}
  | .inl .out => {f with out := w}
  | .inr .limit => {f with limit := w}
  | .inr .remaining => {f with remaining := w}
  | .inr .index => {f with index := w}
  | .inr .callRow => {f with callRow := w}
  | .inr .callEnv => {f with callEnv := w}
  | .inr .temp => {f with temp := w}

theorem Frame.update_store (f : Frame) (k : Ports) (w : List Bool) :
    Function.update f.store k w = (f.set k w).store := by
  funext i
  rcases k with k | k <;> rcases i with i | i <;> cases k <;> cases i <;> simp [store,set]

/-- Child port routing at a loop iteration. -/
def childPorts : IO → Ports
  | .row => .inr .callRow
  | .env => .inr .callEnv
  | .out => .inl .out

private theorem childPorts_inj : Function.Injective childPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [childPorts]

/-- A complete repeat body, down to deterministic stack instructions. -/
def iteration (child : Fragment IO) : Fragment Ports :=
  (Fragment.copyWord (.inl .row) (.inr .callRow)).seq <|
  (Fragment.copyWord (.inl .env) (.inr .callEnv)).seq <|
  (Fragment.copyWord (.inr .index) (.inr .temp)).seq <|
  (Fragment.prepend (.inr .temp) (.inr .callEnv)).seq <|
  (child.mount childPorts).seq <|
  (Fragment.erase (.inr .callEnv)).seq (Fragment.advance (.inr .index))

/-- The repeat body adds a linear allowance in the copied fields and binary index. -/
def overhead (body env : List Bool) (i : ℕ) : ℕ := 120*(body.length+env.length+i.bits.length+1)+120

/-- One iteration runs its child on the current index and leaves the next canonical index,
including at a binary carry. The saved body and all remaining iteration markers survive. -/
theorem iteration_run (child : Fragment IO) (body env out newOut remain : List Bool)
    (i : ℕ) {t : ℕ} (hchild : child.Runs t (io body (codeWord i.bits ++ env) out)
      (io [] (codeWord i.bits ++ env) newOut)) :
    let f : Frame := {row := body,env := env,out := out,remaining := remain,index := i.bits}
    ∃ d ≤ overhead body env i + t,
      (iteration child).Runs d f.store ({f with out := newOut, index := (i+1).bits}).store := by
  intro f
  let f₁ : Frame := {f with callRow := body}
  let f₂ : Frame := {f₁ with callEnv := env}
  let f₃ : Frame := {f₂ with temp := i.bits}
  let f₄ : Frame := {f₃ with temp := [], callEnv := codeWord i.bits ++ env}
  let f₅ : Frame := {f₄ with callRow := [], out := newOut}
  let f₆ : Frame := {f₅ with callEnv := []}
  obtain ⟨a,ha,ra⟩ := Fragment.copyWord_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .callRow) (by simp) f.store
  rw [Frame.update_store] at ra
  obtain ⟨b,hb,rb⟩ := Fragment.copyWord_run (src := (Sum.inl IO.env : Ports)) (dst := .inr .callEnv) (by simp) f₁.store
  rw [Frame.update_store] at rb
  obtain ⟨c,hc,rc⟩ := Fragment.copyWord_run (src := (Sum.inr Aux.index : Ports)) (dst := .inr .temp) (by simp) f₂.store
  rw [Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := Fragment.prepend_run (src := (Sum.inr Aux.temp : Ports)) (dst := .inr .callEnv) (by simp) f₃.store
  rw [Frame.update_store,Frame.update_store] at rd
  have re : (child.mount childPorts).Runs t f₄.store f₅.store := by
    apply child.runs_mount childPorts_inj hchild
    · intro k; cases k <;> rfl
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k|k <;> cases k <;> first | rfl | exact (hk .out rfl).elim | exact (hk .row rfl).elim
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .callEnv) f₅.store
  rw [Frame.update_store] at rg
  obtain ⟨j,hj,rj⟩ := Fragment.advance_run (.inr .index) f₆.store i rfl
  rw [Frame.update_store] at rj
  refine ⟨a+(b+(c+(d+(t+(g+j))))), ?_, ?_⟩
  · simp only [Frame.store, f, f₁, f₂, f₃, f₄, f₅, List.length_nil, mul_zero, add_zero,
      List.length_append, codeWord_length] at ha hb hc hd hg
    unfold overhead
    omega
  · exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ re (Fragment.runs_seq _ _ rg rj)))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI
end
