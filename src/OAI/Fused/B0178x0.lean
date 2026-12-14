-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.TeamSignedStack
import OAI.Computability.VPVNP.RAMTapeNamed
import OAI.Fused.B0104

-- SOURCE OAI.Computability.BorderVNP.TeamGuard
section
/-! # A total signed validator with a unary stack clock

A timeout rejects canonically before the next instruction. One stack holds one bit per
remaining instruction. All other stacks and all genuine nondeterministic choices agree with
the original machine. The stopping bound applies on arbitrary stack contents and controls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuard

open VPVNP.RAMTape TeamStack VPVNP.UniversalMachine StackCompiler

variable {K L Q R : Type*} [DecidableEq K] [DecidableEq L]

/-- Signed counts are preserved by relabeling the registers and finite control. -/
theorem paths_lift {src : StackCode K Q} {target : StackCode L R} {neg : Q → Bool} {neg' : R → Bool}
    (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hs : ∀ q, neg' (labels q) = neg q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths target neg' t (labels q) (installStacks ports base s) = TeamStack.paths src neg t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [TeamStack.paths, hc, TeamStack.paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hs]

/-- Deterministic preparatory steps preserve the entire signed count at the remaining clock. -/
theorem runs_paths {src : StackCode K Q} {t q s q' s'} (run : StackRuns src t q s q' s')
    (neg : Q → Bool) (fuel : ℕ) :
    TeamStack.paths src neg (fuel+t) q s = TeamStack.paths src neg fuel q' s' := by
  induction run with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

/-- Signed version of the named-port compiler, with the program's literal prefix on input. -/
theorem prefix_named [Fintype K] [Fintype Q] (input : K) (code : StackCode K Q)
    (neg : Q → Bool) (start : Q) (payload : Word) (T : ℕ) :
    let P := machine (labeledCode input code) neg start
    let raw := programPrefix P ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T * (6 * (raw.length + (Fintype.card K+1) + T) + 4) ≤ raw.length^100 →
    signedCount raw.get = TeamStack.paths code neg T start (labeledInput input raw) := by
  intro P raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (neg := neg) (neg' := neg) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) neg start payload T h clock).trans hp

/-- Before each instruction, a fresh state pops a single tick from the budget. -/
inductive Phase (Q : Type*) where
  | check (q : Q)
  | execute (q : Q)
  | timeout
  deriving Fintype

/-- The validator can only access its own ports, independently of the dedicated fuel stack. -/
def code (src : StackCode K Q) : StackCode (K ⊕ Unit) (Phase Q)
  | .check q => .pop (.inr ()) fun b => if b.isSome then .execute q else .timeout
  | .execute q => (src q).rename Sum.inl Phase.check
  | .timeout => .halt false

/-- Timeouts and clock checks have zero sign bit. -/
def negative (neg : Q → Bool) : Phase Q → Bool
  | .execute q => neg q
  | _ => false

/-- The clock stack is disjoint from the original data, including the input. -/
def bank (s : Stacks K) (fuel : ℕ) : Stacks (K ⊕ Unit) :=
  Sum.elim s fun _ => List.replicate fuel true

private theorem consume (s : Stacks K) (t : ℕ) :
    Function.update (bank s (t+1)) (.inr ()) ((bank s (t+1) (.inr ())).tail) = bank s t := by
  funext i
  cases i with
  | inl => simp [bank]
  | inr u => cases u; simp [bank, List.replicate_succ]

omit [DecidableEq K] in
@[simp] private theorem bank_inl (s : Stacks K) (t : ℕ) (k : K) : bank s t (.inl k) = s k := rfl

private theorem modify (s : Stacks K) (t : ℕ) (k : K) (v : List Bool) :
    Function.update (bank s t) (.inl k) v = bank (Function.update s k v) t := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr u => simp [bank]

/-- On every initial bank, malformed or otherwise, the guarded validator stops and returns
precisely the signed path sum of its source at the fuel limit. -/
theorem executes (src : StackCode K Q) (neg : Q → Bool) (q : Q) (s : Stacks K) (fuel : ℕ) :
    StopsWithin (code src) (2*fuel+2) (.check q) (bank s fuel) ∧
    TeamStack.paths (code src) (negative neg) (2*fuel+2) (.check q) (bank s fuel) =
      TeamStack.paths src neg fuel q s := by
  induction fuel generalizing q s with
  | zero => simp [StopsWithin, TeamStack.paths, code, bank, TeamTape.haltWeight]
  | succ t ih =>
    rw [show 2*(t+1)+2 = ((2*t+2)+1)+1 by omega]
    generalize he : 2*t+2 = left at ih ⊢
    have hp : (bank s (t+1) (.inr ())).head?.isSome = true := by simp [bank, List.replicate_succ]
    simp only [StopsWithin, code, hp, ↓reduceIte, consume, TeamStack.paths]
    cases h : src q with
    | push k b r => simpa only [StackOp.rename, bank_inl, modify] using ih r (Function.update s k (b :: s k))
    | pop k f => simpa only [StackOp.rename, Function.comp_apply, bank_inl, modify] using ih (f (s k).head?) (Function.update s k (s k).tail)
    | goto r => exact ih r s
    | choose l r => exact ⟨⟨(ih l s).1, (ih r s).1⟩, congrArg₂ (· + ·) (ih l s).2 (ih r s).2⟩
    | halt b => simp [negative]

end TeamGuard

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamGuessWord
section
/-! # Guessing one previous word on the signed processor

The finite stack program makes exactly one genuine binary choice for each bit of its width
template. It restores the complete template and pushes the guessed bits onto its result stack.
The contextual counting identity holds with any signed continuation after the guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamStack

/-- The word-width template, its temporary copy, and the guessed old word. -/
inductive Port | width | saved | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- States for guessing each bit and restoring the width template. -/
inductive State | scan | save (b : Bool) | choose | write (b : Bool) | restore | put (b : Bool) | done
  deriving DecidableEq, Fintype

/-- The guessed bits are emitted in reverse temporal order. No guess is made for padding. -/
def code : StackCode Port State
  | .scan => .pop .width fun b => b.elim .restore .save
  | .save b => .push .saved b .choose
  | .choose => .choose (.write false) (.write true)
  | .write b => .push .out b .scan
  | .restore => .pop .saved fun b => b.elim .done .put
  | .put b => .push .width b .restore
  | .done => .halt true

/-- Stack contents during a word guess. -/
def bank (width saved out : List Bool) : Stacks Port
  | .width => width
  | .saved => saved
  | .out => out

private theorem update_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext i; cases p <;> cases i <;> rfl

/-- Restore the width template after guessing. -/
theorem restore_run (w saved out : List Bool) :
    StackRuns code (2*saved.length+1) .restore (bank w saved out) .done (bank (saved.reverse++w) [] out) := by
  induction saved generalizing w with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [update_bank, bank, List.head?_nil, List.tail_nil, Option.elim_none, List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero]
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, show 2*(bs.length+1)+1 = ((2*bs.length+1)+1)+1 by omega]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [update_bank, bank, List.tail_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: w)

variable {K Q : Type*} [DecidableEq K]

/-- The entire physical choice tree, embedded into a larger validator. Every width-bit string
contributes the signed value of the caller's continuation exactly once. -/
theorem sum_guesses (target : StackCode K Q) (neg : Q → Bool) (ports : Port → K)
    (hp : Function.Injective ports) (labels : State → Q) (base : Stacks K)
    (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w saved out : List Bool) (fuel : ℕ) :
    TeamStack.paths target neg (fuel + (4*w.length+1 + (2*(w.length+saved.length)+1)))
      (labels .scan) (installStacks ports base (bank w saved out)) =
    ∑ bits : Fin w.length → Bool, TeamStack.paths target neg fuel (labels .done)
      (installStacks ports base (bank (saved.reverse ++ w) [] ((List.ofFn bits).reverse ++ out))) := by
  induction w generalizing saved out with
  | nil =>
    have hre := (restore_run [] saved out).lift ports hp labels base
      (fun q h => rows q (fun e => by subst q; contradiction))
    have hscan : target (labels .scan) = (code .scan).rename ports labels := rows _ (by decide)
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.append_nil,
      List.ofFn_zero, List.nil_append, Fintype.sum_unique]
    rw [show fuel+(1+(2*saved.length+1)) = (fuel+(2*saved.length+1))+1 by omega,
      TeamStack.paths, hscan]
    simp only [code, StackOp.rename, Function.comp_apply, installStacks_at hp, installStacks_update hp,
      bank, List.head?_nil, Option.elim_none, List.tail_nil, update_bank]
    simpa only [List.append_nil] using TeamGuard.runs_paths hre neg fuel
  | cons a w ih =>
    let t := fuel + (4*w.length+1 + (2*(w.length+(a::saved).length)+1))
    have time : fuel + (4*(a::w).length+1 + (2*((a::w).length+saved.length)+1)) = (((t+1)+1)+1)+1 := by
      dsimp [t]; omega
    rw [time]
    have hscan := rows .scan (by decide)
    have hsave := rows (.save a) (by simp)
    have hchoice := rows .choose (by decide)
    have hwrite (b : Bool) := rows (.write b) (by simp)
    simp only [TeamStack.paths, hscan, code, StackOp.rename, installStacks_at hp, installStacks_update hp,
      bank, update_bank, Function.comp_apply, List.head?_cons, List.tail_cons, Option.elim_some, hsave, hchoice, hwrite]
    change TeamStack.paths target neg t _ (installStacks ports base (bank w (a::saved) (false::out))) +
      TeamStack.paths target neg t _ (installStacks ports base (bank w (a::saved) (true::out))) = _
    rw [ih (a::saved) (false::out), ih (a::saved) (true::out)]
    simp only [List.length_cons]
    rw [← (Fin.consEquiv (fun _ : Fin (w.length+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv, List.append_assoc]

end TeamGuessWord

end BorderVNP
end Computability
end OAI
end
