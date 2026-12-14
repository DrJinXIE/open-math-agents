-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0007x4
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- SOURCE OAI.Computability.VPVNP.StructuredStacks
section
/-!
# Structured finite-control programs for bit stacks

The local validator in §10 performs nested scans, branches and calls. Each routine
has one normal return and may also halt with acceptance or rejection. Linking a
return to the next instruction introduces no extra machine step. All constructions
on finite controls use only finite sums and individual new labels.

The continuation semantics counts accepting paths with a fixed remaining step budget.
It permits exact accounting through a call even when the callee makes binary choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A control label is local to this routine. `none` in an instruction's continuation
returns to the caller, while a halt ends the entire execution. -/
structure Routine (K Q : Type*) where
  /-- The local control label at which an invocation of the routine begins. -/
  entry : Q
  /-- The stack instruction at each local control label, using an absent successor to return to
  the caller. -/
  code : Q → StackOp K (Option Q)

namespace Routine

variable {K Q R M : Type*}

/-- Closed executable with an arbitrary halt outcome at the normal-return boundary. -/
def close (r : Routine K Q) (outcome : Bool) : StackCode K (Option Q)
  | none => .halt outcome
  | some q => r.code q

/-- Closes a routine as a stack program by installing a rejecting halt at its normal-return
boundary. -/
abbrev standalone (r : Routine K Q) := r.close false

/-- A deterministic execution from the routine entry to normal return in exactly the indicated
number of instructions, with the specified initial and final stack banks. -/
abbrev Runs [DecidableEq K] (r : Routine K Q) (t : ℕ) (s out : Stacks K) :=
  StackRuns r.standalone t (some r.entry) s none out

/-- Install a routine's control into its caller, redirecting normal returns. -/
def install (r : Routine K Q) (label : Q → R) (resume : Option R) (q : Q) :
    StackOp K (Option R) :=
  (r.code q).rename id (Option.elim · resume (some ∘ label))

/-- Returns normally in one instruction, preserving the stack bank. -/
def ret : Routine K Unit := ⟨(), fun _ => .goto none⟩

/-- Pushes one bit onto the specified stack and returns normally. -/
def push (k : K) (b : Bool) : Routine K Unit := ⟨(), fun _ => .push k b none⟩

/-- Halts the whole execution with the specified acceptance bit. -/
def halt (accept : Bool) : Routine K Unit := ⟨(), fun _ => .halt accept⟩

/-- Run both routines, returning normally only when the second does. -/
def followedBy (a : Routine K Q) (b : Routine K R) : Routine K (Q ⊕ R) :=
  ⟨.inl a.entry, Sum.elim (a.install Sum.inl (some (.inr b.entry))) (b.install Sum.inr none)⟩

/-- Two branch slots count separately, even for routines with identical effects. -/
def choose (a : Routine K Q) (b : Routine K R) : Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .choose (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry)))
    | .inr (.inl q) => a.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr q) => b.install (Sum.inr ∘ Sum.inr) none q

/-- Pop one bit, dispatching separately on an empty stack, zero, and one. -/
def popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (M ⊕ (Q ⊕ R))) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => some (.inr (.inl missing.entry))
        | some false => some (.inr (.inr (.inl low.entry)))
        | some true => some (.inr (.inr (.inr high.entry)))
    | .inr (.inl q) => missing.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inl q)) => low.install (Sum.inr ∘ Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inr q)) => high.install (Sum.inr ∘ Sum.inr ∘ Sum.inr) none q

/-- An empty stack ends the loop. On a present bit, first run the selected body.
When it returns, `repeatOn` decides whether to continue or to finish the scan. -/
def popLoop (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => none
        | some false => some (.inr (.inl low.entry))
        | some true => some (.inr (.inr high.entry))
    | .inr (.inl q) => low.install (Sum.inr ∘ Sum.inl) (if repeatOn false then some (.inl ()) else none) q
    | .inr (.inr q) => high.install (Sum.inr ∘ Sum.inr) (if repeatOn true then some (.inl ()) else none) q

variable [DecidableEq K]

/-- At a normal return the continuation receives the exact remaining fuel and stacks. -/
def countFrom (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) :
    ℕ → Option Q → Stacks K → ℕ
  | t, none, s => continuation t s
  | 0, some _, _ => 0
  | t + 1, some q, s =>
    match r.code q with
    | .push k b next => r.countFrom continuation t next (Function.update s k (b :: s k))
    | .pop k next => r.countFrom continuation t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.countFrom continuation t next s
    | .choose a b => r.countFrom continuation t a s + r.countFrom continuation t b s
    | .halt accept => accept.toNat

/-- Counts accepting branches from the routine entry within the fuel budget, using the
continuation’s count at each normal return. -/
abbrev count (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :=
  r.countFrom continuation t (some r.entry) s

/-- A fixed closed machine realizes the continuation semantics for either return outcome. -/
theorem stackPaths_close (r : Routine K Q) (b : Bool) (t : ℕ) (q : Option Q) (s : Stacks K) :
    stackPaths (r.close b) t q s = r.countFrom (fun n _ => if n = 0 then 0 else b.toNat) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [stackPaths, close, countFrom]
      cases r.code q <;> simp only [ih]

/-- An installed control counts precisely the same paths as its original routine,
then resumes with the residual budget. -/
theorem countFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.countFrom continuation t (q.elim resume (some ∘ label)) s =
      inner.countFrom (fun n st => outer.countFrom continuation n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, countFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, Function.comp_apply, id_eq, ih]

@[simp] theorem countFrom_none (r : Routine K Q) (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    r.countFrom c t none s = c t s := by cases t <;> rfl

/-- Sequencing spends no instruction on transferring control from one routine to the next. -/
theorem count_followedBy (a : Routine K Q) (b : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (a.followedBy b).count c t s = a.count (b.count c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).countFrom c n (some (.inr b.entry)) st = b.count c n st := by
    simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
      countFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).countFrom c t (some (.inl a.entry)) s =
    a.countFrom (fun n st => b.count c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    countFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

private theorem installed_normal (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (h : ∀ q, outer.code (label q) = inner.install label none q)
    (c : ℕ → Stacks K → ℕ) (n : ℕ) (s : Stacks K) :
    outer.countFrom c n (some (label inner.entry)) s = inner.count c n s := by
  simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
    countFrom_install outer inner label none h c n (some inner.entry) s

/-- A binary nondeterministic instruction contributes both of its branch counts. -/
theorem count_choose (a : Routine K Q) (b : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (choose a b).count c (t + 1) s = a.count c t s + b.count c t s := by
  change (choose a b).countFrom c t (some (.inr (.inl a.entry))) s +
    (choose a b).countFrom c t (some (.inr (.inr b.entry))) s = _
  exact congrArg₂ (· + ·)
    (installed_normal (choose a b) a (Sum.inr ∘ Sum.inl) (fun _ => rfl) c t s)
    (installed_normal (choose a b) b (Sum.inr ∘ Sum.inr) (fun _ => rfl) c t s)

/-- A case instruction consumes exactly one machine step and removes the head when present. -/
theorem count_popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (popCase k missing low high).count c (t + 1) s =
      let st := Function.update s k (s k).tail
      match (s k).head? with
      | none => missing.count c t st
      | some false => low.count c t st
      | some true => high.count c t st := by
  let outer := popCase k missing low high
  unfold count
  rw [countFrom]
  cases hb : (s k).head? with
  | none =>
    simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer missing (Sum.inr ∘ Sum.inl)
      (fun _ => rfl) c t (Function.update s k (s k).tail)
  | some b =>
    cases b
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (fun _ => rfl) c t (Function.update s k (s k).tail)
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr)
        (fun _ => rfl) c t (Function.update s k (s k).tail)

/-- One test of the loop selects the body and links its normal return either to the next test
or to the caller. The body may make any number of binary choices before returning. -/
theorem count_popLoop (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (popLoop k repeatOn low high).count c (t + 1) s =
      let st := Function.update s k (s k).tail
      let resume (b : Bool) := if repeatOn b then (popLoop k repeatOn low high).count c else c
      match (s k).head? with
      | none => c t st
      | some false => low.count (resume false) t st
      | some true => high.count (resume true) t st := by
  let outer := popLoop k repeatOn low high
  have branch (b : Bool) :
      (fun n st => outer.countFrom c n (if repeatOn b then some (.inl ()) else none) st) =
        (if repeatOn b then outer.count c else c) := by
    cases repeatOn b <;> simp only [Bool.false_eq_true, ite_false, ite_true, countFrom_none]
    rfl
  unfold count
  rw [countFrom]
  cases hb : (s k).head? with
  | none => simp only [popLoop, hb, countFrom_none]
  | some b =>
    cases b
    · have h := countFrom_install outer low (Sum.inr ∘ Sum.inl)
        (if repeatOn false then some (.inl ()) else none) (fun _ => rfl)
        c t (some low.entry) (Function.update s k (s k).tail)
      rw [branch] at h
      simpa only [outer, popLoop, hb, Option.elim_some, Function.comp_apply, count] using h
    · have h := countFrom_install outer high (Sum.inr ∘ Sum.inr)
        (if repeatOn true then some (.inl ()) else none) (fun _ => rfl)
        c t (some high.entry) (Function.update s k (s k).tail)
      rw [branch] at h
      simpa only [outer, popLoop, hb, Option.elim_some, Function.comp_apply, count] using h

end Routine
end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackLink
section
/-! # Executing a structured routine inside its caller

Installed instructions keep the same stack labels. The last ordinary
instruction returns directly to the caller's continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- A deterministic run transfers to its caller without changing its cost. -/
theorem Runs.link {inner : Routine K Q} {t : ℕ} {s out : Stacks K}
    (run : inner.Runs t s out) (outer : Routine K R) (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q) :
    StackRuns outer.standalone t (some (label inner.entry)) s resume out := by
  let labels (q : Option Q) := q.elim resume (some ∘ label)
  have hc (q : Option Q) (hq : (inner.standalone q).returns = false) :
      outer.standalone (labels q) = (inner.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => exact h q
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  simpa only [labels, Option.elim_none, Option.elim_some, Function.comp_apply, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackCall
section
/-! # Using an existing finite stack program as a returning routine

The distinguished halt of a legacy program becomes a normal return to the caller.
A deterministic execution ending at that halt has exactly the same length after
installation, provided it starts outside the return state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq Q]

/-- Redirect transitions entering the normal completion state to the caller. -/
def ofCode (code : StackCode K Q) (entry done : Q) : Routine K Q where
  entry := entry
  code q := if q = done then .goto none else
    (code q).rename id (fun q' => if q' = done then none else some q')

theorem runs_ofCode [DecidableEq K] {code : StackCode K Q} {entry done : Q}
    {t : ℕ} {s out : Stacks K} (hentry : entry ≠ done) (hdone : (code done).returns = true)
    (run : StackRuns code t entry s done out) : (ofCode code entry done).Runs t s out := by
  let labels (q : Q) : Option Q := if q = done then none else some q
  let target := (ofCode code entry done).standalone
  have hc (q : Q) (hq : (code q).returns = false) : target (labels q) = (code q).rename id labels := by
    have hne : q ≠ done := fun h => by subst q; exact Bool.noConfusion (hdone.symm.trans hq)
    simp [target, standalone, close, ofCode, labels, hne]
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  change StackRuns target t (some entry) s none out
  simpa only [labels, ite_eq_right hentry, ite_eq_left rfl, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackClock
section
/-! # Stop bounds through deterministic prefixes of the transcript validator

A deterministic parser consumes a known number of steps before entering the
nondeterministic part of the validator. At that point every accepting or rejecting
branch has its own path length. A common bound on all leaves permits any larger
clock to be used without changing the path count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K] {code : StackCode K Q}

/-- The normal stop budget of a deterministic prefix is added to the budget at its exit. -/
theorem StackRuns.stopsWithin_iff {n q s u v} (h : StackRuns code n q s u v) (fuel : ℕ) :
    StopsWithin code (fuel+n) q s ↔ StopsWithin code fuel u v := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [StopsWithin]

theorem StopsWithin.mono {n m : ℕ} (hnm : n ≤ m) {q : Q} {s : Stacks K}
    (h : StopsWithin code n q s) : StopsWithin code m q s := by
  induction n generalizing m q s with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases he : code q <;> simp only [StopsWithin, he] at h ⊢
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ⟨ih (by omega) h.1, ih (by omega) h.2⟩

/-- Once every leaf has halted, enlarging the budget preserves the entire multiplicity. -/
theorem StopsWithin.stackPaths_eq {n m : ℕ} (hnm : n ≤ m) {q : Q} {s : Stacks K}
    (h : StopsWithin code n q s) : stackPaths code m q s = stackPaths code n q s := by
  induction n generalizing m q s with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases he : code q <;> simp only [StopsWithin, he] at h <;> simp only [stackPaths, he]
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact congrArg₂ (· + ·) (ih (by omega) h.1) (ih (by omega) h.2)

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackCount
section
/-! # Continuation counts after deterministic stack runs -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq K]

private theorem countFrom_runs (r : Routine K Q) {q q' : Option Q} {s out : Stacks K} {n : ℕ}
    (h : StackRuns r.standalone n q s q' out) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    r.countFrom c (fuel+n) q s = r.countFrom c fuel q' out := by
  induction h with
  | nil => rfl
  | @cons q₀ _ _ _ _ _ _ hs _ ih =>
    cases q₀ with
    | none => cases hs <;> simp [standalone, close] at *
    | some q =>
      cases hs with
      | push h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | pop h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | goto h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih

/-- A deterministic run to a normal return invokes the continuation once,
with exactly the run length deducted from the available budget. -/
theorem Runs.count_eq {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (c : ℕ → Stacks K → ℕ) (fuel : ℕ) : r.count c (fuel + n) s = c fuel out :=
  (countFrom_runs r h c fuel).trans (countFrom_none ..)

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackRuns
section
/-!
# Exact deterministic runs of stack routines

Sequencing adds the costs of its components. A dispatch on the top symbol
consumes one instruction in addition to the run of the selected branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R M : Type*} [DecidableEq K]

theorem Runs.followedBy {a : Routine K Q} {b : Routine K R} {n m : ℕ} {s u out : Stacks K}
    (ha : a.Runs n s u) (hb : b.Runs m u out) : (a.followedBy b).Runs (n + m) s out :=
  (ha.link (a.followedBy b) Sum.inl (some (.inr b.entry)) (fun _ => rfl)).trans
    (hb.link (a.followedBy b) Sum.inr none (fun _ => rfl))

theorem runs_ret (s : Stacks K) : (ret : Routine K Unit).Runs 1 s s :=
  .cons (.goto rfl) (.nil ..)

theorem runs_push (k : K) (b : Bool) (s : Stacks K) :
    (push k b).Runs 1 s (Function.update s k (b :: s k)) :=
  .cons (.push rfl) (.nil ..)

variable (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    {s out : Stacks K} {t : ℕ}

theorem runs_popCase_empty (hs : s k = []) (hm : missing.Runs t s out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hm.link r (Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have hup : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inl missing.entry))) s := by
    simpa only [hs, List.head?_nil, List.tail_nil, hup] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_false {tail : List Bool} (hs : s k = false :: tail)
    (hl : low.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hl.link r (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inl low.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_true {tail : List Bool} (hs : s k = true :: tail)
    (hh : high.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hh.link r (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inr high.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackLoop
section
/-!
# Exact instruction costs of a structured stack loop

An empty pop returns immediately. A nonempty pop spends one instruction before
entering its body, whose normal return either finishes the loop or resumes at
the next pop. The bodies may use any of the stacks, including the stack scanned.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine.Runs

variable {K Q R : Type*} [DecidableEq K]
variable (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
variable {s mid out : Stacks K} {tail : List Bool} {n m : ℕ}

private def nextState (bit : Option Bool) : Option (Unit ⊕ (Q ⊕ R)) :=
  match bit with
  | none => none
  | some false => some (.inr (.inl low.entry))
  | some true => some (.inr (.inr high.entry))

private theorem enter :
    StackStep (popLoop k repeatOn low high).standalone
      (some (popLoop k repeatOn low high).entry) s (nextState low high (s k).head?)
      (Function.update s k (s k).tail) :=
  StackStep.pop rfl

/-- The terminating empty pop preserves the stacks. -/
theorem popLoop_empty (hstack : s k = []) :
    (popLoop k repeatOn low high).Runs 1 s s := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  have hup : Function.update s k ([] : List Bool) = s := by
    rw [← hstack]
    exact Function.update_eq_self k s
  change StackStep _ _ s none (Function.update s k []) at hs
  rw [hup] at hs
  exact .cons hs (.nil ..)

private theorem popLoop_body {b : Bool} (hstack : s k = b :: tail)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid) :
    StackRuns (popLoop k repeatOn low high).standalone (n + 1)
      (some (popLoop k repeatOn low high).entry) s
      (if repeatOn b then some (popLoop k repeatOn low high).entry else none) mid := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  cases b with
  | false =>
    have hb : low.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inl) _ (fun _ => rfl))
  | true =>
    have hb : high.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inr) _ (fun _ => rfl))

/-- A continuing iteration costs one pop plus the body and the remaining loop. -/
theorem popLoop_continue {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = true)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out := by
  have h := popLoop_body k repeatOn low high hstack hbody
  rw [ite_eq_left hrep] at h
  simpa only [Nat.add_comm n 1] using h.trans hrest

/-- The final nonempty iteration costs one pop plus the body. -/
theorem popLoop_stop {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = false)
    (hbody : if b then high.Runs n (Function.update s k tail) out
      else low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out := by
  simpa only [hrep, Bool.false_eq_true, ite_false, Nat.add_comm n 1] using
    popLoop_body k repeatOn low high hstack hbody

theorem popLoop_false_continue (hstack : s k = false :: tail) (hrep : repeatOn false = true)
    (hbody : low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

theorem popLoop_true_continue (hstack : s k = true :: tail) (hrep : repeatOn true = true)
    (hbody : high.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

theorem popLoop_false_stop (hstack : s k = false :: tail) (hrep : repeatOn false = false)
    (hbody : low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out :=
  popLoop_stop k repeatOn low high hstack hrep hbody

theorem popLoop_true_stop (hstack : s k = true :: tail) (hrep : repeatOn true = false)
    (hbody : high.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out :=
  popLoop_stop k repeatOn low high hstack hrep hbody

end RAMTape.Routine.Runs

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StructuredStackTotal
section
/-!
# Bounding all branches of a structured stack program

The continuation receives the remaining fuel on each normal return. A direct
halt always finishes, including a rejecting halt. A binary choice satisfies
the bound exactly when both alternatives satisfy it.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- Every branch from the given local control halts or returns within the available fuel, with
each normal return satisfying the continuation at its remaining fuel and final stack bank. -/
def AllStopsFrom (r : Routine K Q) (cont : ℕ → Stacks K → Prop) :
    ℕ → Option Q → Stacks K → Prop
  | t, none, s => cont t s
  | 0, some _, _ => False
  | t+1, some q, s =>
    match r.code q with
    | .push k b next => r.AllStopsFrom cont t next (Function.update s k (b :: s k))
    | .pop k next => r.AllStopsFrom cont t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.AllStopsFrom cont t next s
    | .choose a b => r.AllStopsFrom cont t a s ∧ r.AllStopsFrom cont t b s
    | .halt _ => True

/-- The all-branches termination condition for a routine started at its entry label, with the
continuation checked on each normal return. -/
abbrev AllStops (r : Routine K Q) (cont : ℕ → Stacks K → Prop) (n : ℕ) (s : Stacks K) :=
  r.AllStopsFrom cont n (some r.entry) s

@[simp] theorem allStopsFrom_none (r : Routine K Q) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) : r.AllStopsFrom c t none s ↔ c t s := by cases t <;> rfl

theorem stopsWithin_close_iff (r : Routine K Q) (outcome : Bool) (t : ℕ) (q : Option Q)
    (s : Stacks K) :
    StopsWithin (r.close outcome) t q s ↔ r.AllStopsFrom (fun n _ => 0 < n) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> simp [StopsWithin, AllStopsFrom]
  | succ t ih =>
    cases q with
    | none => simp [StopsWithin, AllStopsFrom, close]
    | some q =>
      simp only [StopsWithin, close, AllStopsFrom]
      cases r.code q <;> simp only [ih]

theorem allStopsFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R) (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (c : ℕ → Stacks K → Prop) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.AllStopsFrom c t (q.elim resume (some ∘ label)) s ↔
      inner.AllStopsFrom (fun n st => outer.AllStopsFrom c n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, AllStopsFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, id_eq, Function.comp_apply, ih]

theorem allStops_followedBy (a : Routine K Q) (b : Routine K R) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) :
    (a.followedBy b).AllStops c t s ↔ a.AllStops (b.AllStops c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).AllStopsFrom c n (some (.inr b.entry)) st ↔ b.AllStops c n st := by
    simpa only [Option.elim_some, Function.comp_apply, allStopsFrom_none] using
      allStopsFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).AllStopsFrom c t (some (.inl a.entry)) s ↔
    a.AllStopsFrom (fun n st => b.AllStops c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    allStopsFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

/-- A deterministic successful run spends exactly its stated cost and hands every
remaining clock tick to the continuation. -/
theorem Runs.allStops_iff {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (cont : ℕ → Stacks K → Prop) (fuel : ℕ) :
    r.AllStops cont (fuel+n) s ↔ cont fuel out := by
  have aux {a : ℕ} {q q' : Option Q} {u v : Stacks K}
      (run : StackRuns r.standalone a q u q' v) :
      r.AllStopsFrom cont (fuel+a) q u ↔ r.AllStopsFrom cont fuel q' v := by
    induction run with
    | nil => rfl
    | @cons q u _ _ _ _ a hs _ ih =>
      cases q with
      | none => cases hs <;> contradiction
      | some q =>
        cases hs with
        | push he | pop he | goto he =>
          change r.code q = _ at he
          rw [show fuel + (a+1) = (fuel+a)+1 by omega, AllStopsFrom, he]
          exact ih
  simpa only [allStopsFrom_none] using aux h

end RAMTape.Routine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TallyStacks
section
/-! # Unary registers in a fixed bit-stack program

The validator's input offsets are natural numbers. A stack of true marks stores
such a number without placing it in the control. The routines below transfer
or add registers with an exact stack-instruction cost.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

/-- A natural-number value for each tally register. -/
abbrev State (K : Type*) := K → ℕ

variable {K Q : Type*} [DecidableEq K]

/-- Represents each unary register by a stack containing one true bit per unit of its value. -/
def encode (s : State K) : Stacks K := fun k => List.replicate (s k) true

theorem encode_update (s : State K) (k : K) (v : ℕ) :
    Function.update (encode s) k (List.replicate v true) = encode (Function.update s k v) := by
  funext j
  by_cases hj : j = k <;> simp [encode, hj]

theorem increment (s : State K) (k : K) :
    (Routine.push k true).Runs 1 (encode s) (encode (Function.update s k (s k + 1))) := by
  rw [← encode_update, List.replicate_succ]
  exact Routine.runs_push k true _

/-- Loop from a unary count `n` to zero. A body runs once per mark, with its
actual cost and state allowed to vary between iterations. -/
theorem drainRuns (src : K) (body : Routine K Q) (states : ℕ → State K) (cost : ℕ → ℕ)
    (n : ℕ) (hs : ∀ i ≤ n, states i src = i)
    (hb : ∀ i < n, body.Runs (cost i) (encode (Function.update (states (i + 1)) src i))
      (encode (states i))) :
    (Routine.popLoop src (fun _ => true) body body).Runs
      (1 + ∑ i ∈ Finset.range n, (1 + cost i)) (encode (states n)) (encode (states 0)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    exact Routine.Runs.popLoop_empty src (fun _ => true) body body (by simp [encode, hs])
  | succ n ih =>
    have rest := ih (fun i hi => hs i (by omega)) (fun i hi => hb i (by omega))
    have head : encode (states (n+1)) src = true :: List.replicate n true := by
      simp [encode, hs (n+1) le_rfl, List.replicate_succ]
    have one := hb n (Nat.lt_succ_self n)
    rw [← encode_update] at one
    simpa only [Finset.sum_range_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Routine.Runs.popLoop_true_continue src (fun _ => true) body body head rfl one rest

/-- Transfers marks from a source stack to a distinct destination until the source is empty,
adding its tally to the destination. -/
abbrev move (src dst : K) :=
  Routine.popLoop src (fun _ => true) (Routine.push dst true) (Routine.push dst true)

theorem move_runs (src dst : K) (hne : src ≠ dst) (s : State K) :
    (move src dst).Runs (2 * s src + 1) (encode s)
      (encode (Function.update (Function.update s src 0) dst (s dst + s src))) := by
  let f (j : ℕ) := Function.update (Function.update s src j) dst (s dst + (s src - j))
  have h := drainRuns src (Routine.push dst true) f (fun _ => 1) (s src)
    (fun i _ => by simp [f, Function.update_of_ne hne]) (by
      intro i hi
      have hi' : s src - (i+1) + 1 = s src-i := by omega
      have hstate : Function.update (Function.update (f (i+1)) src i) dst
          (Function.update (f (i+1)) src i dst + 1) = f i := by
        ext a
        by_cases he : a = dst
        · subst a
          simp [f, Function.update_of_ne hne.symm, ← hi', Nat.add_assoc]
        · by_cases ha : a = src <;> simp [f, ha, he, hne]
      rw [← hstate]
      exact increment _ _)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [move, hf, f, Nat.mul_comm, Nat.add_comm] using h

private abbrev scatter (src a b : K) :=
  let body := (Routine.push a true).followedBy (Routine.push b true)
  Routine.popLoop src (fun _ => true) body body

private theorem scatter_runs (src a b : K) (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (s : State K) : (scatter src a b).Runs (3*s src+1) (encode s)
    (encode (Function.update (Function.update (Function.update s src 0) a (s a+s src)) b (s b+s src))) := by
  let f (j : ℕ) := Function.update (Function.update (Function.update s src j)
    a (s a + (s src - j))) b (s b + (s src - j))
  let body := (Routine.push a true).followedBy (Routine.push b true)
  have h := drainRuns src body f (fun _ => 2) (s src)
    (fun i _ => by simp [f, hsa, hsb]) (by
      intro i hi
      let pre := Function.update (f (i+1)) src i
      let mid := Function.update pre a (pre a + 1)
      have step := (increment pre a).followedBy (increment mid b)
      have hstate : Function.update mid b (mid b + 1) = f i := by
        have hi' : s src - (i+1) + 1 = s src - i := by omega
        ext z
        by_cases hz : z = b
        · subst z
          simp [f, mid, pre, hab.symm, hsb.symm, ← hi', Nat.add_assoc]
        · by_cases ha : z = a
          · subst z
            simp [f, mid, pre, hz, hsa.symm, ← hi', Nat.add_assoc]
          · by_cases hs : z = src <;> simp [f, mid, pre, hz, ha, hs, hsa, hsb]
      rw [← hstate]
      exact step)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [scatter, body, hf, f, Nat.mul_comm, Nat.add_comm] using h

/-- Preserve the source while adding its contents to the destination. -/
abbrev copyAdd (src dst tmp : K) := (move src tmp).followedBy (scatter tmp src dst)

theorem copyAdd_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : State K) (ht : s tmp = 0) : (copyAdd src dst tmp).Runs (5*s src+2)
      (encode s) (encode (Function.update s dst (s dst+s src))) := by
  let m := Function.update (Function.update s src 0) tmp (s tmp + s src)
  have first := move_runs src tmp hst s
  have second := scatter_runs tmp src dst hst.symm hdt.symm hsd m
  have hfinal : Function.update (Function.update (Function.update m tmp 0) src (m src+m tmp)) dst
      (m dst+m tmp) = Function.update s dst (s dst+s src) := by
    ext a
    by_cases ha : a = dst
    · subst a
      simp [m, ht, hdt, hsd.symm]
    · by_cases h₁ : a = src
      · subst a
        simp [m, ht, ha, hst]
      · by_cases h₂ : a = tmp <;> simp [m, ht, ha, h₁, h₂, hst.symm, hdt.symm]
  rw [hfinal] at second
  have hcost : 2*s src+1 + (3*m tmp+1) = 5*s src+2 := by simp [m, ht]; omega
  rw [← hcost]
  exact first.followedBy second

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TallyConstantRoutines
section
/-! # Fixed literal and clear instructions for unary parameters -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

variable {K : Type*} [DecidableEq K]

/-- The finite control itself specifies the literal number of marks to append. -/
def addConstant (k : K) (a : ℕ) : Routine K (Fin (a+1)) where
  entry := Fin.last a
  code i := if h : i.val = 0 then .goto none else
    .push k true (some ⟨i.val - 1, by have := i.isLt; omega⟩)

theorem addConstant_runs (k : K) (a : ℕ) (s : State K) :
    (addConstant k a).Runs (a+1) (encode s) (encode (Function.update s k (s k+a))) := by
  have aux (j : ℕ) (hj : j ≤ a) (u : State K) :
      StackRuns (addConstant k a).standalone (j+1) (some ⟨j, by omega⟩) (encode u)
        none (encode (Function.update u k (u k+j))) := by
    induction j generalizing u with
    | zero =>
      simp only [Nat.add_zero, Function.update_eq_self]
      exact .cons (.goto rfl) (.nil ..)
    | succ j ih =>
      let v := Function.update u k (u k+1)
      have later := ih (by omega) v
      have hstate : Function.update v k (v k+j) = Function.update u k (u k+(j+1)) := by
        simp only [v, Function.update_self, Function.update_idem]
        congr 1
        omega
      rw [hstate] at later
      have step : StackStep (addConstant k a).standalone (some ⟨j+1, by omega⟩)
          (encode u) (some ⟨j, by omega⟩) (encode v) := by
        rw [show encode v = Function.update (encode u) k (true :: encode u k) from by
          rw [← encode_update, List.replicate_succ]; rfl]
        exact .push (by simp [Routine.standalone, Routine.close, addConstant])
      exact .cons step later
  exact aux a le_rfl s

/-- Pop all marks, returning on the first empty pop. -/
abbrev clear (k : K) := Routine.popLoop k (fun _ => true) (Routine.ret : Routine K Unit) Routine.ret

theorem clear_runs (k : K) (s : State K) :
    (clear k).Runs (2*s k+1) (encode s) (encode (Function.update s k 0)) := by
  have h := drainRuns k Routine.ret (fun j => Function.update s k j) (fun _ => 1) (s k)
    (fun _ _ => by simp) (fun i _ => by
      simp only [Function.update_idem]
      exact Routine.runs_ret _)
  simpa [clear, Function.update_eq_self, Nat.mul_comm, Nat.add_comm] using h

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersTriangle
section
/-!
# Computing the triangular sorting-layer count on unary stacks

The outer counter starts at the source value. After each pop, its remaining
value is copied to the destination and one additional mark is pushed. This
adds the successive integers from the source value down to one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

open Function Routine

variable {K : Type*} [DecidableEq K]

private def triangleBody (counter dst tmp : K) :=
  (copyAdd counter dst tmp).followedBy (push dst true)

private def triangleLoop (counter dst tmp : K) :=
  popLoop counter (fun _ => true) (halt false) (triangleBody counter dst tmp)

/-- Add the number of unordered pairs from `d+1` elements to the destination,
where `d` is the number of unary marks on the source stack. -/
def triangleAdd (src dst counter tmp : K) :=
  (copyAdd src counter tmp).followedBy (triangleLoop counter dst tmp)

private theorem triangleBody_runs (counter dst tmp : K) (hcd : counter ≠ dst)
    (hct : counter ≠ tmp) (hdt : dst ≠ tmp) (s : State K) (ht : s tmp = 0) :
    (triangleBody counter dst tmp).Runs (5 * s counter + 3) (encode s)
      (encode (update s dst (s dst + s counter + 1))) := by
  have hc := copyAdd_runs counter dst tmp hcd hct hdt s ht
  have hp := increment (update s dst (s dst + s counter)) dst
  simpa [triangleBody] using hc.followedBy hp

private theorem choose_succ_two (d : ℕ) : (d + 1).choose 2 = d + d.choose 2 := by
  rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]

private theorem triangleLoop_runs (counter dst tmp : K) (hcd : counter ≠ dst)
    (hct : counter ≠ tmp) (hdt : dst ≠ tmp) (d : ℕ) (s : State K)
    (hd : s counter = d) (ht : s tmp = 0) :
    (triangleLoop counter dst tmp).Runs (1 + 4 * d + 5 * d.choose 2) (encode s)
      (encode (update (update s counter 0) dst (s dst + (d+1).choose 2))) := by
  induction d generalizing s with
  | zero =>
    have he := Runs.popLoop_empty counter (fun _ => true) (halt false) (triangleBody counter dst tmp)
      (s := encode s) (by simp [encode, hd])
    have hreset : update s counter 0 = s := hd ▸ update_eq_self counter s
    simpa [triangleLoop, hreset, update_eq_self] using he
  | succ d ih =>
    let popped := update s counter d
    let mid := update popped dst (s dst + d + 1)
    have hp : popped counter = d := update_self ..
    have hp' : popped dst = s dst := update_of_ne hcd.symm _ _
    have htmp : popped tmp = 0 := (update_of_ne hct.symm _ _).trans ht
    have hmid : mid counter = d := (update_of_ne hcd _ _).trans hp
    have hmidt : mid tmp = 0 := (update_of_ne hdt.symm _ _).trans htmp
    have hpop : update (encode s) counter (List.replicate d true) = encode popped :=
      encode_update s counter d
    have hb : (triangleBody counter dst tmp).Runs (5 * d + 3)
        (update (encode s) counter (List.replicate d true)) (encode mid) := by
      rw [hpop]
      simpa only [hp, hp', mid] using triangleBody_runs counter dst tmp hcd hct hdt popped htmp
    have hr := Runs.popLoop_true_continue counter (fun _ => true) (halt false)
      (triangleBody counter dst tmp) (by simp [encode, hd, List.replicate_succ]) rfl hb
      (ih mid hmid hmidt)
    have hstate : update (update mid counter 0) dst (mid dst + (d + 1).choose 2) =
        update (update s counter 0) dst (s dst + (d + 1 + 1).choose 2) := by
      funext i
      by_cases he : i = dst
      · subst i
        simp only [update_self, mid, choose_succ_two]
        omega
      · by_cases hc : i = counter
        · subst i; simp [update_of_ne hcd]
        · simp [mid, popped, update_of_ne hc, update_of_ne he]
    rw [hstate] at hr
    have hcost : 1 + (5 * d + 3) + (1 + 4 * d + 5 * d.choose 2) =
        1 + 4 * (d + 1) + 5 * (d + 1).choose 2 := by rw [choose_succ_two d]; omega
    simpa only [triangleLoop, hcost] using hr

/-- Exact deterministic tick count. The output updates only the destination. -/
theorem triangleAdd_runs (src dst counter tmp : K)
    (hsc : src ≠ counter) (hst : src ≠ tmp) (hdc : dst ≠ counter) (hdt : dst ≠ tmp)
    (hct : counter ≠ tmp) (s : State K) (hc : s counter = 0) (ht : s tmp = 0) :
    (triangleAdd src dst counter tmp).Runs (3 + 9 * s src + 5 * (s src).choose 2) (encode s)
      (encode (update s dst (s dst + (s src + 1).choose 2))) := by
  let copied := update s counter (s counter + s src)
  have ha := copyAdd_runs src counter tmp hsc hst hct s ht
  have hc' : copied counter = s src := by simp [copied, hc]
  have ht' : copied tmp = 0 := (update_of_ne hct.symm _ _).trans ht
  have hreset : update copied counter 0 = s := by
    rw [show copied = _ from rfl, update_idem, ← hc, update_eq_self]
  have hd' : copied dst = s dst := update_of_ne hdc _ _
  have hb := triangleLoop_runs counter dst tmp hdc.symm hct hdt (s src) copied hc' ht'
  rw [hreset, hd'] at hb
  have hcost : 5 * s src + 2 + (1 + 4 * s src + 5 * (s src).choose 2) =
      3 + 9 * s src + 5 * (s src).choose 2 := by omega
  simpa only [triangleAdd, hcost] using ha.followedBy hb

/-- A quadratic bound for the fixed routine, valid also on a zero source. -/
theorem triangleAdd_cost_le (d : ℕ) : 3 + 9 * d + 5 * d.choose 2 ≤ 20 * (d + 1) ^ 2 := by
  have h : d.choose 2 ≤ d * d := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  nlinarith

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersMultiply
section
/-!
# Fixed unary multiplication for the live input parameters

Transfer the left factor to the outer scratch stack. For each of its tally marks,
restore one mark to the left input and add a copy of the right input to the accumulator.
The two inputs and both scratch stacks are restored at the normal return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

open Routine

variable {K : Type*}

/-- Add the product of the two input tallies to `dst`. -/
def mulAdd (lhs rhs dst outer tmp : K) :=
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  (move lhs outer).followedBy (Routine.popLoop outer (fun _ => true) body body)

variable [DecidableEq K]

/-- Frame for the three stacks that change during the outer loop. -/
private def mulFrame (s : State K) (lhs dst outer : K) (a d n : ℕ) : State K :=
  fun i => if i = lhs then a else if i = dst then d else if i = outer then n else s i

theorem mulAdd_runs (lhs rhs dst outer tmp : K) (hd : [lhs, rhs, dst, outer, tmp].Nodup)
    (s : State K) (ho : s outer = 0) (ht : s tmp = 0) :
    (mulAdd lhs rhs dst outer tmp).Runs (s lhs * (5 * s rhs + 6) + 2)
      (encode s) (encode (Function.update s dst (s dst + s lhs * s rhs))) := by
  simp [List.nodup_cons] at hd
  obtain ⟨⟨hlr, hld, hlo, hlt⟩, ⟨hrd, hro, hrt⟩, ⟨hdo, hdt⟩, hot⟩ := hd
  let frame := mulFrame s lhs dst outer
  have setL (a d n v : ℕ) : Function.update (frame a d n) lhs v = frame v d n := by
    funext i
    by_cases h : i = lhs <;> simp [frame, mulFrame, h]
  have setD (a d n v : ℕ) : Function.update (frame a d n) dst v = frame a v n := by
    funext i
    by_cases h : i = dst <;> simp [frame, mulFrame, h, Ne.symm hld]
  have setO (a d n v : ℕ) : Function.update (frame a d n) outer v = frame a d v := by
    funext i
    by_cases h : i = outer <;> simp [frame, mulFrame, h, Ne.symm hlo, Ne.symm hdo]
  let states (i : ℕ) := frame (s lhs - i) (s dst + (s lhs - i) * s rhs) i
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  have hstates (i : ℕ) (_ : i ≤ s lhs) : states i outer = i := by
    simp [states, frame, mulFrame, Ne.symm hlo, Ne.symm hdo]
  have hbody (i : ℕ) (hi : i < s lhs) :
      body.Runs (1 + (5 * s rhs + 2)) (encode (Function.update (states (i+1)) outer i))
        (encode (states i)) := by
    let a := s lhs - (i + 1)
    let d := s dst + a * s rhs
    have hpop : Function.update (states (i+1)) outer i = frame a d i := setO _ _ _ _
    have hsucc : a + 1 = s lhs - i := by dsimp [a]; omega
    have hpush := increment (frame a d i) lhs
    have hval : (frame a d i) lhs = a := by simp [frame, mulFrame]
    rw [hval, setL] at hpush
    have htmp : (frame (a+1) d i) tmp = 0 := by
      simp [frame, mulFrame, Ne.symm hlt, Ne.symm hdt, Ne.symm hot, ht]
    have hcopy := copyAdd_runs rhs dst tmp hrd hrt hdt (frame (a+1) d i) htmp
    have hright : (frame (a+1) d i) rhs = s rhs := by
      simp [frame, mulFrame, Ne.symm hlr, hrd, hro]
    have hdst : (frame (a+1) d i) dst = d := by simp [frame, mulFrame, Ne.symm hld]
    rw [hright, hdst, setD] at hcopy
    have hout : frame (a+1) (d + s rhs) i = states i := by
      unfold states
      rw [← hsucc, Nat.succ_mul]
      simp [d, Nat.add_assoc]
    rw [hpop, ← hout]
    exact hpush.followedBy hcopy
  have hloop := drainRuns outer body states (fun _ => 1 + (5 * s rhs + 2)) (s lhs) hstates hbody
  have hmove := move_runs lhs outer hlo s
  have hstart : Function.update (Function.update s lhs 0) outer (s outer + s lhs) = states (s lhs) := by
    funext i
    by_cases he : i = lhs <;> by_cases he' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo]
  have hend : states 0 = Function.update s dst (s dst + s lhs * s rhs) := by
    funext i
    by_cases he : i = dst <;> by_cases he' : i = lhs <;> by_cases he'' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo, Ne.symm hld]
  rw [hstart] at hmove
  rw [hend] at hloop
  have h := hmove.followedBy hloop
  convert! h using 1
  simp
  ring

end RAMTape.Tally

end VPVNP
end Computability
end OAI
end
