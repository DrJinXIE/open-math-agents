-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0224x0
import OAI.Computability.RationalHitting.UnaryArithmetic
import Mathlib.Data.Nat.Bitwise
import OAI.Fused.B0195
import OAI.Fused.B0158b
import OAI.Fused.B0177
import OAI.Fused.B0025
import OAI.Fused.B0076x4

-- SOURCE OAI.Computability.BorderVNP.CellBitFeasible
section
/-! # Reading an indexed bit from a binary word in polynomial time

The index itself is binary. The bounded scan runs at most once per digit of the word,
including when the numerical index lies far beyond the end.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage Function

private def tailProcedure : Procedure BitWord.val BitWord.val (fun w => ⟨w.val.tail⟩) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .drop ()
  bound := TimeBound.variable
  correct w := by
    refine ⟨1, by simp, ?_⟩
    simpa [single] using Eval.drop () (single () w.val)
  size w := by simp; omega

private def headProcedure : Procedure BitWord.val boolCode (fun w => w.val.headD false) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () false) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () true))
  bound := 2*TimeBound.variable + 4
  correct w := by
    rcases w with ⟨_ | ⟨b,l⟩⟩
    · refine ⟨2, by simp, ?_⟩
      have h : Eval (.push () false) (single () []) (single () [false]) 1 := by
        simpa [single] using Eval.push () false (single () [])
      exact Eval.branchNone (by simp) h
    · have h := Eval.seq (eval_clear_single () (b::l)) (Eval.push () b (fun _ : Unit => []))
      have e : Eval (.seq (clear ()) (.push () b)) (single () (b::l)) (single () [b])
          (2*(b::l).length + 3) := by convert h using 1 <;> simp [single]; omega
      refine ⟨1 + (2*(b::l).length + 3), by simp; omega, ?_⟩
      cases b
      · exact Eval.branchFalse (ls := l) (by simp) e
      · exact Eval.branchTrue (ls := l) (by simp) e
  size w := by simp

private abbrev BitState := BitWord × ℕ

private def step (s : BitState) : BitState :=
  if s.2 = 0 then s else (⟨s.1.val.tail⟩,s.2-1)

open Address
open private nat_sub from OAI.Fused.B0224x0

private theorem step_poly : Poly step := by
  have hp : Poly (fun s : BitState => s.2-1) := nat_sub.comp (show Poly (fun s : BitState => (s.2,1)) by fun_prop)
  have ht : Poly (fun s : BitState => BitWord.mk s.1.val.tail) :=
    (show Poly (fun w : BitWord => BitWord.mk w.val.tail) from ⟨tailProcedure⟩).comp Poly.fst
  exact (Poly.cond (Poly.natZero.comp Poly.snd) Poly.id (ht.pair hp)).of_eq (by simp [step])

private theorem step_size (s : BitState) : (Coding.code (step s)).length ≤ (Coding.code s).length := by
  by_cases h : s.2 = 0
  · simp [step, h]
  · change (pairCode BitWord.val Nat.bits (step s)).length ≤ (pairCode BitWord.val Nat.bits s).length
    simp only [step, h, ↓reduceIte]
    simp only [pairCode_length, Nat.size_eq_bits_len, List.length_tail]
    have := Nat.size_le_size (Nat.sub_le s.2 1)
    omega

private theorem iterate_size (s : BitState) (k : ℕ) :
    (Coding.code (step^[k] s)).length ≤ (Coding.code s).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply']; exact (step_size _).trans ih

private theorem scan_correct (l : List Bool) (i : ℕ) :
    ((step^[l.length] (⟨l⟩,i)).1.val.headD false) = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero =>
      have fixed : step (⟨b::l⟩,0) = (⟨b::l⟩,0) := rfl
      rw [iterate_fixed fixed]; rfl
    | succ i =>
      rw [List.length_cons, iterate_succ_apply]
      exact ih i

/-- A concrete binary stack procedure for arbitrary bit positions. Its clock is polynomial
in the binary input length even when the requested bit is beyond the word. -/
theorem testBit_poly : Poly (fun a : ℕ × ℕ => a.1.testBit a.2) := by
  have hi := step_poly.iterate TimeBound.variable (by
    intro n s i _
    have h := iterate_size s i
    simp only [TimeBound.eval_variable, pairCode_length]
    omega)
  have hw : Poly (fun n : ℕ => BitWord.mk n.bits) :=
    (Feasible.id Nat.bits).recode _ _ _ id (by intro n; rfl) (by intro n; rfl)
  have hs : Poly (fun a : ℕ × ℕ => (Unary.mk a.1.bits.length, (BitWord.mk a.1.bits,a.2))) :=
    (Poly.natBitLength.comp Poly.fst).pair ((hw.comp Poly.fst).pair Poly.snd)
  have hh : Poly (fun w : BitWord => w.val.headD false) := ⟨headProcedure⟩
  apply (hh.comp (Poly.fst.comp (hi.comp hs))).of_eq
  intro a
  rw [scan_correct, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFragmentControl
section
/-! # Branching, private allocation, and record loops for sparse generator programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape

variable {K T : Type} [DecidableEq K] [DecidableEq T] [Fintype T]

/-- Hide a set of named work registers at a fragment boundary. -/
def hide (r : Fragment (K ⊕ T)) : Fragment K where
  Scratch := T ⊕ r.Scratch
  body := r.body.onPorts (Equiv.sumAssoc ..)

/-- Clean auxiliary registers on both ends of a call permit hiding them from its caller. -/
theorem runs_hide {r : Fragment (K ⊕ T)} {t : ℕ} {s u : Stacks K}
    (h : r.Runs t (Sum.elim s (fun _ => [])) (Sum.elim u (fun _ => []))) :
    r.hide.Runs t s u := by
  apply r.body.runs_onPorts_framed (Equiv.sumAssoc ..).injective h
  · rintro ((k|j)|z) <;> rfl
  · rintro ((k|j)|z) <;> rfl
  · intro p hp; exact (hp ((Equiv.sumAssoc ..).symm p) ((Equiv.sumAssoc ..).apply_symm_apply p)).elim

/-- Pop a row tag and dispatch to the selected fragment. Missing tags reject. -/
def select (k : K) (lo hi : Fragment K) : Fragment K where
  Scratch := lo.Scratch ⊕ hi.Scratch
  body := .ofRoutine (Routine.popCase (.inl k) (Routine.halt false)
    (lo.body.onPorts (Sum.map id Sum.inl)).body (hi.body.onPorts (Sum.map id Sum.inr)).body)

private theorem bank_pop (r : Fragment K) (s : Stacks K) (k : K) (v : List Bool) :
    Function.update (r.bank s) (.inl k) v = r.bank (Function.update s k v) := by
  funext i
  rcases i with l | z
  · by_cases h : l = k <;> simp [bank, h]
  · simp [bank]

/-- A zero tag selects only the low branch, preserving the caller's other registers. -/
theorem runs_select_false {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = false :: v) (h : lo.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_false (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply lo.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- A one tag selects only the high branch. -/
theorem runs_select_true {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = true :: v) (h : hi.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_true (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply hi.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Consume a one marker before each body invocation, ending on an empty stream. -/
def each (k : K) (r : Fragment K) : Fragment K where
  Scratch := r.Scratch
  body := .ofRoutine (Routine.popLoop (.inl k) (fun _ => true) (.halt false) r.body.body)

/-- An exhausted input has one terminating pop. -/
theorem each_empty (k : K) (r : Fragment K) (s : Stacks K) (hs : s k = []) :
    (each k r).Runs 1 s s :=
  Routine.Runs.popLoop_empty (s := r.bank s) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = _ from hs)

/-- The next marked iteration costs exactly one additional pop. -/
theorem each_cons {k : K} {r : Fragment K} {s u v : Stacks K} {rest : List Bool} {t d : ℕ}
    (hs : s k = true :: rest) (hr : r.Runs t (Function.update s k rest) u)
    (hnext : (each k r).Runs d u v) : (each k r).Runs (1+t+d) s v := by
  apply Routine.Runs.popLoop_true_continue (s := r.bank s) (mid := r.bank u) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = true :: rest from hs) rfl _ hnext
  erw [bank_pop r s k rest]
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactDecode
section
/-!
# Decoding a word-padded private bitstream

Each payload bit is preceded by a one tag. A zero tag terminates the payload,
after which every remaining bit must be zero. The decoder reverses the payload
onto one private stack while it reads, then restores the original order on the
destination. A truncated tag or a nonzero padding bit leads to a rejecting halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.RAMTape CellMacro.Generator

/-- Tagged data bits with a mandatory zero terminator. -/
abbrev frameBits := CellMacro.FieldDecoder.frame

/-- A fixed set of parser and output labels. -/
inductive Phase where
  | tag | digit | save (b : Bool) | padding | restore | emit (b : Bool) | reject
  deriving DecidableEq, Fintype

variable {K : Type} [DecidableEq K]

private def routine (src dst : K) : Routine (K ⊕ Unit) Phase where
  entry := .tag
  code
    | .tag => .pop (.inl src) fun
      | none => some .reject
      | some true => some .digit
      | some false => some .padding
    | .digit => .pop (.inl src) fun b => some (b.elim .reject Phase.save)
    | .save b => .push (.inr ()) b (some .tag)
    | .padding => .pop (.inl src) fun
      | none => some .restore
      | some false => some .padding
      | some true => some .reject
    | .restore => .pop (.inr ()) fun b => b.map Phase.emit
    | .emit b => .push (.inl dst) b (some .restore)
    | .reject => .halt false

/-- A returning fixed-control decoder with one private bit stack. -/
def decode (src dst : K) : Fragment K where
  Scratch := Unit
  body := .ofRoutine (routine src dst)

private def bank (s : Stacks K) (src dst : K) (input output back : List Bool) : Stacks (K ⊕ Unit) :=
  Sum.elim (Function.update (Function.update s src input) dst output) (fun _ => back)

private theorem at_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b : List Bool) :
    bank s src dst i o b (.inl src) = i := by simp [bank, hd]

private theorem at_dst (s : Stacks K) (src dst : K) (i o b : List Bool) :
    bank s src dst i o b (.inl dst) = o := by simp [bank, -Sum.elim_update_left]

private theorem at_back (s : Stacks K) (src dst : K) (i o b : List Bool) :
    bank s src dst i o b (.inr ()) = b := rfl

private theorem set_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl src) x = bank s src dst x o b := by
  funext p
  rcases p with k | u
  · by_cases h : k = src <;> by_cases j : k = dst <;> simp_all [bank, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

private theorem set_dst (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl dst) x = bank s src dst i x b := by
  funext p
  rcases p with k | u
  · by_cases h : k = dst <;> simp [bank, h, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

private theorem set_back (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inr ()) x = bank s src dst i o x := by
  funext p
  rcases p with k | ⟨⟩ <;> simp [bank, -Sum.elim_update_left]

section

variable (s : Stacks K) {src dst : K} (hd : src ≠ dst)

local notation "M" => Routine.standalone (routine src dst)
local notation "B" => bank s src dst

local macro "decode_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp (disch := assumption) only [at_src, at_dst, at_back, set_src, set_dst, set_back,
    List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
    Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])

include hd in
private theorem scan (payload suffix out back : List Bool) :
    StackRuns M (3*payload.length) (some .tag) (B (frameBits payload ++ suffix) out back)
      (some .tag) (B (false :: suffix) out (payload.reverse ++ back)) := by
  induction payload generalizing back with
  | nil => exact .nil ..
  | cons bit rest ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*rest.length + 3 = 3*rest.length+1+1+1 by omega]
    simp only [frameBits, CellMacro.FieldDecoder.frame, List.cons_append, List.reverse_cons,
      List.append_assoc]
    decode_step
    decode_step
    decode_step
    exact ih _

include hd in
private theorem zeros (pad : ℕ) (suffix out back : List Bool) :
    StackRuns M pad (some .padding) (B (List.replicate pad false ++ suffix) out back)
      (some .padding) (B suffix out back) := by
  induction pad with
  | zero => exact .nil ..
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    decode_step
    exact ih

private theorem restore (back out : List Bool) :
    StackRuns M (2*back.length+1) (some .restore) (B [] out back) none
      (B [] (back.reverse ++ out) []) := by
  induction back generalizing out with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    decode_step
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*bs.length+2+1 = (2*bs.length+1)+1+1 by omega]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    decode_step
    decode_step
    exact ih _

private theorem startBank (s : Stacks K) (src dst : K) :
    (decode src dst).bank s = bank s src dst (s src) (s dst) [] := by
  simp [decode, bank, Fragment.bank]

/-- The decoder consumes the entire source, writes the payload in original order
and empties its scratch. All public stacks outside the two indicated ports retain
their original contents. The clock is exact, including the two empty-stack checks. -/
theorem decode_run {src dst : K} (different : src ≠ dst) (payload : List Bool) (pad : ℕ)
    (s : Stacks K) (input : s src = frameBits payload ++ List.replicate pad false)
    (empty : s dst = []) :
    (decode src dst).Runs (5*payload.length + pad + 3) s
      (Function.update (Function.update s src []) dst payload) := by
  have read := scan s different payload (List.replicate pad false) [] []
  rw [List.append_nil] at read
  have stop : StackRuns (routine src dst).standalone 1 (some .tag)
      (bank s src dst (false :: List.replicate pad false) [] payload.reverse) (some .padding)
      (bank s src dst (List.replicate pad false) [] payload.reverse) := by
    decode_step
    exact .nil ..
  have padding := zeros s different pad [] [] payload.reverse
  rw [List.append_nil] at padding
  have done : StackRuns (routine src dst).standalone 1 (some .padding)
      (bank s src dst [] [] payload.reverse) (some .restore) (bank s src dst [] [] payload.reverse) := by
    decode_step
    exact .nil ..
  have copy := restore s (src := src) (dst := dst) payload.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at copy
  have all := (((read.trans stop).trans padding).trans done).trans copy
  rw [show 5*payload.length+pad+3 = 3*payload.length+1+pad+1+(2*payload.length+1) by omega]
  change StackRuns (routine src dst).standalone _ _ ((decode src dst).bank s) _ _
  rw [startBank, input, empty]
  exact all


include hd in
private theorem bad_padding (bits out back : List Bool)
    (bad : ¬ ∃ pad, bits = List.replicate pad false) :
    ∃ t ≤ bits.length, ∃ u, StackRuns M t (some .padding) (B bits out back) (some .reject) u := by
  induction bits with
  | nil => exact (bad ⟨0, rfl⟩).elim
  | cons bit bits ih =>
    cases bit with
    | false =>
      obtain ⟨t, ht, u, run⟩ := ih (by
        rintro ⟨n, rfl⟩
        exact bad ⟨n+1, List.replicate_succ.symm⟩)
      refine ⟨t+1, by simpa using ht, u, ?_⟩
      decode_step
      exact run
    | true =>
      refine ⟨1, by simp, B bits out back, ?_⟩
      decode_step
      exact .nil ..

include hd in
private theorem bad_tags (bits out back : List Bool)
    (bad : ¬ ∃ payload pad, bits = frameBits payload ++ List.replicate pad false) :
    ∃ t ≤ 2*bits.length+1, ∃ u, StackRuns M t (some .tag) (B bits out back) (some .reject) u := by
  match bits with
  | [] =>
    refine ⟨1, by simp, B [] out back, ?_⟩
    decode_step
    exact .nil ..
  | false :: tail =>
    obtain ⟨t, ht, u, run⟩ := bad_padding s hd tail out back (by
      rintro ⟨n, rfl⟩
      exact bad ⟨[], n, rfl⟩)
    refine ⟨t+1, by simp only [List.length_cons]; omega, u, ?_⟩
    decode_step
    exact run
  | [true] =>
    refine ⟨2, by decide, B [] out back, ?_⟩
    decode_step
    decode_step
    exact .nil ..
  | true :: b :: tail =>
    obtain ⟨t, ht, u, run⟩ := bad_tags tail out (b :: back) (by
      rintro ⟨payload, n, rfl⟩
      exact bad ⟨b :: payload, n, rfl⟩)
    refine ⟨t+1+1+1, by simp only [List.length_cons]; omega, u, ?_⟩
    decode_step
    decode_step
    decode_step
    exact run

/-- Every malformed source reaches an actual rejecting instruction in linear time.
The destination and other caller stacks may contain arbitrary data at entry. -/
theorem decode_rejects {src dst : K} (different : src ≠ dst) (s : Stacks K)
    (bad : ¬ ∃ payload pad, s src = frameBits payload ++ List.replicate pad false) :
    ∃ t ≤ 2*(s src).length+1, ∃ q u,
      StackRuns (decode src dst).body.body.standalone t (some (decode src dst).body.body.entry)
        ((decode src dst).bank s) (some q) u ∧ (decode src dst).body.body.code q = .halt false := by
  obtain ⟨t, ht, u, run⟩ := bad_tags s different (s src) (s dst) [] bad
  exact ⟨t, ht, .reject, u, startBank s src dst ▸ run, rfl⟩

end

private theorem step_eq {K Q : Type*} [DecidableEq K] {C : StackCode K Q} {q s q₁ s₁ q₂ s₂}
    (a : StackStep C q s q₁ s₁) (b : StackStep C q s q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  cases a <;> cases b <;> simp_all

private theorem halt_eq {K Q : Type*} [DecidableEq K] {C : StackCode K Q} {n k q s q₁ s₁ q₂ s₂ x y}
    (a : StackRuns C n q s q₁ s₁) (b : StackRuns C k q s q₂ s₂)
    (hx : C q₁ = .halt x) (hy : C q₂ = .halt y) : q₁ = q₂ := by
  induction a generalizing k with
  | nil =>
    cases b with
    | nil => rfl
    | cons hs _ => cases hs <;> simp_all
  | cons step _ ih =>
    cases b with
    | nil => cases step <;> simp_all
    | cons step' tail =>
      obtain ⟨rfl, rfl⟩ := step_eq step step'
      exact ih tail hx


/-- The decoder returns normally on precisely the tagged strings with a terminator
and all-zero padding. -/
theorem decode_returns_iff {src dst : K} (different : src ≠ dst) (s : Stacks K) (empty : s dst = []) :
    (∃ t u, (decode src dst).Runs t s u) ↔
      ∃ payload pad, s src = frameBits payload ++ List.replicate pad false := by
  constructor
  · rintro ⟨k, u, ret⟩
    by_contra bad
    obtain ⟨_, _, q, _, run, halted⟩ := decode_rejects different s bad
    have impossible : some q = none := halt_eq run ret halted rfl
    contradiction
  · rintro ⟨payload, pad, input⟩
    exact ⟨_, _, decode_run different payload pad s input empty⟩

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactMachine
section
/-!
# Executing the sparse cell generator and its emitted signed instructions

The compact input starts on one named stack. A finite deterministic preparation routine
decodes it and generates bytecode privately. The generated bits are reversed onto the
stream port before the fixed interpreter starts. No expanded bytecode is fetched in the
outer RAM burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.RAMTape

/-- Move the generator's reverse-order output onto the emptied row stack. -/
def reverseStream : Fragment IO :=
  Fragment.plain (VPVNP.EvaluatorRadixDivision.reverseOnto IO.out IO.row)

/-- Reversing the completed private stream consumes two stack steps per bit and one exit. -/
theorem reverseStream_run (bits : List Bool) :
    reverseStream.Runs (2*bits.length + 1) (io [] [] bits.reverse) (io bits [] []) := by
  apply Fragment.runs_plain
  simpa [io] using VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := IO.out) (dst := IO.row)
    (by decide) (io [] [] bits.reverse) (io bits [] []) rfl (by simp [io]) (by
      intro k ho hr
      cases k <;> simp_all [io])

/-- All three deterministic stages share the same row, environment and output stacks. -/
def prepare (decode generate : Fragment IO) : Fragment IO := decode.seq (generate.seq reverseStream)

/-- The exact preparation cost adds decoder and generator steps to the private reverse sweep. -/
theorem prefix_run (decode generate : Fragment IO) {wire payload bits : List Bool} {a b : ℕ}
    (parse : decode.Runs a (io [] wire []) (io payload [] []))
    (expand : generate.Runs b (io payload [] []) (io [] [] bits.reverse)) :
    (prepare decode generate).Runs (a + (b + (2*bits.length+1))) (io [] wire []) (io bits [] []) :=
  Fragment.runs_seq _ _ parse (Fragment.runs_seq _ _ expand (reverseStream_run bits))

/-- Ports of the evaluator after the private generator has returned. -/
def bytePort (prep : Fragment IO) : CellMacro.Port → IO ⊕ prep.Scratch
  | .stream => .inl .row
  | .values => .inl .env
  | .scratch => .inl .out

private theorem bytePort_injective (prep : Fragment IO) : Function.Injective (bytePort prep) := by
  intro x y h; cases x <;> cases y <;> simp_all [bytePort]

/-- Finite controls of the deterministic preparation and the signed evaluator. -/
abbrev Label (prep : Fragment IO) := prep.body.State ⊕ CellMacro.State

/-- Initial Boolean flags and fetch instruction of the signed cell interpreter. -/
def byteStart : CellMacro.State := (⟨true,false⟩,.fetch)

/-- Returning from preparation enters bytecode fetch in the same instruction step. -/
def program (prep : Fragment IO) : StackCode (IO ⊕ prep.Scratch) (Label prep)
  | .inl q => (prep.body.body.code q).rename id (fun r => r.elim (.inr byteStart) Sum.inl)
  | .inr q => (CellMacro.code q).rename (bytePort prep) Sum.inr

/-- Sign at terminal instructions of the actual combined finite table. -/
def negative (prep : Fragment IO) : Label prep → Bool :=
  Sum.elim (fun _ => false) CellMacro.negative

private theorem installed (prep : Fragment IO) (bits : List Bool) :
    installStacks (bytePort prep) (prep.bank (io bits [] [])) (CellMacro.bank bits [] []) =
      prep.bank (io bits [] []) := by
  apply installStacks_eq (bytePort_injective prep)
  intro k; cases k <;> rfl

/-- One complete finite signed table, with a deterministic front end and genuine fresh
choices in its bytecode. Its signed sum on a compact description is the cell value. -/
theorem stack_value (prep : Fragment IO) (wire : List Bool) (ops : List CellMacro.Op)
    {cost clock : ℕ} (compiled : prep.Runs cost (io [] wire []) (io (CellMacro.stream ops) [] []))
    (time : cost + CellMacro.budget ops ≤ clock) :
    StopsWithin (program prep) clock (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ∧
      TeamStack.paths (program prep) (negative prep) clock (.inl prep.body.body.entry)
        (prep.bank (io [] wire [])) = CellMacro.value ops ⟨true,false⟩ [] := by
  let available := clock-cost
  have clockEq : clock = available + cost := by dsimp [available]; omega
  have room : CellMacro.budget ops ≤ available := by dsimp [available]; omega
  have prepRun := TeamLink.routine_id compiled (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  have vm := CellMacro.execute ops ⟨true,false⟩ [] available room
  have stop := (stopsWithin_lift (target := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])).2 vm.1
  have count := TeamGuard.paths_lift (target := program prep) (neg := CellMacro.negative)
    (neg' := negative prep) (bytePort prep) (bytePort_injective prep) Sum.inr
    (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl) (fun _ => rfl) available
    byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [installed] at stop count
  rw [clockEq, prepRun.stopsWithin_iff, TeamGuard.runs_paths prepRun]
  exact ⟨stop, count.trans vm.2⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactFrame
section
/-! # Word packing for the compact private cell input

The outer team stores the generator descriptor as little-endian machine words.
A presence bit precedes each payload digit. A zero terminator ends the descriptor,
and the last word is padded with zeros up to the machine width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

private theorem frame_length (bs : List Bool) :
    (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frameBits, CellMacro.FieldDecoder.frame] at ih ⊢; omega

/-- Number of physical words occupied by the terminated, padded input descriptor. -/
def wordCount (w : ℕ) (payload : List Bool) := (2*payload.length+1+w-1)/w

/-- Unused bits in the final word of the packed descriptor. -/
def padding (w : ℕ) (payload : List Bool) := wordCount w payload * w - (2*payload.length+1)

private theorem room {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    2*payload.length+1 ≤ wordCount w payload * w ∧
      wordCount w payload * w < 2*payload.length+1+w := by
  let l := 2*payload.length+1
  have h := Nat.div_add_mod (l+w-1) w
  rw [Nat.mul_comm] at h
  have hmod := Nat.mod_lt (l+w-1) hw
  change l ≤ (l+w-1)/w*w ∧ (l+w-1)/w*w < l+w
  omega

/-- The canonical packing uses fewer than one word of zero padding. -/
theorem padding_lt {w : ℕ} (hw : 0 < w) (payload : List Bool) : padding w payload < w := by
  have h := room hw payload
  unfold padding
  omega

private def firstWord (w : ℕ) (bs : List Bool) : Word w :=
  (bitsValue (fun j : Fin w => bs[j.val]?.getD false)).toFin

private def blocks (w : ℕ) : ℕ → List Bool → List (Word w)
  | 0, _ => []
  | n+1, bs => firstWord w bs :: blocks w n (bs.drop w)

private theorem length_blocks (w n : ℕ) (bs : List Bool) : (blocks w n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [blocks,ih]

private theorem firstWord_bits (w : ℕ) (bs : List Bool) (hw : w ≤ bs.length) :
    List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) = bs.take w := by
  have val (j : Fin w) : (firstWord w bs).val.testBit j.val = bs[j.val]?.getD false := bitsValue_bit _ j
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw]
  · intro j h₁ _
    have hj : j < w := by simpa using h₁
    simp [val, List.getElem?_eq_getElem (hj.trans_le hw)]

private theorem unpack_blocks (w n : ℕ) (bs : List Bool) (fit : bs.length = n*w) :
    TeamPrivateCall.inputBits (blocks w n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have h : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst bs
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    change List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) ++
      TeamPrivateCall.inputBits (blocks w n (bs.drop w)) = bs
    rw [firstWord_bits w bs (by omega), ih _ (by simp [fit]), List.take_append_drop]

/-- Store the framed payload in consecutive words with the least significant bit first. -/
def pack (w : ℕ) (payload : List Bool) : List (Word w) :=
  blocks w (wordCount w payload) (frameBits payload ++ List.replicate (padding w payload) false)

/-- The physical read interval uses exactly the ceiling of the framed bit length divided by width. -/
theorem length_pack (w : ℕ) (payload : List Bool) :
    (pack w payload).length = (2*payload.length+1+w-1)/w := length_blocks ..

/-- The genuine private input operation recovers every prefix marker, digit and padding bit. -/
theorem inputBits_pack {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    TeamPrivateCall.inputBits (pack w payload) =
      frameBits payload ++ List.replicate (padding w payload) false := by
  apply unpack_blocks
  simp only [List.length_append, List.length_replicate, frame_length, padding]
  have h := (room hw payload).1
  omega

/-- On the actual word burst the fixed parser consumes the input, leaves the ordered
payload in the destination, and takes at most three steps per input bit. -/
theorem decode_packed {K : Type} [DecidableEq K] {src dst : K} (different : src ≠ dst)
    {w : ℕ} (hw : 0 < w) (payload : List Bool) (s : VPVNP.RAMTape.Stacks K)
    (input : s src = TeamPrivateCall.inputBits (pack w payload)) (empty : s dst = []) :
    ∃ t ≤ 3*((pack w payload).length*w), (decode src dst).Runs t s
      (Function.update (Function.update s src []) dst payload) := by
  refine ⟨_,?_,decode_run different payload (padding w payload) s (input.trans (inputBits_pack hw payload)) empty⟩
  have n := TeamPrivateCall.inputBits_length (pack w payload)
  rw [inputBits_pack hw, List.length_append, frame_length, List.length_replicate] at n
  omega

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactWriteBits
section
/-! # Individual bits of the packed cell descriptor

Even positions before the terminator contain one tags, and odd positions hold
the payload bits. At and beyond the terminator the stream is all zero. Reading
a bit by its word quotient and little-endian remainder gives this same stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM

/-- The infinite zero extension of the terminated bit frame. -/
def letter (xs : List Bool) (j : ℕ) : Bool := (frameBits xs)[j]?.getD false

/-- The word containing bit address `j`, with zero beyond the packed array. -/
def atWord (w : ℕ) (xs : List Bool) (j : ℕ) : Word w := ((pack w xs)[j/w]?).getD 0

private theorem letter_cons (b : Bool) (xs : List Bool) (j : ℕ) :
    letter (b :: xs) (j+2) = letter xs j := rfl

/-- Each payload digit starts with a one tag. -/
theorem letter_tag (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [Nat.mul_succ, letter_cons, ih (by simpa using hi)]

/-- Immediately after its tag comes the original payload digit. -/
theorem letter_data (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i+1) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 2*(i+1)+1 = (2*i+1)+2 by omega, letter_cons]
      exact ih (by simpa using hi)

/-- The terminator and all remaining positions are zero. -/
theorem letter_end (xs : List Bool) {j : ℕ} (hj : 2*xs.length ≤ j) : letter xs j = false := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    exact (letter_cons b xs k).trans (ih (by omega))

private theorem input_bit {w : ℕ} (words : List (Word w)) (row col : ℕ) (hc : col < w) :
    (TeamPrivateCall.inputBits words)[row*w+col]?.getD false = (words[row]?.getD 0).val.testBit col := by
  induction words generalizing row with
  | nil => simp [TeamPrivateCall.inputBits]
  | cons x xs ih =>
    change ((List.ofFn (fun i : Fin w => x.val.testBit i.val)) ++ TeamPrivateCall.inputBits xs)[row*w+col]?.getD false = _
    cases row with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some]
      rw [List.getElem?_append_left (by simpa using hc)]
      simp [hc]
    | succ row =>
      rw [Nat.succ_mul, List.getElem?_append_right (by simp; omega), List.length_ofFn,
        show row*w+w+col-w = row*w+col by omega]
      exact ih row

private theorem padded_letter (xs : List Bool) (pad j : ℕ) :
    (frameBits xs ++ List.replicate pad false)[j]?.getD false = letter xs j := by
  by_cases h : j < (frameBits xs).length
  · exact congrArg (fun o => o.getD false) (List.getElem?_append_left h)
  · have hz : (frameBits xs)[j]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega), letter, hz, List.getElem?_replicate]
    split <;> rfl

/-- Row and lane addressing reads the corresponding position of the original frame. -/
theorem packed_word_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (row col : ℕ) (hc : col < w) :
    (((pack w xs)[row]?).getD 0).val.testBit col = letter xs (row*w+col) := by
  rw [← input_bit _ row col hc, inputBits_pack hw, padded_letter]

/-- Quotient and remainder select the actual word and the little-endian lane. -/
theorem atWord_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) :
    (atWord w xs j).val.testBit (j%w) = letter xs j := by
  rw [atWord, packed_word_bit hw xs (j/w) (j%w) (Nat.mod_lt j hw),
    Nat.mul_comm (j/w), Nat.div_add_mod]

/-- The packed interval includes the word holding the terminator, even at a word boundary. -/
theorem wordCount_terminator {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    wordCount w xs = (2*xs.length)/w + 1 := by
  unfold wordCount
  rw [show 2*xs.length+1+w-1 = 2*xs.length+w by omega, Nat.add_div_right _ hw]

/-- Every data and tag position, as well as the terminator, has a word in the array. -/
theorem word_in_range {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) (hj : j ≤ 2*xs.length) :
    j/w < (pack w xs).length := by
  rw [length_pack, ← wordCount, wordCount_terminator hw]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right hj)

/-- No high bits of the final word need writing. At a word boundary this says
the entire last word, containing the terminator and padding, is zero. -/
theorem last_partial {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    (atWord w xs (2*xs.length)).val % 2^(2*xs.length%w) = (atWord w xs (2*xs.length)).val := by
  apply Nat.mod_eq_of_lt
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases lane : i < w
  · rw [atWord, packed_word_bit hw xs _ _ lane]
    apply letter_end
    have h := Nat.div_add_mod (2*xs.length) w
    rw [Nat.mul_comm] at h
    omega
  · apply Nat.testBit_lt_two_pow
    exact (atWord w xs (2*xs.length)).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrivateBudget
section
/-! # Private cell input and execution bounds at the physical word interface

The expanded incidence weight and the delivered input bits have different exponents in
Proposition 7.2. A quadratic contribution in the incidence weight still fits the private
input allowance. Fixed polynomial costs in binary index lengths are absorbed by the choice
of the batch exponent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales RoutingISA

/-- A nonempty word width uses at most one physical word per framed input bit. -/
theorem packed_words_le_framed {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    (CompactFrame.pack w payload).length ≤ 2*payload.length+1 := by
  rw [CompactFrame.length_pack, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]
  let l := 2*payload.length+1
  change l+w-1 < l.succ*w
  have := Nat.mul_le_mul_left l (show 1 ≤ w from hw)
  rw [Nat.mul_one] at this
  rw [Nat.succ_mul]
  omega

private theorem logWidth_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have h : 2 ≤ 2*(n:ℝ)*r := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith
  have : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h
  have hceil : (1:ℝ) ≤ logWidth r n := this.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem compact_scale {M E n : ℕ} (hn : 1 ≤ n) (hM : M ≤ width n (1/5))
    (hE : E ≤ width n (1/4)) :
    ((M:ℝ)+1)^2+E+1 ≤ 6*(n:ℝ)^(2/5:ℝ) ∧
      ((M:ℝ)+E+1)^96 ≤ 3^96*(n:ℝ)^(24:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hm : (M:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have he : (E:ℝ) ≤ (n:ℝ)^(1/4:ℝ) :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/5)
  have h25 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/5:ℝ) ≤ 1/4)
  have h40 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/4:ℝ) ≤ 2/5)
  constructor
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+1)
      (show (M:ℝ)+1 ≤ 2*(n:ℝ)^(1/5:ℝ) by linarith) 2
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/5:ℝ)) 2, ← Real.rpow_mul hnpos.le] at h
    norm_num at h
    linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+E+1)
      (show (M:ℝ)+E+1 ≤ 3*(n:ℝ)^(1/4:ℝ) by linarith) 96
    rwa [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/4:ℝ)) 96, ← Real.rpow_mul hnpos.le,
      show (1/4:ℝ)*(96:ℕ) = 24 by norm_num] at h

/-- One batch exponent works for every fixed coefficient. The work input includes generation,
the final reversal of the bytecode, and the interpreter. The conclusion accounts for the
framed word decoder and the factor of two for native tape steps as well. -/
theorem eventually_private_budget (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) →
      0 < w → w ≤ n → ∀ (payload : List Bool) (work : ℕ),
      payload.length ≤ A*((M+1)^2+E+1)*(logWidth r n+1)^D →
      work ≤ A*(M+E+1)^96*(logWidth r n+1)^D →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w)+work) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/100)
  refine ⟨ω,hω,fun A => ?_⟩
  let c : ℝ := A*2^D
  have hs := eventually_rpow_gap (by norm_num : (2/5:ℝ)+1/100 < 1/2) (12*c+1)
  have ht := eventually_rpow_gap (by norm_num : (24:ℝ)+1/100 < 25) (6+2*c*3^96)
  filter_upwards [hp,hs,ht,eventually_ge_atTop 1] with n hp hs ht hn
  intro r M E w hr hrω hM hE hw hwn payload work hpayload hwork
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hl : (1:ℝ) ≤ logWidth r n := by exact_mod_cast logWidth_pos hn hr
  have hlog : ((logWidth r n:ℝ)+1)^D ≤ 2^D*(n:ℝ)^(1/100:ℝ) := by
    calc _ ≤ (2*(logWidth r n:ℝ))^D := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hp r hr hrω) (by positivity)
  obtain ⟨hcompact,hrun⟩ := compact_scale hn hM hE
  have hpl : (payload.length:ℝ) ≤ (A:ℝ)*(((M:ℝ)+1)^2+E+1)*((logWidth r n:ℝ)+1)^D := by
    exact_mod_cast hpayload
  have hc : (payload.length:ℝ) ≤ 6*c*(n:ℝ)^((2/5:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(6*(n:ℝ)^(2/5:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hpl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwds : (CompactFrame.pack w payload).length ≤ width n (1/2) := by
    apply (packed_words_le_framed hw payload).trans (Nat.le_floor ?_)
    push_cast
    have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 2/5+1/100)
    linarith only [hc,hs,h1]
  refine ⟨hwds,?_⟩
  have hwds' : (CompactFrame.pack w payload).length ≤ n := by
    apply hwds.trans
    have := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ) ≤ 1))
    simpa only [width, Real.rpow_one, Nat.floor_natCast] using this
  have hwl : (work:ℝ) ≤ (A:ℝ)*((M:ℝ)+E+1)^96*((logWidth r n:ℝ)+1)^D := by exact_mod_cast hwork
  have hc' : (work:ℝ) ≤ c*3^96*(n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(3^96*(n:ℝ)^(24:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hwl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwords : ((CompactFrame.pack w payload).length:ℝ)*w ≤ (n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (n:ℝ)^2 := by rw [pow_two]; exact mul_le_mul (Nat.cast_le.mpr hwds')
                                                (Nat.cast_le.mpr hwn) (by positivity) (by positivity)
         _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [show (25:ℝ) = (25:ℕ) by norm_num, Real.rpow_natCast] at ht
  exact_mod_cast (show (2:ℝ)*(3*(((CompactFrame.pack w payload).length:ℝ)*w)+work) ≤ (n:ℝ)^25 by
    linarith only [ht,hwords,hc'])

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFragmentWords
section
/-! # Word records inside the sparse generator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

private theorem bank_set (r : Fragment K) (s : Stacks K) (k : K) (xs : List Bool) :
    Function.update (r.bank s) (.inl k) xs = r.bank (Function.update s k xs) := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr j => simp [bank]

private theorem bank_temp (r : Fragment K) (s : Stacks K) (k : r.Scratch) :
    Function.update (r.bank s) (.inr k) [] = r.bank s := Function.update_eq_self (.inr k) (r.bank s)

/-- Copy a stack verbatim, overwriting the destination. -/
def copyWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (copy (.inl src) (.inl dst) (.inr ()))

/-- A copy reads the source once and clears any preceding destination value. -/
theorem copyWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(7*(s src).length+2*(s dst).length+7),
      (copyWord src dst).Runs t s (Function.update s dst (s src)) := by
  let r := copyWord src dst
  have h := eval_copy (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s)
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s dst (s src), bank_temp r _ ()] at hr
  exact ⟨t, ht, hr⟩

/-- Add a framed copy of the source to the front of the destination, consuming the source. -/
def prepend (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (prependRecord (.inl src) (.inl dst) (.inr ()))

/-- Framing one input field uses six source scans plus fixed control overhead. -/
theorem prepend_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(6*(s src).length+5), (prepend src dst).Runs t s
      (Function.update (Function.update s src []) dst (codeWord (s src) ++ s dst)) := by
  let r := prepend src dst
  have h := eval_prependRecord (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s) rfl
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s src [], bank_set r _ dst (codeWord (s src) ++ s dst)] at hr
  exact ⟨t,ht,hr⟩

private def splitPorts (src dst : K) : Fin 3 → K ⊕ Unit := threeRegs (.inl src) (.inl dst) (.inr ())

/-- Remove one self-delimiting word from the source, putting its digits in order on the
empty destination and retaining the unconsumed suffix on the source. -/
def split (src dst : K) : Fragment K where
  Scratch := Unit
  body := (Structured.lower (splitPair (K := Fin 3) 1 0 2)).onPorts (splitPorts src dst)

/-- Extraction costs depend on the extracted word; subsequent records are never scanned. -/
theorem split_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (x rest : List Bool)
    (hs : s src = codeWord x ++ rest) (he : s dst = []) :
    ∃ t ≤ 2*(7*x.length+10), (split src dst).Runs t s
      (Function.update (Function.update s src rest) dst x) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_splitPair (K := Fin 3) (a := 1) (b := 0) (tmp := 2)
    (by decide) (by decide) (by decide) x rest)
  refine ⟨t, ht, ?_⟩
  apply (Structured.lower (splitPair (K := Fin 3) 1 0 2)).runs_onPorts_framed (ports := splitPorts src dst) (threeRegs_inj (a := (Sum.inl src : K ⊕ Unit)) (b := .inl dst) (c := .inr ()) (by simpa : Sum.inl src ≠ (Sum.inl dst : K ⊕ Unit))
    (by simp) (by simp)) hr
  · intro i
    fin_cases i
    · change s src = single (0 : Fin 3) (codeWord x ++ rest) 0
      simpa using hs
    · change s dst = single (0 : Fin 3) (codeWord x ++ rest) 1
      simpa [single] using he
    · change [] = single (0 : Fin 3) (codeWord x ++ rest) 2
      simp [single]
  · intro i
    fin_cases i
    · change Function.update (Function.update s src rest) dst x src = both (1 : Fin 3) 0 x rest 0
      simp [both, hd]
    · change Function.update (Function.update s src rest) dst x dst = both (1 : Fin 3) 0 x rest 1
      simp [both, single]
    · change [] = both (1 : Fin 3) 0 x rest 2
      simp [both, single]
  · intro j hn
    cases j with
    | inr j => rfl
    | inl j =>
      have h₁ : src ≠ j := by intro h; exact hn 0 (by simp [splitPorts, threeRegs, h])
      have h₂ : dst ≠ j := by intro h; exact hn 1 (by simp [splitPorts, threeRegs, h])
      change Function.update (Function.update s src rest) dst x j = s j
      rw [Function.update_of_ne h₂.symm, Function.update_of_ne h₁.symm]

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLoopBound
section
/-! # Decoding the loop trip count on private tapes

The number of copies comes in binary. Reversing its little-endian digits onto a framed
stack permits the existing doubling parser to prepare the unary iteration counter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private def prepBody (b : Bool) : Routine (Fin 2) (Unit ⊕ Unit) :=
  (Routine.push 1 b).followedBy (Routine.push 1 true)

private def prepLoop :=
  Routine.popLoop 0 (fun _ => true) (prepBody false) (prepBody true)

private def prep : FiniteRoutine (Fin 2) :=
  .ofRoutine ((Routine.push 1 false).followedBy prepLoop)

private def two (x y : List Bool) : Stacks (Fin 2) := ![x,y]

private theorem two_right (x y : List Bool) : two x y 1 = y := rfl

private theorem setFirst (x y z : List Bool) : Function.update (two x y) 0 z = two z y := by
  funext i; fin_cases i <;> simp [two]

private theorem setSecond (x y z : List Bool) : Function.update (two x y) 1 z = two x z := by
  funext i; fin_cases i <;> simp [two]

private theorem prepBody_run (b : Bool) (x y : List Bool) :
    (prepBody b).Runs 2 (two x y) (two x (true :: b :: y)) := by
  apply Routine.Runs.followedBy (u := two x (b :: y)) (n := 1) (m := 1)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 b (two x y)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 true (two x (b :: y))

private def tags : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: tags xs

private theorem tags_append (x y : List Bool) : tags (x++y) = tags x ++ tags y := by
  induction x with | nil => rfl | cons b x ih => simp [tags, ih]

private theorem frame_eq (x : List Bool) : FieldDecoder.frame x = tags x ++ [false] := by
  induction x with | nil => rfl | cons b x ih => simp [FieldDecoder.frame, tags, ih]

private theorem prepLoop_run (x y : List Bool) :
    prepLoop.Runs (3*x.length+1) (two x y) (two [] (tags x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact Routine.Runs.popLoop_empty _ _ _ _ (show two [] y 0 = [] from rfl)
  | cons b x ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*x.length+3+1 = 1+2+(3*x.length+1) by omega,
      List.reverse_cons, tags_append, List.append_assoc]
    have body := prepBody_run b x y
    have pop : Function.update (two (b::x) y) 0 x = two x y := setFirst ..
    cases b
    · exact Routine.Runs.popLoop_false_continue (s := two (false::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)
    · exact Routine.Runs.popLoop_true_continue (s := two (true::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)

private theorem prep_run (xs : List Bool) : prep.Runs (1+(3*xs.length+1)) (two xs [])
    (two [] (FieldDecoder.frame xs.reverse)) := by
  rw [frame_eq]
  apply Routine.Runs.followedBy (u := two xs [false])
  · simpa only [setSecond,two_right] using Routine.runs_push 1 false (two xs [])
  · exact prepLoop_run xs [false]

private theorem magnitude_append (xs ys : List Bool) (a : ℕ) :
    FieldDecoder.magnitude a (xs++ys) = FieldDecoder.magnitude (FieldDecoder.magnitude a xs) ys := by
  induction xs generalizing a with | nil => rfl | cons b xs ih => exact ih (2*a+b.toNat)

private theorem magnitude_reverse (xs : List Bool) :
    FieldDecoder.magnitude 0 xs.reverse = wordValue xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, magnitude_append, ih]
    cases b <;> simp [FieldDecoder.magnitude, wordValue, Nat.add_comm]

variable {K : Type} [DecidableEq K]

private def ports (src : K) : Fin 2 → K ⊕ Bool := ![.inl src,.inr false]
private def fieldPorts (dst : K) : FieldDecoder.Port → K ⊕ Bool
  | .input => .inr false
  | .count => .inl dst
  | .scratch => .inr true

private def finished (q : FieldDecoder.Phase) := q == .done

/-- Binary source is consumed, destination receives one marker per iteration. -/
def loopBound (src dst : K) : Fragment K where
  Scratch := Bool
  body := (prep.onPorts (ports src)).followedBy
    (.ofStackCode FieldDecoder.code (fieldPorts dst) .tag finished)

private def middle (s : Stacks K) (src : K) (xs : List Bool) : Stacks (K ⊕ Bool) :=
  Sum.elim (Function.update s src []) (fun b => if b then [] else FieldDecoder.frame xs.reverse)

/-- The true number of loop iterations is decoded privately at cost proportional to the
digit length times the local trip count, including a zero bound. -/
theorem loopBound_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (a : ℕ)
    (hs : s src = a.bits) (ht : s dst = []) :
    ∃ d ≤ (7*a+8)*a.bits.length+3, (loopBound src dst).Runs d s
      (Function.update (Function.update s src []) dst (List.replicate a true)) := by
  let xs := a.bits
  have hm : FieldDecoder.magnitude 0 xs.reverse = a := (magnitude_reverse xs).trans (wordValue_bits a)
  have clock := FieldDecoder.steps_le 0 xs.reverse
  rw [hm, List.length_reverse] at clock
  refine ⟨(1+(3*xs.length+1))+FieldDecoder.steps 0 xs.reverse, ?_, ?_⟩
  · dsimp only [xs] at *
    rw [show 7*a+8 = 3+(7*a+5) by omega, Nat.add_mul]; omega
  apply FiniteRoutine.Runs.followedBy (t := middle s src xs)
  · have hp : Function.Injective (ports src) := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ports]
    apply prep.runs_onPorts_framed hp (prep_run xs)
    · intro i; fin_cases i
      · exact hs
      · rfl
    · intro i; fin_cases i
      · exact Function.update_self ..
      · rfl
    · intro j hj
      rcases j with (k | b)
      · have hn : k ≠ src := fun he => hj 0 (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b with | true => rfl | false => exact (hj 1 rfl).elim
  · have r := FieldDecoder.run xs.reverse [] 0
    rw [List.append_nil, hm] at r
    have hp : Function.Injective (fieldPorts dst) := by
      intro i j h; cases i <;> cases j <;> simp_all [fieldPorts]
    have hn : ∀ q, finished q = true → (FieldDecoder.code q).returns = true := by
      intro q h; cases q <;> simp_all [finished, FieldDecoder.code, StackOp.returns]
    apply FiniteRoutine.runs_ofStackCode_framed (ports := fieldPorts dst) (normal := finished)
      hp rfl rfl hn r
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact (Function.update_of_ne hd.symm ..).trans ht
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact Function.update_self ..
    · intro j hj
      rcases j with (k|b)
      · have hn : k ≠ dst := fun he => hj .count (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b
        · exact (hj .input rfl).elim
        · exact (hj .scratch rfl).elim

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLoopCounter
section
/-! # Binary loop index for repeated sparse private blocks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Release a port's contents before returning to the caller. -/
def erase (k : K) : Fragment K := plain (Structured.lower (clear k))

/-- Erasing costs at most twice the checked time of the binary stack clear program. -/
theorem erase_run (k : K) (s : Stacks K) :
    ∃ t ≤ 2*(2*(s k).length+1), (erase k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_clear k s)
  exact ⟨t,ht,runs_plain hr⟩

/-- Increment and normalize the canonical little-endian counter held on a caller port. -/
def advance (k : K) : Fragment K where
  Scratch := Bool
  body := Structured.lower <| .seq (increment (.inl k) (.inr false) (.inr true))
    (normalize (.inl k) (.inr false) (.inr true))

private theorem stepEval (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 14*a.bits.length+42, Eval
      (.seq (increment (.inl k) (.inr false) (.inr true))
        (normalize (.inl k) (.inr false) (.inr true)))
      (Sum.elim s (fun _ : Bool => []))
      (Sum.elim (Function.update s k (a+1).bits) (fun _ : Bool => [])) t := by
  let v : Stacks (K ⊕ Bool) := Sum.elim s (fun _ => [])
  let mid := Function.update v (.inl k) (incrementWord a.bits)
  have clean {u : Stacks (K ⊕ Bool)} (h0 : u (.inr false) = []) (h1 : u (.inr true) = []) :
      Function.update (Function.update u (.inr false) []) (.inr true) [] = u := by
    have hc : Function.update u (.inr false) [] = u := Function.update_eq_self_iff.mpr h0.symm
    rw [hc]
    exact Function.update_eq_self_iff.mpr h1.symm
  obtain ⟨t,ht,hr⟩ := eval_increment (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) v
  have hu : v (.inl k) = a.bits := hs
  rw [hu, clean (by rfl) (by rfl)] at hr
  obtain ⟨d,hd,hn⟩ := eval_normalize (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) mid
  have hm : mid (.inl k) = incrementWord a.bits := Function.update_self ..
  rw [hm, clean (by rfl) (by rfl)] at hn
  have hnrm : normalizeWord (incrementWord a.bits) = (a+1).bits := by
    rw [normalizeWord_eq_bits, incrementWord_value, wordValue_bits]
  rw [hnrm] at hn
  have he : Function.update mid (.inl k) (a+1).bits = Sum.elim (Function.update s k (a+1).bits) (fun _ => []) := by
    dsimp only [mid]
    rw [Function.update_idem]
    funext i
    rcases i with (j|b)
    · change Function.update v (.inl k) (a+1).bits (.inl j) = Function.update s k (a+1).bits j
      by_cases h : j = k
      · subst j; simp
      · rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
        rfl
    · change Function.update v (.inl k) (a+1).bits (.inr b) = []
      rw [Function.update_of_ne (by simp)]
      rfl
  rw [he] at hn
  refine ⟨1+t+d, ?_, Eval.seq hr hn⟩
  rw [hu] at ht
  rw [hm] at hd
  have hg := incrementWord_length a.bits
  change t ≤ 7*a.bits.length+2*0+2*0+18 at ht
  change d ≤ 7*(incrementWord a.bits).length+2*0+2*0+16 at hd
  omega

/-- Increment works through arbitrarily many carry bits and canonicalizes the result. -/
theorem advance_run (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 2*(14*a.bits.length+42), (advance k).Runs t s (Function.update s k (a+1).bits) := by
  obtain ⟨t,ht,hr⟩ := stepEval k s a hs
  obtain ⟨d,hd,h⟩ := Structured.run hr
  exact ⟨d,hd.trans (Nat.mul_le_mul_left _ ht),h⟩

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordScan
section
/-! # Reading sparse generator records once, in order

The reader extracts only the current command into private scratch. Its extent is recorded in
the bit framing. A nested body can be replayed by retaining its framed description locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Record stream with an iteration marker in front of each self-delimiting command. -/
def records : List (List Bool) → List Bool
  | [] => []
  | row :: rest => true :: (codeWord row ++ records rest)

private def rowPorts : IO → IO ⊕ Unit
  | .row => .inr ()
  | .env => .inl .env
  | .out => .inl .out

private theorem rowPorts_inj : Function.Injective rowPorts := by
  intro a b h; cases a <;> cases b <;> simp_all [rowPorts]

private def iteration (handler : Fragment IO) : Fragment (IO ⊕ Unit) :=
  (Fragment.split (.inl .row) (.inr ())).seq (handler.mount rowPorts)

/-- A finite driver for every sparse command list handled by the given fixed dispatcher. -/
def scan (handler : Fragment IO) : Fragment IO :=
  (Fragment.each (.inl .row) (iteration handler)).hide

private def work (rest env out row : List Bool) : Stacks (IO ⊕ Unit) :=
  Sum.elim (io rest env out) fun _ => row

private theorem setDir (a e o r v : List Bool) :
    Function.update (work a e o r) (.inl .row) v = work v e o r := by
  funext i; cases i with
  | inl k => cases k <;> simp [work,io]
  | inr u => simp [work]

private theorem setRow (a e o r v : List Bool) :
    Function.update (work a e o r) (.inr ()) v = work a e o v := by
  funext i
  cases i with
  | inl k => simp [work]
  | inr u => cases u; simp [work]

private theorem iteration_run (handler : Fragment IO) (row rest env out emitted : List Bool)
    {t : ℕ} (h : handler.Runs t (io row env out) (io [] env (emitted.reverse ++ out))) :
    ∃ u ≤ 2*(7*row.length+10)+t, (iteration handler).Runs u
      (work (codeWord row ++ rest) env out []) (work rest env (emitted.reverse ++ out) []) := by
  obtain ⟨u, hu, split⟩ := Fragment.split_run (src := (Sum.inl IO.row : IO ⊕ Unit))
    (dst := Sum.inr ()) (by simp) (work (codeWord row ++ rest) env out []) row rest rfl rfl
  rw [setDir, setRow] at split
  refine ⟨u+t, by omega, Fragment.runs_seq _ _ split ?_⟩
  apply handler.runs_mount rowPorts_inj h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro k hk
    rcases k with (k|u)
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · cases u; exact (hk .row rfl).elim

private theorem scan_steps {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (Fragment.each (.inl .row) (iteration handler)).Runs d
        (work (records (rows.map payload)) env out [])
        (work [] env ((rows.flatMap emitted).reverse ++ out) []) := by
  induction rows generalizing out with
  | nil =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | cons a rows ih =>
    obtain ⟨t, ht, hr⟩ := h a List.mem_cons_self out
    obtain ⟨u, hu, run⟩ := iteration_run handler (payload a) (records (rows.map payload))
      env out (emitted a) hr
    obtain ⟨d, hd, next⟩ := ih ((emitted a).reverse ++ out) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨1+u+d, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, records, List.flatMap_cons, List.reverse_append, List.append_assoc]
      apply Fragment.each_cons (u := work (records (rows.map payload)) env ((emitted a).reverse ++ out) [])
        (s := work (true :: (codeWord (payload a) ++ records (rows.map payload))) env out []) rfl _ next
      rwa [setDir]

/-- All sparse commands are passed to the dispatcher exactly once. The stream-processing
overhead is linear in the total encoded length, including for empty command lists. -/
theorem scan_run {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (scan handler).Runs d (io (records (rows.map payload)) env out)
        (io [] env ((rows.flatMap emitted).reverse ++ out)) := by
  obtain ⟨d, hd, run⟩ := scan_steps handler payload emitted cost env rows out h
  exact ⟨d,hd,Fragment.runs_hide run⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellMoveWord
section
/-! # Order-preserving transfer of a generator word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Updating one public register does not affect the private bank. -/
theorem update_left {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (k : K) (w : List Bool) :
    Function.update (Sum.elim s z) (.inl k) w = Sum.elim (Function.update s k w) z := by
  funext i
  cases i with
  | inl i => by_cases hi : i = k <;> simp [hi]
  | inr i => simp

/-- Updating one private register does not affect the public bank. -/
theorem update_right {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (j : J) (w : List Bool) :
    Function.update (Sum.elim s z) (.inr j) w = Sum.elim s (Function.update z j w) := by
  funext i
  cases i with
  | inl i => simp
  | inr i => by_cases hi : i = j <;> simp [hi]

/-- Move a word to an empty destination, using two reversals through a private register. -/
def moveWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (move (.inl src) (.inl dst) (.inr ()))

/-- Both the source and the temporary register are empty on return. -/
theorem moveWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (hdst : s dst = []) :
    ∃ t ≤ 2*(4*(s src).length+3), (moveWord src dst).Runs t s
      (Function.update (Function.update s src []) dst (s src)) := by
  let r := moveWord src dst
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_move (a := Sum.inl src) (b := Sum.inl dst)
    (tmp := Sum.inr ()) (by simpa) (by simp) (by simp) (r.bank s) hdst rfl)
  refine ⟨t, ht, ?_⟩
  erw [update_left, update_left] at hr
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI
end
