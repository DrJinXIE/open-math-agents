-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0264
import OAI.Computability.BorderVNP.StackFrameMachine
import OAI.Computability.BinPacking.CookLevin.MachineCircuit
import OAI.Computability.RationalHitting.ProcedurePairs
import OAI.Fused.B0214
import OAI.Computability.BorderVNP.CoverDeckTower
import OAI.Fused.B0014
import Mathlib.Data.List.FinRange
import OAI.Fused.B0121
import OAI.Fused.B0033x4
import OAI.Fused.B0145
import OAI.Computability.BorderVNP.UnsignedTranscript
import OAI.Computability.BorderVNP.CrossingSplitQuery

-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section
/-! # Conjunctions of independently addressed Boolean checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- Test every member of a fixed finite list of predicates. -/
def every : {k : ℕ} → (Fin k → Expr σ) → Expr σ
  | 0, _ => .const true
  | _+1, f => .and (f 0) (every (fun i => f i.succ))

/-- The list test is true precisely when all its constituents are true. -/
theorem every_eval {k : ℕ} (f : Fin k → Expr σ) (z : σ → Bool) :
    (every f).eval z = true ↔ ∀ i, (f i).eval z = true := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.eval]
  | succ k ih =>
    rw [every, StatementCircuit.Expr.eval, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackBooleanFrame
section
/-!
# Shared Boolean frames for deterministic binary stack computations

A finite stack program is restricted to its actual finite control support.
Each clock tick appends one layer of the checked Cook–Levin Boolean
expressions. A completed execution sticks at its output, so the same frame
works for every word of bounded length and every running time below the
chosen horizon.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage Turing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity
open CookLevin CookLevin.StatementCircuit

/-- Three wires per slot distinguish an absent bit, false, and true. -/
abbrev Slots (W : ℕ) := Fin W × Option Bool

/-- The one-hot, zero-extended encoding of a variable-length stack word. -/
def padded (W : ℕ) (w : List Bool) (i : Slots W) : Bool := decide (w[i.1.val]? = i.2)

variable {K : Type} [DecidableEq K] [Fintype K]

private abbrev Bits (p : Program K) (S : ℕ) :=
  ConfigBit (fun _ : K => Bool) ↥(support p) (Option Bool) S

private def initialExpr (p : Program K) (ki ko : K) (W S : ℕ) : Bits p S → StatementCircuit.Expr (Slots W)
  | .inl l => .const (decide (some (finiteMachine p ki ko).main = l))
  | .inr (.inl v) => .const (decide ((none : Option Bool) = v))
  | .inr (.inr ⟨k,j,b⟩) =>
    if k = ki then
      if h : j.val < W then .input (⟨j.val,h⟩,b) else .const (decide ((none : Option Bool) = b))
    else .const (decide ((none : Option Bool) = b))

private theorem initialExpr_eval (p : Program K) (ki ko : K) {W S : ℕ} (w : List Bool)
    (hw : w.length ≤ W) (i : Bits p S) :
    (initialExpr p ki ko W S i).eval (padded W w) =
      configEncoding S (initList (finiteMachine p ki ko) w) i := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · by_cases hk : k = ki
    · subst k
      by_cases hj : j.val < W
      · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine,
          StatementCircuit.Expr.eval, hj, padded]
      · have he : w[j.val]? = none := List.getElem?_eq_none (by omega)
        simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, StatementCircuit.Expr.eval,
          hj, he]
    · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, hk, StatementCircuit.Expr.eval]

private theorem initialExpr_size (p : Program K) (ki ko : K) (W S : ℕ) (i : Bits p S) :
    (initialExpr p ki ko W S i).size ≤ 1 := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · simp only [initialExpr]
    split_ifs <;> rfl

private noncomputable def capacity (p : Program K) (ki ko : K) (W T : ℕ) : ℕ :=
  W+(T+2)*Runtime.programPushBound (finiteMachine p ki ko)

private noncomputable def layers (p : Program K) (ki ko : K) (W S t : ℕ) :
    Frame (Slots W) (Bits p S) :=
  ((Frame.initial id).step (initialExpr p ki ko W S)).steps
    (fun _ => MachineCircuit.stickyExpr S (finiteMachine p ki ko).m) t

private theorem layers_correct (p : Program K) (ki ko : K) {W T : ℕ}
    (w : List Bool) (hw : w.length ≤ W) (t : ℕ) (ht : t ≤ T+2) :
    (layers p ki ko W (capacity p ki ko W T) t).eval (padded W w) =
      configEncoding (capacity p ki ko W T) (BoundedExecution.run (finiteMachine p ki ko) w t) := by
  let tm := finiteMachine p ki ko
  let S := capacity p ki ko W T
  induction t with
  | zero =>
    funext i
    change ((Frame.initial id).step _).eval _ _ = _
    rw [Frame.step_eval]
    have h0 : (Frame.initial id).eval (padded W w) = padded W w := funext (fun j => by simp)
    rw [h0]
    exact initialExpr_eval p ki ko w hw i
  | succ t ih =>
    funext i
    change ((layers p ki ko W S t).step (MachineCircuit.stickyExpr S tm.m)).eval _ i = _
    rw [Frame.step_eval,ih (by omega)]
    rw [BoundedExecution.run_succ]
    refine MachineCircuit.stickyExpr_eval S tm.m (BoundedExecution.run tm w t) ?_ i
    intro label _
    apply (BoundedExecution.run_statement_safe tm w (T+2) t (by omega) label).mono
    exact Nat.add_le_add_right hw _

/-- The Boolean frame for a fixed stack program. It simulates two extra steps
for entry and halt, and outputs `W` positions of the designated stack. -/
noncomputable def programFrame (p : Program K) (ki ko : K) (W T : ℕ) : Frame (Slots W) (Slots W) :=
  let S := capacity p ki ko W T
  (layers p ki ko W S (T+2)).select fun ⟨j,b⟩ =>
    .inr (.inr ⟨ko, j.castLE (Nat.le_add_right _ _), b⟩)

/-- On every stack word of length at most `W`, every genuine evaluation
completed within `T` ticks yields the correct output in each of the `W` slots. -/
theorem programFrame_correct (p : Program K) (ki ko : K) {W T : ℕ} {w y : List Bool} {t : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (hw : w.length ≤ W) (ht : t ≤ T) :
    (programFrame p ki ko W T).eval (padded W w) = padded W y := by
  funext ⟨j,b⟩
  rw [programFrame,Frame.select_eval,layers_correct p ki ko w hw (T+2) le_rfl,run_of_eval p ki ko h ht]
  simp [configEncoding,inputEncoding,haltList,finiteMachine,padded,Fin.castLE]

/-- The gate count is quadratic in the combined time and word-width budget.
The constant depends only on the finite control and register set of the program. -/
theorem programFrame_size (p : Program K) (ki ko : K) :
    ∃ C : ℕ, ∀ W T, (programFrame p ki ko W T).size ≤ C*(W+T+3)^2 := by
  let tm := finiteMachine p ki ko
  let k := Fintype.card K
  let l := Fintype.card ↥(support p)
  let b := Runtime.programPushBound tm
  let e := MachineCircuit.expressionCost tm.m
  refine ⟨(l+4+3*k)*(b+1)*(e+1),?_⟩
  intro W T
  let S := capacity p ki ko W T
  let n := W+T+3
  let first := (Frame.initial id).step (initialExpr p ki ko W S)
  have hinit : first.size ≤ Fintype.card (Bits p S) := by
    simpa [first] using Frame.step_size_le (Frame.initial id) (initialExpr p ki ko W S) 1
      (initialExpr_size p ki ko W S)
  have hsim := Frame.steps_size_le first (fun _ => MachineCircuit.stickyExpr S tm.m) (T+2) e
    (fun _ _ i => MachineCircuit.stickyExpr_size_le S tm.m i)
  have hwidth : Fintype.card (Bits p S) = l+4 + k*(S*3) := by
    simp [Bits,ConfigBit,InputBit,l,k,add_assoc,add_comm,add_left_comm]
    omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hs : S ≤ n*(b+1) := by
    change W+(T+2)*b ≤ _
    have ht' : T+2 ≤ n := by dsimp [n]; omega
    calc
      _ ≤ n+n*b := Nat.add_le_add (by dsimp [n]; omega) (Nat.mul_le_mul_right _ ht')
      _ = _ := by ring
  have hw : Fintype.card (Bits p S) ≤ (l+4+3*k)*(b+1)*n := by
    rw [hwidth]
    have hn' : 1 ≤ n*(b+1) := Nat.mul_pos hn (by omega)
    calc
      _ ≤ (l+4)*(n*(b+1)) + k*((n*(b+1))*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hn') (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 3 hs))
      _ = _ := by ring
  have ht' : T+2 ≤ n := by dsimp [n]; omega
  rw [programFrame,Frame.select_size]
  calc
    _ ≤ Fintype.card (Bits p S) + (T+2)*(Fintype.card (Bits p S)*e) :=
      hsim.trans (Nat.add_le_add_right hinit _)
    _ ≤ ((l+4+3*k)*(b+1)*n)*n + n*(((l+4+3*k)*(b+1)*n)*e) :=
      Nat.add_le_add (hw.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul ht' (Nat.mul_le_mul_right _ hw))
    _ = _ := by dsimp [n]; ring

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackFramePairCode
section
/-!
# Framing two bounded serialized words

The first absent slot selects the length of the first field. With that length fixed,
each output wire reads one input bit or a literal. The first field uses a false marker
before each bit and a true terminator, exactly as in the stack language's pair encoding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def slotExpr {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ) (b : Option Bool) :
    Expr σ :=
  if h : i < W then .input (wire (⟨i, h⟩, b)) else .const (decide (none = b))

private theorem slotExpr_eval {σ : Type*} {W : ℕ} (wire : Slots W → σ) (u : σ → Bool)
    (w : List Bool) (hw : w.length ≤ W) (hu : ∀ j, u (wire j) = padded W w j)
    (i : ℕ) (b : Option Bool) :
    (slotExpr wire i b).eval u = decide (w[i]? = b) := by
  by_cases h : i < W
  · simp [slotExpr, h, Expr.eval, hu, padded]
  · simp [slotExpr, h, Expr.eval, List.getElem?_eq_none (show w.length ≤ i by omega)]

private theorem slotExpr_size {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ)
    (b : Option Bool) : (slotExpr wire i b).size = 1 := by
  unfold slotExpr
  split <;> rfl

private abbrev PairInput (W₁ W₂ : ℕ) := Slots W₁ ⊕ Slots W₂

private def atLength {W₁ W₂ : ℕ} (k : ℕ) : Expr (PairInput W₁ W₂) :=
  .and (slotExpr Sum.inl k none)
    (if k = 0 then .const true else .not (slotExpr Sum.inl (k-1) none))

private theorem atLength_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁) (k : ℕ) :
    (atLength k).eval (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (k = x.length) := by
  have hs (i : ℕ) := slotExpr_eval (W := W₁) Sum.inl
    (Sum.elim (padded W₁ x) (padded W₂ y)) x hx (fun _ => rfl) i none
  have hs' (i : ℕ) : (slotExpr Sum.inl i none).eval
      (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (x.length ≤ i) := by
    rw [hs]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.getElem?_eq_none_iff]
  by_cases h : k = 0
  · subst k
    simp only [atLength, ite_true, Expr.eval, hs', Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · rw [atLength, ite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, hs', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega

private theorem atLength_size {W₁ W₂ : ℕ} (k : ℕ) : (atLength (W₁ := W₁) (W₂ := W₂) k).size ≤ 4 := by
  unfold atLength
  split_ifs <;> simp [Expr.size, slotExpr_size]

private theorem codeWord_lookup (x : List Bool) (j : ℕ) (hj : j < 2*x.length) :
    (codeWord x)[j]? = if j % 2 = 0 then some false else x[j / 2]? := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < 2*x.length := by simp only [List.length_cons] at hj; omega
        have hd : (j+1+1)/2 = j/2+1 := by omega
        have hm : (j+1+1)%2 = j%2 := by omega
        simpa [codeWord, hd, hm] using ih j hj'

private theorem codeWord_end (x : List Bool) : (codeWord x)[2*x.length]? = some true := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [codeWord, Nat.mul_add] using ih

private def pairSlot {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) : Expr (PairInput W₁ W₂) :=
  if j < 2*k then
    if j % 2 = 0 then .const (decide (some false = b)) else slotExpr Sum.inl (j/2) b
  else if j = 2*k then .const (decide (some true = b))
  else slotExpr Sum.inr (j-(2*k+1)) b

private theorem pairSlot_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁)
    (hy : y.length ≤ W₂) (j : ℕ) (b : Option Bool) :
    (pairSlot x.length j b).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      decide ((codeWord x ++ y)[j]? = b) := by
  have hl := codeWord_length x
  by_cases h : j < 2*x.length
  · rw [List.getElem?_append_left (by omega), codeWord_lookup x j h]
    by_cases hm : j%2 = 0
    · simp [pairSlot, h, hm, Expr.eval]
    · simpa only [pairSlot, ite_eq_left h, ite_eq_right hm] using
        slotExpr_eval Sum.inl _ x hx (fun _ => rfl) (j/2) b
  · by_cases he : j = 2*x.length
    · rw [List.getElem?_append_left (by omega), he, codeWord_end]
      simp [pairSlot, Expr.eval]
    · rw [List.getElem?_append_right (by omega), hl]
      simpa only [pairSlot, ite_eq_right h, ite_eq_right he] using
        slotExpr_eval Sum.inr _ y hy (fun _ => rfl) _ b

private theorem pairSlot_size {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) :
    (pairSlot (W₁ := W₁) (W₂ := W₂) k j b).size = 1 := by
  unfold pairSlot
  split_ifs <;> simp [Expr.size, slotExpr_size]

private def pairOutput {W₁ W₂ Wout : ℕ} (o : Slots Wout) : Expr (PairInput W₁ W₂) :=
  Expr.disjoin (List.ofFn fun k : Fin (W₁+1) =>
    Expr.and (atLength k.val) (pairSlot k.val o.1.val o.2))

/-- Boolean frame for two separately padded fields in the stack language's pair format.
The output may be truncated to any desired width. -/
noncomputable def pairCodeFrame (W₁ W₂ Wout : ℕ) : Frame (Slots W₁ ⊕ Slots W₂) (Slots Wout) :=
  (Frame.initial id).step pairOutput

/-- Framing agrees bit for bit with the actual variable-length serialization. -/
theorem pairCodeFrame_correct {W₁ W₂ Wout : ℕ} (x y : List Bool)
    (hx : x.length ≤ W₁) (hy : y.length ≤ W₂) :
    (pairCodeFrame W₁ W₂ Wout).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      padded Wout (pairCode id id (x,y)) := by
  let u := Sum.elim (padded W₁ x) (padded W₂ y)
  have hi : (Frame.initial id).eval u = u := funext fun _ => by simp
  funext o
  change ((Frame.initial id).step pairOutput).eval u o = _
  rw [Frame.step_eval, hi]
  apply Bool.eq_iff_iff.mpr
  simp only [pairOutput, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    Expr.eval, Bool.and_eq_true, u, atLength_eval x y hx, decide_eq_true_eq,
    padded, pairCode, id_eq]
  constructor
  · rintro ⟨k,hk,hv⟩
    rw [hk,pairSlot_eval x y hx hy] at hv
    exact hv
  · intro h
    refine ⟨⟨x.length, by omega⟩,rfl,?_⟩
    rw [pairSlot_eval x y hx hy]
    exact h

/-- Each one-hot output slot uses a linear scan of the first-field width. -/
theorem pairCodeFrame_size (W₁ W₂ Wout : ℕ) :
    (pairCodeFrame W₁ W₂ Wout).size ≤ 30 * Wout * (W₁+1) := by
  have h (o : Slots Wout) : (pairOutput (W₁ := W₁) (W₂ := W₂) o).size ≤ 10*(W₁+1) := by
    unfold pairOutput
    apply (Expr.size_disjoin_le _ 6 ?_).trans
    · simp; omega
    · intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size, pairSlot_size]
      have h := atLength_size (W₁ := W₁) (W₂ := W₂) k.val
      omega
  apply (Frame.step_size_le (Frame.initial id) _ _ h).trans
  simp [Slots]
  nlinarith

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverAddressCoding
section
/-! # Canonical bit wires for cover addresses

A deck element is represented by four binary residues in the self-delimiting
record format used by the stack programs. The linear slot budget includes the
entire record, so equality of the padded wires detects equality of tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting.StackLanguage BorderVNP.StackFrame

/-- Number of padded bit positions reserved for a four-residue address. -/
abbrev width (l : ℕ) := 30 * (l+1)

/-- Serialized canonical quaternion coordinates. -/
def word (l : ℕ) (x : Address l) : List Bool := code (binaryCoords l x)

/-- One-hot address wires, with an explicit absent-bit symbol in padding. -/
def wires (l : ℕ) (x : Address l) : Slots (width l) → Bool := padded (width l) (word l x)

/-- The wire assignment of an element of the actual deck quotient. -/
def deckWires (l : ℕ) (x : Deck l) : Slots (width l) → Bool := wires l (deckAddress l x).val

/-- The binary modulus takes at most three bits per level and one additional bit. -/
theorem modulus_length (l : ℕ) : (7^l).bits.length ≤ 3*l+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
  have h := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
  rw [← pow_mul] at h
  have hp : 0 < 2^(3*l) := by positivity
  omega

/-- All four coordinate records and their delimiters fit in the reserved space. -/
theorem word_length (l : ℕ) (x : Address l) : (word l x).length ≤ width l := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ _
  simp only [word,binaryCoords,prod_code_length,nat_code_length,width]
  have h1 := bits x.re
  have h2 := bits x.imI
  have h3 := bits x.imJ
  have h4 := bits x.imK
  omega

private theorem record_unique (x x' y y' : List Bool)
    (h : codeWord x ++ y = codeWord x' ++ y') : x = x' ∧ y = y' := by
  induction x generalizing x' with
  | nil => cases x' <;> simp_all [codeWord]
  | cons b x ih =>
    cases x' with
    | nil => simp [codeWord] at h
    | cons b' x' =>
      simp only [codeWord,List.cons_append,List.cons.injEq, true_and] at h
      obtain ⟨e,r⟩ := ih x' h.2
      simp [h.1,e,r]

private theorem pair_injective {A B : Type} [Coding A] [Coding B]
    (hA : Function.Injective (code : A → _)) (hB : Function.Injective (code : B → _)) :
    Function.Injective (code : A × B → _) := by
  intro x y h
  obtain ⟨u,v⟩ := record_unique _ _ _ _ h
  exact Prod.ext (hA u) (hB v)

/-- Serialized quaternion addresses are faithful. -/
theorem word_injective (l : ℕ) : Function.Injective (word l) := by
  have hn : Function.Injective (code : ℕ → _) := fun a b h => by
    simpa only [wordValue_bits] using congrArg wordValue (show a.bits = b.bits from h)
  intro x y h
  have he := (pair_injective hn (pair_injective hn (pair_injective hn hn))) h
  exact QuaternionAlgebra.ext
    (ZMod.val_injective _ (congrArg Prod.fst he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.1) he))
    (ZMod.val_injective _ (congrArg (fun z => z.2.2.2) he))

/-- Equality on all three one-hot wires recovers every bit of each address. -/
theorem wires_injective (l : ℕ) : Function.Injective (wires l) := by
  intro x y h
  apply word_injective l
  apply List.ext_getElem?'
  intro i hi
  have hlt : i < width l := hi.trans_le (max_le (word_length l x) (word_length l y))
  have he := congrFun h (⟨i,hlt⟩, (word l x)[i]?)
  change decide ((word l x)[i]? = (word l x)[i]?) = decide ((word l y)[i]? = (word l x)[i]?) at he
  simpa [eq_comm] using he

/-- The bit wires distinguish all tiles of the deck quotient. -/
theorem deckWires_injective (l : ℕ) : Function.Injective (deckWires l) :=
  (wires_injective l).comp (Units.val_injective.comp (deckAddress_injective l))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionFrames
section
/-! # Shared Boolean frames for quaternion arithmetic

The stack procedures for modular products and cleared motions each give one
Boolean frame for every cover depth. The frame works simultaneously on all
addresses of that depth. Prefixing a fixed binary modulus or unary depth
costs at most one gate per output wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame Expr)

private def prependExpr (I O : ℕ) (pre : List Bool) (j : Slots O) : Expr (Slots I) :=
  if j.1.val < pre.length then .const (decide (pre[j.1.val]? = j.2))
  else if h : j.1.val - pre.length < I then .input (⟨j.1.val-pre.length,h⟩, j.2)
  else .const (decide ((none : Option Bool) = j.2))

/-- Prefix literal bits to an incoming serialized word, padding or truncating
at the prescribed output width. -/
noncomputable def prependFrame (I O : ℕ) (pre : List Bool) : Frame (Slots I) (Slots O) :=
  (Frame.initial id).step (prependExpr I O pre)

/-- All slots of a bounded input are read from their correct shifted positions. -/
theorem prependFrame_correct (I O : ℕ) (pre x : List Bool) (hx : x.length ≤ I) :
    (prependFrame I O pre).eval (padded I x) = padded O (pre ++ x) := by
  funext ⟨j,b⟩
  rw [prependFrame,Frame.step_eval]
  by_cases h : j.val < pre.length
  · simp [prependExpr,h,padded,List.getElem?_append_left h,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · have he := List.getElem?_append_right (l₂ := x) (le_of_not_gt h)
    by_cases hj : j.val-pre.length < I
    · simp [prependExpr,h,hj,padded,he,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    · have hz : x[j.val-pre.length]? = none := List.getElem?_eq_none (by omega)
      simp [prependExpr,h,hj,padded,he,hz,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

/-- The fixed prefix adds at most one gate per Boolean output wire. -/
theorem prependFrame_size (I O : ℕ) (pre : List Bool) :
    (prependFrame I O pre).size ≤ 3*O := by
  have h := Frame.step_size_le (Frame.initial id) (prependExpr I O pre) 1
    (by intro i; unfold prependExpr; split_ifs <;> rfl)
  simpa [prependFrame,Slots,mul_comm] using h

/-- Simulating any fixed polynomial-time procedure on a polynomial width
uses a polynomial number of shared gates, uniformly in the depth. -/
theorem procedureFrames {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}
    (p : Procedure ca cb f) (widthBound : TimeBound) :
    ∃ C e : ℕ, ∀ d : ℕ,
      let W := widthBound.eval (d+1)
      (programFrame p.program p.input p.output W (p.bound.eval W)).size ≤ C*(d+1)^e := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let bound : TimeBound := .const c * (widthBound + p.bound.comp widthBound + 3)^2
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,fun d => (hc _ _).trans ?_⟩
  simpa only [bound,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_add,
    TimeBound.eval_comp,TimeBound.eval_const,TimeBound.eval_numeral] using hb (d+1) (by omega)

/-- Every depth has a single polynomial-size frame for modular multiplication
of the two serialized input addresses. Its output captures the complete product. -/
theorem binaryProduct_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (80*(l+1))) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Address l,
      f.eval (padded _ (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
        : ProductInput))) = wires l (x*y) := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  obtain ⟨C,e,hce⟩ := procedureFrames p (80*TimeBound.variable)
  refine ⟨C,e,?_⟩
  intro l
  let W := 80*(l+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  have hwidth : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨f.select pick, ?_, ?_⟩
  · exact hce l
  · intro x y
    obtain ⟨t,ht,he⟩ := hp l x y
    have hw := binaryProduct_input_length l x y
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) ht
    funext i
    exact (Frame.select_eval ..).trans (congrFun hv (pick i))

/-- A fixed cleared motion acts on canonical deck-address wires at polynomial
cost in the running depth. Its finite low table is built into the program. -/
theorem motionDeck_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ d : ℕ, ∃ f : Frame (Slots (width (d+2*a))) (Slots (width d)),
      f.size ≤ C*(d+1)^e ∧ ∀ (hd : 1 ≤ d) (x : Deck (d+2*a)),
      f.eval (deckWires _ x) = deckWires _ (Cover.Frame.motionDeck hg hd x) := by
  obtain ⟨u,v,p,hp⟩ := Cover.Frame.motionDeck_bit_steps hg
  let wt : TimeBound := 30 * (TimeBound.variable + .const (2*a))
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro d
  let W := width (d+2*a)
  have hw : wt.eval (d+1) = W := by simp [wt,W,width]; omega
  let pre := codeWord (code (⟨d⟩ : Unary))
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let combined := f.subst (prependFrame W W pre)
  have hwidth : width d ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width d)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨combined.select pick, ?_, ?_⟩
  · have hs := hce d
    dsimp only at hs
    rw [hw] at hs
    have hh := hbudget (d+1) (by omega)
    simp only [budget,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,hw,
      TimeBound.eval_const,TimeBound.eval_pow,TimeBound.eval_variable] at hh
    simpa only [Frame.select_size,combined,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size W W pre) hs).trans hh
  · intro hd x
    obtain ⟨t,ht,he⟩ := hp d hd x
    have hx := Cover.Frame.motionDeck_input_length d a (deckAddress _ x).val
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by dsimp [W,width]; omega) ht
    have hpref := prependFrame_correct W W pre (word _ (deckAddress _ x).val) (word_length ..)
    funext i
    change ((f.subst (prependFrame W W pre)).select pick).eval (padded W _) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpref]
    exact congrFun hv (pick i)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckLookupFrame
section
/-!
# Literal low-residue tables

The low residue is drawn from a fixed finite set. A shared first layer tests equality
with each possible key. Each output bit then reads its row from the fixed displacement
table. The cost counts every comparison and each output selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private noncomputable def keyTest {σ : Type*} [Fintype σ] (key : σ → Bool) : Expr σ :=
  .not (Expr.disjoin (Finset.univ.toList.map fun i =>
    if key i then .not (.input i) else .input i))

private theorem keyTest_eval {σ : Type*} [Fintype σ] (key x : σ → Bool) :
    (keyTest key).eval x = true ↔ x = key := by
  have mismatch (i : σ) :
      ((if key i then .not (.input i) else .input i : Expr σ).eval x = true) ↔ x i ≠ key i := by
    cases key i <;> cases hx : x i <;> simp [hx,Expr.eval]
  simp only [keyTest,Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Expr.eval_disjoin_true,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,exists_exists_eq_and,mismatch,
    not_exists,not_not]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem keyTest_size {σ : Type*} [Fintype σ] (key : σ → Bool) :
    (keyTest key).size ≤ 3*Fintype.card σ+2 := by
  unfold keyTest
  simp only [Expr.size]
  apply (Nat.add_le_add_right (Expr.size_disjoin_le _ 2 ?_) 1).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases key i <;> simp [Expr.size]

private noncomputable def tableBit {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    Expr α := Expr.disjoin (Finset.univ.toList.map fun a => if table a j then .input a else .const false)

private theorem tableBit_eval {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ)
    (hit : α → Bool) (a : α) (h : ∀ b, hit b = true ↔ b = a) :
    (tableBit table j).eval hit = table a j := by
  have term (b : α) :
      ((if table b j then .input b else .const false : Expr α).eval hit = true) ↔
        table b j = true ∧ b = a := by
    cases table b j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [tableBit,Expr.eval_disjoin_true,term]

private theorem tableBit_size {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    (tableBit table j).size ≤ 2*Fintype.card α+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases table i j <;> rfl

/-- One shared equality test for each encoded key, followed by a table-bit
selection for each output. The gate bound is independent of the table contents. -/
theorem lookupFrame {α σ ρ : Type*} [Fintype α] [Fintype σ] [Fintype ρ]
    (encode : α → σ → Bool) (injective : Function.Injective encode) (table : α → ρ → Bool) :
    ∃ f : Frame σ ρ,
      f.size ≤ Fintype.card α * (3*Fintype.card σ+2) + Fintype.card ρ * (2*Fintype.card α+1) ∧
      ∀ a, f.eval (encode a) = table a := by
  let selectors := (Frame.initial (id : σ → σ)).step (fun a => keyTest (encode a))
  refine ⟨selectors.step (tableBit table), ?_, ?_⟩
  · have hs := Frame.step_size_le (Frame.initial id) (fun a => keyTest (encode a)) _
      (fun a => keyTest_size (encode a))
    exact (Frame.step_size_le selectors (tableBit table) _ (tableBit_size table)).trans
      (Nat.add_le_add_right (by simpa [selectors] using hs) _)
  · intro a
    have hi : (Frame.initial id).eval (encode a) = encode a := funext fun _ => by simp
    have he (b : α) : selectors.eval (encode a) b = true ↔ b = a := by
      dsimp only [selectors]
      rw [Frame.step_eval,hi,keyTest_eval,injective.eq_iff,eq_comm]
    funext j
    rw [Frame.step_eval,tableBit_eval table j _ a he]

/-- Boolean lookup of an arbitrary displacement at a fixed low level. All high-level
output bits share the same low-level key comparisons. -/
theorem offsetFrame (k l : ℕ) (offset : Deck k → Deck l) :
    ∃ f : Frame (Slots (width k)) (Slots (width l)),
      f.size ≤ Fintype.card (Deck k) * (9*width k + 2) +
        3*width l * (2*Fintype.card (Deck k) + 1) ∧
      ∀ x, f.eval (deckWires k x) = deckWires l (offset x) := by

  obtain ⟨f,hf,he⟩ := lookupFrame (deckWires k) (deckWires_injective k) (fun x => deckWires l (offset x))
  refine ⟨f,?_,he⟩
  simpa [Slots,mul_assoc,mul_comm,mul_left_comm] using hf

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckFrameOperations
section
/-! # Multiplication and projection on deck wires

Both operands to the multiplier are variable inputs. The lower-depth
projection shares one modular-remainder procedure across all depth pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- One polynomial-size circuit multiplies any two independently supplied
deck elements at the specified depth. -/
theorem deckMul_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (width l) ⊕ Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Deck l,
      f.eval (Sum.elim (deckWires l x) (deckWires l y)) = deckWires l (x*y) := by
  obtain ⟨C,e,hce⟩ := binaryProduct_frames
  let w : TimeBound := 30*TimeBound.variable
  let v : TimeBound := 80*TimeBound.variable
  let budget : TimeBound := 30*v*(w+1) + 3*v + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro l
  let W := 80*(l+1)
  let header := codeWord (7^l).bits
  obtain ⟨mul,hs,hm⟩ := hce l
  let pair := pairCodeFrame (width l) (width l) W
  let pre := prependFrame W W header
  refine ⟨mul.subst (pre.subst pair), ?_, ?_⟩
  · have h := hbudget (l+1) (by omega)
    simp only [budget,w,v,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at h
    exact (show (mul.subst (pre.subst pair)).size ≤ 30*W*(width l+1) + 3*W + C*(l+1)^e by
      simp only [Frame.subst_size]
      exact Nat.add_le_add (Nat.add_le_add (pairCodeFrame_size ..) (prependFrame_size ..)) hs).trans h
  · intro x y
    let X := (deckAddress l x).val
    let Y := (deckAddress l y).val
    let fields := pairCode id id (word l X,word l Y)
    have hf : fields.length ≤ W := by
      have hx := binaryProduct_input_length l X Y
      change (header ++ fields).length+1 ≤ W at hx
      rw [List.length_append] at hx
      omega
    have hp := pairCodeFrame_correct (Wout := W) (word l X) (word l Y) (word_length ..) (word_length ..)
    have hpre := prependFrame_correct W W header fields hf
    funext i
    change (mul.subst (pre.subst pair)).eval (Sum.elim (padded _ (word l X)) (padded _ (word l Y))) i = _
    rw [Frame.subst_eval]
    have both := funext (Frame.subst_eval pre pair (Sum.elim (padded _ (word l X)) (padded _ (word l Y))))
    rw [both,hp,hpre]
    have hout := congrFun (hm X Y) i
    change mul.eval (padded W (header ++ fields)) i = wires l (X*Y) i at hout
    change _ = wires l (deckAddress l (x*y)).val i
    rw [map_mul]
    exact hout

private abbrev ModCoords := {m : ℕ // 0 < m} × BinaryCoords

private theorem reduce_poly : Poly (fun z : ModCoords => Cover.Frame.lowCoords z.1.val z.2) := by
  have rem {f : ModCoords → ℕ} (hf : Poly f) : Poly (fun p => f p % p.1.val) :=
    modularRemainder_poly.comp (hf.pair Poly.fst)
  exact (rem (by fun_prop)).pair ((rem (by fun_prop)).pair ((rem (by fun_prop)).pair (rem (by fun_prop))))

private theorem reduction_correct {k l : ℕ} (h : k ≤ l) (x : Deck l) :
    Cover.Frame.lowCoords (7^k) (binaryCoords l (deckAddress l x).val) =
      binaryCoords k (deckAddress k (deckReduction h x)).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  exact Cover.Frame.lowCoords_correct h v.val.val

/-- A polynomial number of shared gates, uniform over every shallower level,
projects a depth-`l` tile to its actual lower quotient. -/
theorem deckReduction_frames :
    ∃ C e : ℕ, ∀ (l k : ℕ) (h : k ≤ l), ∃ f : Frame (Slots (width l)) (Slots (width k)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires _ x) = deckWires _ (deckReduction h x) := by
  obtain ⟨p⟩ := reduce_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := budget.growth
  refine ⟨D,z,?_⟩
  intro l k h
  let W := 40*(l+1)
  let pre := codeWord (7^k).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width k ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width k)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [budget,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : ModCoords := (⟨7^k,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length k
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (Cover.Frame.lowCoords (7^k) (binaryCoords l X))) (pick i) at heval
    rw [reduction_correct h x] at heval
    exact heval

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryFrame
section
/-! # Compiling a shared verifier frame into a Boolean network

The residue index frame computes one validity flag and all binary exponent differences.
Translate its gate list once and expose the same live outputs to the field evaluator.
An OR gate costs four AND/NOT gates by De Morgan's law. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFrame

open ExactQuantumFactoring (BooleanNetwork)
open ExactQuantumFactoring.BooleanNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open VPVNP.VerifierNetwork (Frame)

private def gate {n : ℕ} : (g : Gate) → g.Bounded n → BooleanNetwork n 1
  | .const b, _ => constant b
  | .not j, h => (bit ⟨j,h⟩).bnot
  | .and j k, h => (bit ⟨j,h.1⟩).band (bit ⟨k,h.2⟩)
  | .or j k, h => (bit ⟨j,h.1⟩).bor (bit ⟨k,h.2⟩)

private theorem gate_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (gate g h).eval (fun i => a i) 0 = g.eval a := by
  cases g <;> simp [gate, Gate.eval]

private theorem gate_count {n : ℕ} (g : Gate) (h : g.Bounded n) :
    (gate g h).net.count ≤ 4 := by
  cases g <;> simp [gate]

private def push {n : ℕ} (g : Gate) (h : g.Bounded n) : BooleanNetwork n (n+1) :=
  (select id).pair (gate g h)

private theorem push_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (push g h).eval (fun i => a i) = fun j : Fin (n+1) => Function.update a n (g.eval a) j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [push, eval_pair, Fin.append_left, eval_select, Function.comp_apply, id_eq,
      Fin.val_castAdd]
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) _ _).symm
  · have hk : k = 0 := Subsingleton.elim ..
    subst k
    simp only [push, eval_pair, Fin.append_right, gate_eval, Fin.val_natAdd, Fin.val_zero,
      Nat.add_zero, Function.update_self]

private def gates (n : ℕ) : (gs : List Gate) → Ordered n gs →
    BooleanNetwork n (n + gs.length)
  | [], _ => select id
  | g :: gs, h =>
    let hs := (ordered_cons n g gs).mp h
    ((push g hs.1).comp (gates (n+1) gs hs.2)).rewire (Fin.cast (by simp; omega))

private theorem gates_eval (gs : List Gate) (n : ℕ) (h : Ordered n gs) (a : ℕ → Bool)
    (i : Fin (n+gs.length)) : (gates n gs h).eval (fun j => a j) i = run n gs a i := by
  induction gs generalizing n a with
  | nil => rfl
  | cons g gs ih =>
    simp only [gates, eval_rewire, Function.comp_apply, eval_comp, push_eval, run]
    exact ih _ _ _ _

private theorem gates_count (gs : List Gate) (n : ℕ) (h : Ordered n gs) :
    (gates n gs h).net.count ≤ 4*gs.length := by
  induction gs generalizing n with
  | nil => simp [gates]
  | cons g gs ih =>
    obtain ⟨hg,hs⟩ := (ordered_cons n g gs).mp h
    have := gate_count g hg
    have := ih (n+1) hs
    simp only [gates, count_rewire, count_comp, push, count_pair, count_select, zero_add,
      List.length_cons, Nat.mul_succ]
    omega

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Compile a frame with named wires to one shared ordinal-indexed network. -/
def network (f : Frame σ τ) : BooleanNetwork (Fintype.card σ) (Fintype.card τ) :=
  (gates _ f.core.fragment.gates f.core.fragment.ordered).rewire f.core.wires

/-- The compiled network retains all named output values under the canonical wire numbering. -/
theorem network_eval (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    (network f).eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i) = f.eval x i := by
  let a := inputEnv (x ∘ (Fintype.equivFin σ).symm)
  have hx : x ∘ (Fintype.equivFin σ).symm = fun i : Fin (Fintype.card σ) => a i := by
    funext j
    simp [a,inputEnv,j.isLt]
  unfold network
  rw [eval_rewire, Function.comp_apply, hx, gates_eval]
  rfl

/-- No gate is duplicated across frame outputs; at most four Boolean nodes suffice per gate. -/
theorem network_count (f : Frame σ τ) : (network f).net.count ≤ 4*f.size :=
  gates_count _ _ _

end ResidueEntryFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedChoiceMux
section
/-! # Reading dynamically selected words from finite candidate banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedChoiceMux

open VPVNP.VerifierNetwork (Expr)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- A value selected by one common one-hot flag per candidate. -/
def read {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : Expr σ :=
  StatementCircuit.Expr.disjoin ((List.finRange m).map fun j => .and (.input (flag j)) (.input (value j)))

theorem read_size {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : (read flag value).size ≤ 4*m+1 := by
  apply (StatementCircuit.Expr.size_disjoin_le _ 3 ?_).trans_eq (by simp [Nat.mul_comm])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem read_eval {σ : Type*} {m : ℕ} (flag value : Fin m → σ) (x : σ → Bool)
    (j : Fin m) (h : ∀ i, x (flag i) = true ↔ i = j) : (read flag value).eval x = x (value j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [read,StatementCircuit.Expr.eval_disjoin_true,List.mem_map,List.mem_finRange,true_and,
    exists_exists_eq_and,StatementCircuit.Expr.eval,Bool.and_eq_true,h,exists_eq_left]

end PackedChoiceMux

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryFrameEncoding
section
/-! # A single shared Boolean gate table for a geometry frame

The named outputs of a frame consist of words and a validity flag. The Cook–Levin
compiler emits its AND/NOT table from the frame's gate list. Selecting another
output changes only a reference. Primary inputs may be identified or pinned to
either Boolean constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

/-- Output words, indexed by word and bit, together with the validity flag. -/
abbrev Outputs (o w : ℕ) := (Fin o × Fin w) ⊕ Unit

/-- One AND/NOT program and references to all outputs of its geometry frame. -/
structure Table (σ : Type*) (o w : ℕ) where
  /-- Number of shared AND/NOT gates. -/
  size : ℕ
  /-- Ordered program containing the gates. -/
  program : BooleanTranscript.Program σ size
  /-- Reference to the validity flag. -/
  valid : Ref Bool σ size
  /-- References to the bits of all output words, in frame order. -/
  bit : Fin o → Fin w → Ref Bool σ size

/-- The scalar circuit used by the RAM's gate-table reader. -/
def Table.circuit (t : Table σ o w) : BooleanTranscript.Circuit σ t.size :=
  ⟨t.program, t.valid⟩

variable [Fintype σ]

private noncomputable def selected (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) : BooleanTranscript.Circuit τ (f.circuitSize i) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin _ i))
    (pins ∘ (Fintype.equivFin σ).symm)

private theorem selected_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) (x : τ → Bool) :
    (selected f pins i).eval x = f.eval (fun j => (pins j).elim x id) i :=
  CookCircuit.toTranscriptWith_eval _ _ _

private theorem cast_program {k l : ℕ} (h : k = l)
    (p : BooleanTranscript.Program τ k) (r s : Ref Bool τ k) :
    ((h ▸ (⟨p, r⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) =
    ((h ▸ (⟨p, s⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) := by
  cases h
  rfl

private theorem selected_program (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i j : Outputs o w) : (selected f pins i).program = (selected f pins j).program := by
  unfold selected CookCircuit.toTranscriptWith
  apply cast_program

/-- Compile the gate list once and select all live outputs. The same primary input
can occur at several pins, and a pin can instead be a fixed constant. -/
noncomputable def compile (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) : Table τ o w where
  size := f.circuitSize (.inr ())
  program := (selected f pins (.inr ())).program
  valid := (selected f pins (.inr ())).output
  bit i j := (selected f pins (.inl (i, j))).output

/-- Translating all outputs together costs at most four gates per source gate. -/
theorem size_le (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) :
    (compile f pins).size ≤ 4 * f.size := f.circuitSize_le _

/-- The selected validity reference evaluates to the flag of the original frame. -/
theorem valid_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    (compile f pins).valid.read id x ((compile f pins).program.run x) =
      f.eval (fun j => (pins j).elim x id) (.inr ()) := selected_eval f pins _ x

/-- Every bit reference reads its corresponding frame output from the same run. -/
theorem bit_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (i : Fin o) (j : Fin w)
    (x : τ → Bool) :
    ((compile f pins).bit i j).read id x ((compile f pins).program.run x) =
      f.eval (fun a => (pins a).elim x id) (.inl (i, j)) := by
  change (selected f pins (.inl (i, j))).output.read id x
      ((selected f pins (.inr ())).program.run x) = _
  rw [selected_program f pins (.inr ()) (.inl (i, j))]
  exact selected_eval f pins _ x

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingRankAdder
section
/-!
# Adding a fixed table entry to a binary rank

The include-or-exclude ranking table has fixed integer entries. Each output bit of
addition by such a constant has a formula of linear size in its position. The ripple
carry through a constant bit uses either a single AND or a single OR.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {σ : Type*}

/-- Carry from all lower-order positions in a binary addition by the constant `a`. -/
def carryExpr (wire : ℕ → Expr σ) (a : ℕ) : ℕ → Expr σ
  | 0 => .const false
  | j+1 => if a.testBit j then .or (wire j) (carryExpr wire a j)
           else .and (wire j) (carryExpr wire a j)

/-- Output bit `j` after adding the fixed natural number `a`. -/
def addConstBit (wire : ℕ → Expr σ) (a j : ℕ) : Expr σ :=
  let c := carryExpr wire a j
  let v := Expr.mux (wire j) (.not c) c
  if a.testBit j then .not v else v

private theorem carryExpr_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x w j : ℕ) (hj : j ≤ w)
    (h : ∀ i < j, (wire i).eval input = x.testBit i) :
    (carryExpr wire a j).eval input = BitVec.carry j (BitVec.ofNat w x) (BitVec.ofNat w a) false := by
  induction j with
  | zero => simp [carryExpr, Expr.eval]
  | succ j ih =>
    have hjw : j < w := by omega
    have prev := ih (by omega) (fun i hi => h i (by omega))
    rw [BitVec.carry_succ]
    simp only [BitVec.getLsbD_ofNat, hjw, decide_true, Bool.true_and]
    cases ha : a.testBit j <;> cases hx : x.testBit j <;>
      simp [carryExpr, ha, Expr.eval, h j (by omega), hx, prev, Bool.atLeastTwo]

/-- The formula computes the requested bit of the ordinary natural-number sum. -/
theorem addConstBit_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x j : ℕ)
    (h : ∀ i ≤ j, (wire i).eval input = x.testBit i) :
    (addConstBit wire a j).eval input = (a+x).testBit j := by
  let w := j+1
  have hj : j < w := by dsimp [w]; omega
  have hc := carryExpr_eval wire input a x w j hj.le (fun i hi => h i hi.le)
  have hsum := BitVec.getLsbD_add hj (BitVec.ofNat w x) (BitVec.ofNat w a)
  rw [BitVec.ofNat_add_ofNat, Nat.add_comm x a] at hsum
  simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and] at hsum
  rw [hsum, ← hc]
  cases ha : a.testBit j <;> cases hx : x.testBit j <;>
    simp [addConstBit, ha, hx, Expr.eval, h j le_rfl]

private theorem carryExpr_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (carryExpr wire a j).size ≤ 2*j+1 := by
  induction j with
  | zero => simp [carryExpr, Expr.size]
  | succ j ih =>
    have := h j
    cases ha : a.testBit j <;> simp only [carryExpr, ha, Bool.false_eq_true, ↓reduceIte, Expr.size] <;> omega

/-- At most four formula nodes per lower bit and ten further nodes for the selected bit. -/
theorem addConstBit_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (addConstBit wire a j).size ≤ 4*j+10 := by
  have hc := carryExpr_size wire a j h
  have hw := h j
  cases ha : a.testBit j <;>
    simp only [addConstBit, ha, Bool.false_eq_true, ↓reduceIte, Expr.mux, Expr.size] <;> omega

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSignedLookup
section
/-!
# Boolean circuits for integer multiplicities on fermion paths

A local choice of a derivative and a mode specifies a binomial coefficient with a sign.
Its magnitude can be large even when the set of coefficient addresses is polynomial.
We compare a guessed binary integer against the selected magnitude, using a formula of
linear size in its bit width for each address. Summing the two signed outputs over the
guesses recovers the integer exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Lookup

open VPVNP.VerifierNetwork (Frame)
open VPVNP.Compression (bitWordFinEquiv)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Most-significant-bit-first numbering of a Boolean guess. -/
def number (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  ((Equiv.refl (Fin b)).arrowCongr finTwoEquiv.symm).trans (bitWordFinEquiv b)

private theorem number_succ (b : ℕ) (x : Fin (b+1) → Bool) :
    (number (b+1) x).val = (number b (Fin.tail x)).val + 2^b * (x 0).toNat := by
  have h (y : Bool) : (finTwoEquiv.symm y).val = y.toNat := by cases y <;> rfl
  exact (VPVNP.Compression.bitWordFinEquiv_val b (fun i => finTwoEquiv.symm (x i))).trans
    (congrArg (fun d => (number b (Fin.tail x)).val + 2^b*d) (h (x 0)))

/-- Compare the given guess wires with a fixed natural-number threshold. -/
def less {σ : Type*} : (b : ℕ) → (Fin b → σ) → ℕ → Expr σ
  | 0, _, n => .const (decide (0 < n))
  | b+1, g, n =>
    if n ≤ 2^b then .and (.not (.input (g 0))) (less b (Fin.tail g) n)
    else .or (.not (.input (g 0))) (less b (Fin.tail g) (n - 2^b))

/-- Semantic correctness of the binary comparison, including the top cutoff `2^b`. -/
theorem less_eval {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) (x : σ → Bool) :
    (less b g n).eval x = decide ((number b (x ∘ g)).val < n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    rw [less, number_succ]
    have ht : (number b (x ∘ Fin.tail g)).val < 2^b := (number b _).isLt
    change _ = decide ((number b (x ∘ Fin.tail g)).val + 2^b * (x (g 0)).toNat < n)
    split_ifs with hn <;> cases hx : x (g 0) <;>
      simp only [Expr.eval, hx, ih, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.true_or, Bool.false_or, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
        Nat.add_zero] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

/-- The comparator uses at most three expression nodes per guessed bit. -/
theorem less_size {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) : (less b g n).size ≤ 3*b + 1 := by
  induction b generalizing n with
  | zero => simp [less, Expr.size]
  | succ b ih =>
    rw [less]
    have hn := ih (Fin.tail g) n
    have hs := ih (Fin.tail g) (n-2^b)
    split_ifs <;> simp only [Expr.size] <;> omega

variable {I σ : Type*} [Fintype I]

private def hasSign (v : ℤ) (neg : Bool) : Prop := if neg then v < 0 else 0 < v

private instance (v : ℤ) (neg : Bool) : Decidable (hasSign v neg) := by unfold hasSign; infer_instance

/-- Positive or negative accepting output of an integer table with one selected address. -/
noncomputable def entry (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun i =>
    if hasSign (z i) neg then .and (sel i) (less b g (z i).natAbs) else .const false)

/-- The chosen integer contributes its requested sign exactly below its magnitude. -/
theorem entry_eval [DecidableEq I] (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ)
    (x : σ → Bool) (i : I) (hx : ∀ j, (sel j).eval x = decide (i = j)) (neg : Bool) :
    (entry z sel b g neg).eval x = decide ((if neg then z i < 0 else 0 < z i) ∧
      (number b (x ∘ g)).val < (z i).natAbs) := by
  change _ = decide (hasSign (z i) neg ∧ (number b (x ∘ g)).val < (z i).natAbs)
  apply Bool.eq_iff_iff.mpr
  simp only [entry, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, hx, less_eval, Bool.and_eq_true] at hj
      obtain ⟨hj, hm⟩ := hj
      obtain rfl := of_decide_eq_true hj
      exact ⟨h, of_decide_eq_true hm⟩
    · contradiction
  · rintro ⟨hz, hn⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [ite_eq_left hz, Expr.eval, hx, less_eval]
    simp [hn]

/-- The table circuit has polynomial size in its address count, selector size and bit width. -/
theorem entry_size (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) (a : ℕ)
    (hs : ∀ i, (sel i).size ≤ a) :
    (entry z sel b g neg).size ≤ Fintype.card I * (a + 3*b + 3) + 1 := by
  unfold entry
  apply (Expr.size_disjoin_le _ (a+3*b+2) ?_).trans
  · simp [Nat.add_assoc]
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    split_ifs <;> simp only [Expr.size] <;> have := hs i <;> have := less_size b g (z i).natAbs <;> omega

/-- The standalone lookup gate block with Boolean outputs for each sign. -/
noncomputable def frame (z : I → ℤ) (b : ℕ) : Frame (I ⊕ Fin b) Bool :=
  (Frame.initial id).step (entry z (fun i => .input (.inl i)) b Sum.inr)

/-- Number of gates of the signed lookup block. -/
theorem frame_size (z : I → ℤ) (b : ℕ) : (frame z b).size ≤ 2 * (Fintype.card I * (1+3*b+3) + 1) := by
  simpa only [frame, Frame.initial_size, Nat.zero_add, Fintype.card_bool] using
    Frame.step_size_le (Frame.initial id) (entry z (fun i => Expr.input (Sum.inl i)) b Sum.inr) _
      (fun neg => entry_size z _ b _ neg 1 (fun _ => le_rfl))

private theorem sign_difference (v : ℤ) (r : ℕ) :
    ((decide (0 < v ∧ r < v.natAbs)).toNat : ℤ) - (decide (v < 0 ∧ r < v.natAbs)).toNat =
      signedGuess v r := by
  by_cases hr : r < v.natAbs
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_neg_one_of_neg]
    · simp [signedGuess]
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_one_of_pos]
  · simp [hr, signedGuess]

/-- Recover the exact integer entry by summing signed acceptances over all bit assignments. -/
theorem frame_sum [DecidableEq I] (z : I → ℤ) (b : ℕ) (i : I) (hb : (z i).natAbs ≤ 2^b) :
    ∑ x : Fin b → Bool,
      ((((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) false).toNat : ℤ) -
        ((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) true).toNat) = z i := by
  have he (x : Fin b → Bool) (neg : Bool) := entry_eval z (fun j => Expr.input (Sum.inl j)) b
    Sum.inr (Sum.elim (fun j => decide (i = j)) x) i (fun _ => rfl) neg
  change _ = z i
  calc
    _ = ∑ x : Fin b → Bool, signedGuess (z i) (number b x).val := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [frame, Frame.step_eval]
      have hi : (Frame.initial (id : I ⊕ Fin b → I ⊕ Fin b)).eval (Sum.elim (fun j => decide (i = j)) x) =
          Sum.elim (fun j => decide (i = j)) x := funext (fun j => Frame.initial_eval _ _ j)
      rw [hi, he x false, he x true]
      exact sign_difference (z i) (number b x).val
    _ = ∑ k : Fin (2^b), signedGuess (z i) k.val := (number b).sum_comp (fun k => signedGuess (z i) k.val)
    _ = z i := by rw [Fin.sum_univ_eq_sum_range, sum_signedGuess hb]

end Crossing.Signed.Lookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingMaskCounter
section
/-!
# Counting the occupied fermion modes in Boolean circuits

Each layer reads one occupancy bit. A one-hot counter either stays in place or shifts by a
fixed nonnegative weight. This computes the doubled energy used in the shift test and the
occupation parities used in the signs, with one circuit for all possible occupation masks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.MaskCounter

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- The occupancy bits for a Fock space matrix index. -/
def mask {L : ℕ} (A : Index L) (i : Fin L) : Bool := decide (i.val ∈ A.val)

/-- The natural-number total of the weights at the set occupancy bits. -/
def total {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) : ℕ := ∑ i, if x i then w i else 0

private abbrev Ports (L B : ℕ) := Fin L ⊕ Fin (B+1)

private def partialTotal {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) (t : ℕ) :=
  ∑ i ∈ Finset.range t, if h : i < L then if x ⟨i,h⟩ then w ⟨i,h⟩ else 0 else 0

private def initial {L B : ℕ} : Ports L B → Expr (Fin L)
  | .inl i => .input i
  | .inr j => .const (decide (0 = j.val))

private def layer {L B : ℕ} (w : Fin L → ℕ) (t : ℕ) : Ports L B → Expr (Ports L B)
  | .inl i => .input (.inl i)
  | .inr j =>
    if h : t < L then
      let a := w ⟨t,h⟩
      let prev := if a ≤ j.val then .input (.inr ⟨j.val-a, by omega⟩) else .const false
      Expr.mux (.input (.inl ⟨t,h⟩)) prev (.input (.inr j))
    else .input (.inr j)

private noncomputable def scan {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) : Frame (Fin L) (Ports L B) :=
  ((Frame.initial id).step initial).steps (layer w) t

private theorem scan_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) (x : Fin L → Bool) :
    (∀ i, (scan B w t).eval x (.inl i) = x i) ∧
    ∀ j, (scan B w t).eval x (.inr j) = decide (partialTotal w x t = j.val) := by
  induction t with
  | zero =>
    constructor
    · intro i; simp [scan, initial, Expr.eval]
    · intro j; simp [scan, partialTotal, initial, Expr.eval]; rfl
  | succ t ih =>
    have hs : scan B w (t+1) = (scan B w t).step (layer w t) := rfl
    constructor
    · intro i
      simpa [hs, layer, Expr.eval] using ih.1 i
    · intro j
      rw [hs, Frame.step_eval]
      have hp : partialTotal w x (t+1) = partialTotal w x t +
        (if h : t < L then if x ⟨t,h⟩ then w ⟨t,h⟩ else 0 else 0) := Finset.sum_range_succ _ _
      rw [hp]
      by_cases ht : t < L
      · cases hx : x ⟨t,ht⟩ <;> simp [layer, ht, hx, Expr.eval, ih.1, ih.2]
        split_ifs with h <;> simp only [Expr.eval, ih.2] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
      · simp [layer, ht, Expr.eval, ih.2]

/-- One-hot weighted sum up to a specified output bound. -/
noncomputable def counters {L : ℕ} (B : ℕ) (w : Fin L → ℕ) : Frame (Fin L) (Fin (B+1)) :=
  (scan B w L).select Sum.inr

/-- Every output tests the claimed value of the weighted sum. -/
theorem counters_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (x : Fin L → Bool) (j : Fin (B+1)) :
    (counters B w).eval x j = decide (total w x = j.val) := by
  rw [counters, Frame.select_eval, (scan_eval B w L x).2]
  exact congrArg (fun v => decide (v = j.val)) (Finset.sum_fin_eq_sum_range (fun i => if x i then w i else 0)).symm

/-- Polynomial gate bound for a scan. -/
theorem counters_size {L : ℕ} (B : ℕ) (w : Fin L → ℕ) :
    (counters B w).size ≤ (L+B+1) + L*((L+B+1)*8) := by
  let first : Frame (Fin L) (Ports L B) := (Frame.initial id).step initial
  have hi : first.size ≤ L+B+1 := by
    have h := Frame.step_size_le (Frame.initial id) (initial (L := L) (B := B)) 1
      (by rintro (i|i) <;> rfl)
    simpa [first, Ports, Nat.add_assoc] using h
  have hs := Frame.steps_size_le first (layer w) L 8 (by
    intro t ht p
    cases p with
    | inl i => change 1 ≤ 8; decide
    | inr j =>
      by_cases hj : w ⟨t,ht⟩ ≤ j.val <;> simp [layer, ht, hj, Expr.mux, Expr.size])
  simp only [Ports, Fintype.card_sum, Fintype.card_fin, ← Nat.add_assoc] at hs
  exact hs.trans (Nat.add_le_add_right hi _)

/-- The weighted counter computes a sum over the actual occupied modes. -/
theorem total_index {L : ℕ} (w : ℕ → ℕ) (A : Index L) :
    total (fun i : Fin L => w i) (mask A) = ∑ i ∈ A.val, w i := by
  rw [total, Finset.sum_fin_eq_sum_range]
  have he : A.val = (Finset.range L).filter (· ∈ A.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) h), h⟩, And.right⟩
  conv_rhs => rw [he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi, mask]

/-- The one-hot doubled-energy circuit for a mask of `L` modes. -/
noncomputable def energy (L : ℕ) : Frame (Fin L) (Fin (L*(2*L+1)+1)) :=
  counters _ fun i => 2*i.val+1

/-- The natural-valued energy used by the integral field modes. -/
theorem energy_eval {L : ℕ} (A : Index L) (j : Fin (L*(2*L+1)+1)) :
    (energy L).eval (mask A) j = decide (doubledEnergy A.val = j.val) := by
  rw [energy, counters_eval, total_index (fun i => 2*i+1)]
  rfl

/-- Parity of the selected occupied modes, used for insertion and deletion signs. -/
noncomputable def parity {L : ℕ} (pick : Fin L → Bool) : Frame (Fin L) Unit :=
  (counters L (fun i => (pick i).toNat)).step (fun _ =>
    Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))

/-- The selected population fits in the `L + 1` counter cells. -/
private theorem population_bound {L : ℕ} (pick x : Fin L → Bool) :
    total (fun i => (pick i).toNat) x ≤ L := by
  have h : ∀ i : Fin L, (if x i then (pick i).toNat else 0) ≤ 1 := fun i => by cases x i <;> cases pick i <;> decide
  calc
    _ ≤ ∑ _ : Fin L, 1 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- The parity circuit outputs the oddness of the selected population. -/
theorem parity_eval {L : ℕ} (pick x : Fin L → Bool) :
    (parity pick).eval x () = decide (total (fun i => (pick i).toNat) x % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parity, Frame.step_eval, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j,rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, counters_eval, decide_eq_true_eq] at hj
      rw [hj, h]
    · contradiction
  · intro h
    let j : Fin (L+1) := ⟨_, Nat.lt_succ_of_le (population_bound pick x)⟩
    refine ⟨_, ⟨j,rfl⟩, ?_⟩
    rw [ite_eq_left (show j.val % 2 = 1 from h), Expr.eval, counters_eval]
    simp [j]

/-- Oddness of an arbitrary predicate restricted to the actual source state. -/
theorem parity_eval_index {L : ℕ} (pick : ℕ → Bool) (A : Index L) :
    (parity (fun i : Fin L => pick i)).eval (mask A) () =
      decide ((A.val.filter (fun i => pick i)).card % 2 = 1) := by
  rw [parity_eval, total_index (fun i => (pick i).toNat), Finset.card_filter]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  cases pick i <;> rfl

/-- Polynomial gate bound for all parity tests. -/
theorem parity_size {L : ℕ} (pick : Fin L → Bool) :
    (parity pick).size ≤ (L+L+1) + L*((L+L+1)*8) + (L+1)*2+1 := by
  have hs := Frame.step_size_le (counters L (fun i => (pick i).toNat)) (ρ := Unit)
    (fun _ => Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))
    ((L+1)*2+1) (by
      intro _
      apply (Expr.size_disjoin_le _ 1 ?_).trans
      · simp
      · intro e he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        split_ifs <;> rfl)
  simp only [Fintype.card_unit, one_mul] at hs
  exact hs.trans (by have := counters_size L (fun i => (pick i).toNat); omega)

end Crossing.Signed.MaskCounter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionVerifierAPI
section
/-!
# Local input format for the signed crossing verifier

The two signed output flags contribute their difference. The query ports
consist of a one-hot terminal index, a one-hot padded mode, and occupation
masks of the old and new states. Only the private block is summed locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.VerifierNetwork

/-- The physical query bits of one crossing table. -/
abbrev Query (q H E : ℕ) := Fin q ⊕ Fin (2*H) ⊕ Fin E ⊕ Fin (E+H)

/-- One-hot terminal/mode indicators and the masks on the adjacent state cuts. -/
def queryBits {q H E : ℕ} (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) : Query q H E → Bool :=
  Sum.elim (fun t => decide (t=x)) (Sum.elim (fun r => decide (r=j))
    (Sum.elim (fun i => decide (i.val ∈ old.val)) (fun i => decide (i.val ∈ next.val))))

/-- Positive paths count once and negative paths count with the opposite sign. -/
def signValue (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- A verified local signed crossing circuit, including zeroes on all unused mode codes. -/
structure Checker {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) where
  /-- Number of private witness bits for the local path. -/
  guesses : ℕ
  /-- Two signed output flags on query and private witness bits. -/
  frame : Frame (Query q H E ⊕ Fin guesses) Bool
  /-- The path sum computes the padded integer coefficient of the specified orientation. -/
  correct : ∀ (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)),
    (∑ a : Fin guesses → Bool, signValue (frame.eval (Sum.elim (queryBits x j old next) a))) =
    if h : j.val < w.weight then w.factors E reverse left (⟨j.val,h⟩,next) x old else 0

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFrameCNF
section
/-! # Weighted CNF transcripts for multi-output crossing verifiers

A single gate table computes both the acceptance test and the output flags. For each
weighted occurrence a fresh copy bit is linked to its output reference. This permits
distinct projection weights even for repeated references. The unique transcript of
an accepted input contributes exactly its product of flagged variables and scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FrameCNF

open VPVNP HardnessCNF TranscriptCNF MvPolynomial VerifierNetwork
open scoped Classical

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {g : ℕ}

private abbrev Slots (σ τ : Type*) (g : ℕ) := Bool ⊕ σ ⊕ Fin g ⊕ τ
private abbrev width (σ τ : Type*) [Fintype σ] [Fintype τ] (g : ℕ) := Fintype.card (Slots σ τ g)
private noncomputable abbrev slots := Fintype.equivFin (Slots σ τ g)
private noncomputable abbrev cSlot (b : Bool) : Fin (width σ τ g) := slots (.inl b)
private noncomputable abbrev iSlot (j : σ) : Fin (width σ τ g) := slots (.inr (.inl j))
private noncomputable abbrev gSlot (j : Fin g) : Fin (width σ τ g) := slots (.inr (.inr (.inl j)))
private noncomputable abbrev oSlot (j : τ) : Fin (width σ τ g) := slots (.inr (.inr (.inr j)))
private noncomputable abbrev addr (r : Ref Bool σ g) : Fin (width σ τ g) :=
  address cSlot iSlot gSlot r

private noncomputable def formula (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) : CNF (width σ τ g) :=
  [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] ++
    programClauses cSlot iSlot p gSlot ++
    meetCNF (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true))

private noncomputable def copyWeights {R V : Type*} [One R] (w : Projection R τ V) :
    Projection R (Fin (width σ τ g)) V := fun i => match slots.symm i with
  | .inr (.inr (.inr j)) => w j
  | _ => .inr 1

private noncomputable def fill (p : BooleanTranscript.Program σ g) (out : τ → Ref Bool σ g)
    (x : σ → Bool) : Fin (width σ τ g) → Bool := fun i => match slots.symm i with
  | .inl b => b
  | .inr (.inl j) => x j
  | .inr (.inr (.inl j)) => p.run x j
  | .inr (.inr (.inr j)) => (out j).read id x (p.run x)

private theorem satisfied (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) (z : Fin (width σ τ g) → Bool) :
    Satisfies (formula p ok out) z ↔
      z = fill p out (z ∘ iSlot) ∧ ok.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) = true := by
  have core : Satisfies (formula p ok out) z ↔
      ((z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true) ∧
        Satisfies (programClauses cSlot iSlot p gSlot) z) ∧
        ∀ j, z (oSlot j) = z (addr (out j)) := by
    have pins : Satisfies [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] z ↔
        z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true := by
      simp [Satisfies]
    have link (j : τ) : Satisfies (matchClauses (oSlot j)
        (fun _ : Unit => addr (out j)) (fun _ => true)) z ↔ z (oSlot j) = z (addr (out j)) := by
      rw [satisfies_matchClauses]
      simp only [forall_const]
      exact Bool.eq_iff_iff.symm
    simp only [formula, satisfies_append, pins, satisfies_meetCNF, link]
  rw [core]
  constructor
  · rintro ⟨⟨⟨hc0, hc1, hok⟩, hgate⟩, hout⟩
    have hc : ∀ b, z (cSlot b) = b := by intro b; cases b <;> assumption
    have hg := (satisfies_programClauses cSlot iSlot p gSlot z hc).mp hgate
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨?_, (readAddr ok).symm.trans hok⟩
    funext i
    obtain ⟨j, rfl⟩ := slots.surjective i
    rcases j with b | x | v | o
    · simpa only [fill, Equiv.symm_apply_apply] using hc b
    · simp [fill]
    · simpa only [fill, Equiv.symm_apply_apply, Function.comp_apply] using congrFun hg v
    · simpa only [fill, Equiv.symm_apply_apply] using (hout o).trans (readAddr _)
  · rintro ⟨hz, hok⟩
    have val (j : Slots σ τ g) := congrFun hz (slots j)
    have hc (b : Bool) : z (cSlot b) = b := by simpa [fill] using val (.inl b)
    have hg : z ∘ gSlot = p.run (z ∘ iSlot) := by
      funext i
      simpa [fill, Function.comp_def] using val (.inr (.inr (.inl i)))
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨⟨⟨hc false, hc true, (readAddr ok).trans hok⟩,
      (satisfies_programClauses cSlot iSlot p gSlot z hc).mpr hg⟩, fun j => ?_⟩
    rw [readAddr]
    simpa [fill] using val (.inr (.inr (.inr j)))

private theorem product_fill {R V : Type*} [CommRing R] (p : BooleanTranscript.Program σ g)
    (out : τ → Ref Bool σ g) (w : Projection R τ V) (x : σ → Bool) :
    (∏ i, if fill p out x i then (copyWeights w i).elim X C else 1) =
      ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 := by
  rw [← slots.prod_comp]
  simp [fill, copyWeights, Slots, Fintype.prod_sum_type]

private theorem weighted (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) {R V : Type*} [CommRing R] (w : Projection R τ V) :
    weightedCNF (formula p ok out) (fun i => (copyWeights w i).elim X C) =
      ∑ x : σ → Bool, if ok.read id x (p.run x) then
        ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 else 0 := by
  classical
  have inputs (x : σ → Bool) : fill p out x ∘ iSlot = x := by funext j; simp [fill]
  have hinj : Function.Injective (fill p out) := by
    intro x y he
    simpa only [inputs] using congrArg (fun z => z ∘ iSlot) he
  rw [weightedCNF, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fill p out))),
    Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [satisfied, inputs]
    simp [product_fill]
  · intro z _ hmiss
    have h : ¬ Satisfies (formula p ok out) z := by
      intro hz
      exact hmiss (Finset.mem_image.mpr ⟨z ∘ iSlot, Finset.mem_univ _, ((satisfied ..).mp hz).1.symm⟩)
    simp [h]

private theorem same_cast_program {σ : Type*} {n m : ℕ} (h : n=m)
    (p : BooleanTranscript.Program σ n) (r s : Ref Bool σ n) :
    ((h ▸ (⟨p,r⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) =
    ((h ▸ (⟨p,s⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) := by
  cases h
  rfl

private theorem common_program {O : Type*} [Fintype O] (f : Frame σ O) (i j : O) :
    (f.circuit i).program = (f.circuit j).program := by
  unfold Frame.circuit CookCircuit.toTranscriptWith
  apply same_cast_program

/-- Weighted flags on one shared Boolean frame have a parsimonious weighted CNF
with linear width and literal count. Input references and output references can repeat. -/
theorem exists_weightedCNF {O R V : Type*} [Fintype O] [CommRing R] (f : Frame σ O)
    (accept : O) (outputs : τ → O) (w : Projection R τ V) :
    ∃ k ≤ 2 + Fintype.card σ + 4 * f.size + Fintype.card τ,
      ∃ c : CNF k, literalCount c ≤ 3 + 28 * f.size + 4 * Fintype.card τ ∧
      ∃ a : Projection R (Fin k) V,
        weightedCNF c (fun i => (a i).elim X C) =
          ∑ x : σ → Bool, if f.eval x accept then
            ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  let p := (f.circuit accept).program
  let ok := (f.circuit accept).output
  let out (j : τ) : Ref Bool σ (f.circuitSize accept) := (f.circuit (outputs j)).output
  have hsize := f.circuitSize_le accept
  refine ⟨width σ τ (f.circuitSize accept), ?_, formula p ok out, ?_, copyWeights w, ?_⟩
  · simp only [width, Slots, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    omega
  · have hg := literalCount_programClauses_le cSlot iSlot p (gSlot (τ := τ))
    have hl := literalCount_meetCNF_const
      (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true)) 4
      (fun _ => by simp [literalCount_matchClauses])
    unfold formula
    rw [literalCount_append, literalCount_append, hl]
    have hpin : literalCount [[(cSlot false, false)], [(cSlot true, true)],
        [(addr (τ := τ) ok, true)]] = 3 := rfl
    rw [hpin]
    omega
  · rw [weighted]
    have hok (x : σ → Bool) : ok.read id x (p.run x) = f.eval x accept :=
      f.circuit_eval accept x
    have hout (j : τ) (x : σ → Bool) : (out j).read id x (p.run x) = f.eval x (outputs j) := by
      rw [show p = (f.circuit (outputs j)).program from common_program f _ _]
      exact f.circuit_eval (outputs j) x
    simp only [hok, hout]

end Crossing.FrameCNF

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFrameProjection
section
/-! # Specializing the universal signed family to a weighted Boolean frame

The frame arities and number of gates bound its literal CNF linearly. The literal
query compiler then gives one fixed polynomial length bound, and padding supplies
the projection at every greater length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP HardnessCNF MvPolynomial VerifierNetwork
open scoped Classical

private theorem weightedLength_le (B k L : ℕ) (hk : k ≤ 2 + 6*B) (hL : L ≤ 3 + 32*B) :
    1000 * ((L+1)*(2+L)*(k+1)+1)^2+k ≤ 100000000000 * (B+1)^6 := by
  let b := B + 1
  have h1 : L+1 ≤ 33*b := by dsimp [b]; omega
  have h2 : 2+L ≤ 34*b := by dsimp [b]; omega
  have h3 : k+1 ≤ 7*b := by dsimp [b]; omega
  have hp : 1 ≤ b^3 := Nat.pow_pos (by dsimp [b]; omega)
  have hk6 : k ≤ 6 * b^6 := by
    have h := Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 6 by decide)
    simp only [pow_one] at h
    dsimp [b] at *
    omega
  calc
    _ ≤ 1000 * ((33*b)*(34*b)*(7*b) + b^3)^2 + 6*b^6 := by gcongr
    _ ≤ 100000000000 * b^6 := by ring_nf; omega

/-- All sufficiently long signed polynomials project to the weighted Boolean-sum
of the frame, with a degree-six uniform length bound in its dimensions and gate count. -/
theorem frame_projection_at_length {R V σ O τ : Type*} [CommRing R] [Fintype σ]
    [Fintype O] [Fintype τ] (f : Frame σ O) (accept : O) (outputs : τ → O)
    (w : Projection R τ V) (B n : ℕ) (hσ : Fintype.card σ ≤ B) (hτ : Fintype.card τ ≤ B)
    (hf : f.size ≤ B) (hn : 100000000000 * (B+1)^6 ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        ∑ x : σ → Bool, if f.eval x accept then
          ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  obtain ⟨k, hk, c, hc, a, ha⟩ := FrameCNF.exists_weightedCNF f accept outputs w
  have h := weightedLength_le B k (literalCount c) (by omega) (by omega)
  obtain ⟨φ, hφ⟩ := weightedCNF_projection_at_length c a n (h.trans hn)
  exact ⟨φ, hφ.trans ha⟩

end Crossing

end BorderVNP
end Computability
end OAI
end
