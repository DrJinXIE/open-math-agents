-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.UniversalMachine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

-- SOURCE OAI.Computability.VPVNP.ChoiceWitness
section
/-!
# Canonical accepting-path witnesses

For the counting polynomial in §1.1 of *VP and VNP differ over every field*, we use
one Boolean choice for every machine step. This is the combinatorial counting identity
that lets the VNP summand verify one candidate path deterministically.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- One choice bit per step. A single transition consumes zero, and an early halt
accepts only the all-zero unused suffix. The two instructions in a branch have
separate bits even when they induce the same successor configuration. -/
def acceptsChoices (p : Program) : (t : ℕ) → Config p.extra → (Fin t → Bool) → Bool
  | 0, c, _ => decide (c.state.val = 1)
  | t + 1, c, w =>
    if c.state.val = 1 then decide (w = fun _ => false) else if c.state.val = 0 then false else
      match branches p c with
      | .stop => false
      | .one a => !w 0 && acceptsChoices p t (advance c a) (Fin.tail w)
      | .two a b => acceptsChoices p t (advance c (if w 0 then b else a)) (Fin.tail w)

/-- Enter rejection without further tape operations. -/
def reject {extra : ℕ} (c : Config extra) : Config extra := { c with state := 0 }

/-- Consume a single witness bit. Invalid choices enter the rejecting state, which is
absorbing. An accepting halt survives precisely the zero padding of a canonical witness. -/
def choiceStep (p : Program) (c : Config p.extra) (bit : Bool) : Config p.extra :=
  if c.state.val = 1 then if bit then reject c else c
  else if c.state.val = 0 then c
  else match branches p c with
    | .stop => reject c
    | .one a => if bit then reject c else advance c a
    | .two a b => advance c (if bit then b else a)

private theorem acceptsChoices_of_accept (p : Program) (t : ℕ) (c : Config p.extra)
    (ha : c.state.val = 1) (w : Fin t → Bool) :
    acceptsChoices p t c w = decide (w = fun _ => false) := by
  cases t with
  | zero => simp [acceptsChoices, ha, Subsingleton.elim w (fun _ => false)]
  | succ t => simp [acceptsChoices, ha]

private theorem acceptsChoices_of_reject (p : Program) (t : ℕ) (c : Config p.extra)
    (hr : c.state.val = 0) (w : Fin t → Bool) : acceptsChoices p t c w = false := by
  cases t <;> simp [acceptsChoices, hr]

private theorem all_zero_succ {t : ℕ} (w : Fin (t + 1) → Bool) :
    (w = fun _ => false) ↔ w 0 = false ∧ Fin.tail w = fun _ => false := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, ht⟩
    funext i
    refine Fin.cases h₀ (fun j => ?_) i
    exact congrFun ht j

/-- Consuming the leading bit agrees with one deterministic machine transition. -/
theorem acceptsChoices_succ (p : Program) (t : ℕ) (c : Config p.extra) (w : Fin (t + 1) → Bool) :
    acceptsChoices p (t + 1) c w = acceptsChoices p t (choiceStep p c (w 0)) (Fin.tail w) := by
  have reject_bit := acceptsChoices_of_reject p t (reject c) rfl (Fin.tail w)
  by_cases ha : c.state.val = 1
  · cases hb : w 0 <;>
      simp [acceptsChoices, choiceStep, ha, hb, all_zero_succ, acceptsChoices_of_accept p t c ha,
        reject_bit]
  by_cases hr : c.state.val = 0
  · simp [acceptsChoices, choiceStep, hr, acceptsChoices_of_reject p t c hr]
  cases h : branches p c with
  | stop => simp [acceptsChoices, choiceStep, ha, hr, h, reject_bit]
  | one a => cases hb : w 0 <;> simp [acceptsChoices, choiceStep, ha, hr, h, hb, reject_bit]
  | two a b => simp [acceptsChoices, choiceStep, ha, hr, h]

/-- The final state of the fixed-length simulation determines the verifier's answer. -/
theorem acceptsChoices_eq_foldl (p : Program) (t : ℕ) (c : Config p.extra) (w : Fin t → Bool) :
    acceptsChoices p t c w = decide (((List.ofFn w).foldl (choiceStep p) c).state.val = 1) := by
  induction t generalizing c with
  | zero => simp [acceptsChoices]
  | succ t ih =>
    rw [acceptsChoices_succ, List.ofFn_succ, List.foldl_cons]
    exact ih _ _

private theorem sum_choice_succ {t : ℕ} (f : (Fin (t + 1) → Bool) → ℕ) :
    ∑ w, f w = (∑ v, f (Fin.cons false v)) + ∑ v, f (Fin.cons true v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Counting accepting strings of fixed length recovers the number of accepting paths
of the encoded machine within the step bound, with each halted path counted once. -/
theorem paths_eq_sum_choices (p : Program) (t : ℕ) (c : Config p.extra) :
    paths p t c = ∑ w, if acceptsChoices p t c w then 1 else 0 := by
  induction t generalizing c with
  | zero => simp [paths, acceptsChoices]
  | succ t ih =>
    rw [paths]
    by_cases ha : c.state.val = 1
    · simp [ha, acceptsChoices]
    by_cases hr : c.state.val = 0
    · simp [hr, acceptsChoices]
    simp only [ha, hr, ite_false]
    cases h : branches p c with
    | stop => simp [ha, hr, h, acceptsChoices]
    | one a => rw [sum_choice_succ]; simp [acceptsChoices, ha, hr, h, ih]
    | two a b => rw [sum_choice_succ]; simp [acceptsChoices, ha, hr, h, ih]

/-- The cardinality form of the fixed-length witness identity. -/
theorem paths_eq_card_choices (p : Program) (t : ℕ) (c : Config p.extra) :
    paths p t c = (Finset.univ.filter (fun w => acceptsChoices p t c w)).card := by
  rw [paths_eq_sum_choices]
  simpa only [Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun w => acceptsChoices p t c w = true) Finset.univ)

end UniversalMachine

section

open UniversalMachine

/-- A candidate for the coefficient indexed by `x` consists of one bit per clock tick. -/
def verifiesInput {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ clockExponent) → Bool) : Bool :=
  let input := List.ofFn x
  match decode input with
  | none => false
  | some p => acceptsChoices p (n ^ clockExponent) (initial p input) w

/-- The number of canonical witnesses is the coefficient `U_n(x)` from equation (1.1). -/
theorem acceptingCount_eq_card_witnesses {n : ℕ} (x : Fin n → Bool) :
    acceptingCount x = (Finset.univ.filter (fun w => verifiesInput x w)).card := by
  cases h : decode (List.ofFn x) with
  | none => simp [acceptingCount, verifiesInput, h]
  | some p => simp [acceptingCount, verifiesInput, h, paths_eq_card_choices]

/-- The Boolean witness sum gives the same coefficient in every target semiring. -/
theorem acceptingCount_eq_sum_witnesses {R : Type*} [Semiring R] {n : ℕ}
    (x : Fin n → Bool) :
    (acceptingCount x : R) = ∑ w, if verifiesInput x w then 1 else 0 := by
  rw [acceptingCount_eq_card_witnesses]
  exact Finset.natCast_card_filter _ _

end

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeWire
section
/-!
# The output wires of the coefficient machine's table decoder

A wire can test validity, recognize the empty program, or request a specific instruction at a
specific row and branch. A request records both tape updates and the target state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- The target state and the two symbol-and-motion pairs tested by an instruction query at
input length `n`. -/
abbrev InstructionKey (n : ℕ) := Fin (n + 2) × Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- A decoder output testing validity, the empty program, or the instruction in a specific
transition slot. -/
inductive DecoderWire (n : ℕ)
  | valid
  | empty
  | slot (row : Fin (9 * n)) (branch : Bool) (key : InstructionKey n)
  deriving DecidableEq, Fintype

theorem decoderWire_card (n : ℕ) :
    Fintype.card (DecoderWire n) = 2 + 9 * n * 2 * (n + 2) * 81 := by
  let e : DecoderWire n ≃ Unit ⊕ Unit ⊕ (Fin (9 * n) × Bool × InstructionKey n) :=
    { toFun := fun | .valid => .inl () | .empty => .inr (.inl ())
                   | .slot i c k => .inr (.inr (i, c, k))
      invFun := fun | .inl _ => .valid | .inr (.inl _) => .empty
                    | .inr (.inr (i, c, k)) => .slot i c k
      left_inv := by intro q; cases q <;> rfl
      right_inv := by rintro (_ | (_ | ⟨i,c,k⟩)) <;> rfl }
  rw [Fintype.card_congr e]
  simp [InstructionKey]
  ring

/-- Read one branch slot of a row. A one-branch row uses the false slot. -/
def rowInstruction {extra : ℕ} : Branches extra → Bool → Option (Instruction extra)
  | .stop, _ => none
  | .one a, false => some a
  | .one _, true => none
  | .two a _, false => some a
  | .two _ b, true => some b

/-- The queried target, writes, and movements all agree with the literal instruction, comparing
target indices by value. -/
def KeyMatches {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) : Prop :=
  a.target.val = k.1.val ∧ a.firstSymbol = k.2.1 ∧ a.firstMove = k.2.2.1 ∧
    a.secondSymbol = k.2.2.2.1 ∧ a.secondMove = k.2.2.2.2

instance {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) :
    Decidable (KeyMatches k a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The predicate on a decoded program expressed by a particular decoder output wire. -/
def wireHolds {n : ℕ} (p : Program) : DecoderWire n → Prop
  | .valid => True
  | .empty => p.extra = 0
  | .slot i c k =>
    ∃ row a, p.rows[i.val]? = some row ∧ rowInstruction row c = some a ∧ KeyMatches k a

/-- The global check on the running state count for the requested output. -/
def queryAllowed {n : ℕ} : DecoderWire n → ℕ → Prop
  | .valid, _ => True
  | .empty, extra => extra = 0
  | .slot i _ _, extra => i.val < 9 * extra

instance {n : ℕ} (q : DecoderWire n) (extra : ℕ) : Decidable (queryAllowed q extra) := by
  cases q <;> unfold queryAllowed <;> infer_instance

/-- Local constraint at the indexed row. -/
def keepRow {n extra : ℕ} : DecoderWire n → ℕ → Branches extra → Bool
  | .valid, _, _ | .empty, _, _ => true
  | .slot i c k, j, b => if j = i.val then
      (rowInstruction b c).any fun a => decide (KeyMatches k a)
    else true

/-- Every indexed row passes the requested decoder test, including the queried branch when its
row is reached. -/
def RowsKeep {n extra : ℕ} (q : DecoderWire n) (rows : List (Branches extra)) : Prop :=
  ∀ (i : ℕ) (b : Branches extra), rows[i]? = some b → keepRow q i b = true

theorem query_iff {n : ℕ} (q : DecoderWire n) (p : Program) :
    wireHolds p q ↔ queryAllowed q p.extra ∧ RowsKeep q p.rows := by
  cases q with
  | valid | empty => simp [wireHolds, queryAllowed, RowsKeep, keepRow]
  | slot i c k =>
    constructor
    · rintro ⟨b, a, hrow, ha, hk⟩
      have hi : i.val < p.rows.length := (List.getElem?_eq_some_iff.mp hrow).1
      refine ⟨by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi, ?_⟩
      intro j b' hb'
      by_cases hj : j = i.val
      · subst j
        rw [hrow] at hb'
        cases hb'
        simp [keepRow, ha, hk]
      · simp [keepRow, hj]
    · rintro ⟨hi, h⟩
      have hlen : i.val < p.rows.length := by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi
      let b := p.rows[i.val]
      have hb : p.rows[i.val]? = some b := List.getElem?_eq_getElem hlen
      have ha := h i.val b hb
      cases hx : rowInstruction b c with
      | none => simp [keepRow, hx] at ha
      | some a =>
        exact ⟨b, a, hb, hx, by simpa [keepRow, hx] using ha⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end
