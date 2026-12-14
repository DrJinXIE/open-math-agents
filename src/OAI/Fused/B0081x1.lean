-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramUnary
import OAI.Fused.B0014
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramLookupSpec
import OAI.LinearAlgebra.SpectralBooks.SignedWitness
import Mathlib.Order.Filter.AtTopBot.Basic

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramUnaryCircuit
section
/-! # Boolean verification of a self-delimiting sequence of fields

The input bits, unary field indicators, and cursor guesses are supplied by wire
selectors or Boolean subcircuits. The verifier tests the value of each cursor
and every consumed input bit. An out-of-range transition always rejects.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Unary

open ExactQuantumFactoring BooleanNetwork
open scoped Classical

variable {n s m : ℕ}

def andOver {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) : BooleanNetwork m 1 :=
  all (List.ofFn (fun i => f ((Fintype.equivFin ι).symm i)))

def orOver {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) : BooleanNetwork m 1 :=
  any (List.ofFn (fun i => f ((Fintype.equivFin ι).symm i)))

theorem andOver_eval {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) (x : Basis m) :
    (andOver f).eval x 0 = true ↔ ∀ i, (f i).eval x 0 = true := by
  simp only [andOver, all_eval, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  exact (Fintype.equivFin ι).symm.forall_congr_right (q := fun i => (f i).eval x 0 = true)

theorem orOver_eval {ι : Type*} [Fintype ι] (f : ι → BooleanNetwork m 1) (x : Basis m) :
    (orOver f).eval x 0 = true ↔ ∃ i, (f i).eval x 0 = true := by
  simp only [orOver, any_eval, List.mem_ofFn, exists_exists_eq_and]
  exact (Fintype.equivFin ι).symm.exists_congr_right (q := fun i => (f i).eval x 0 = true)

theorem andOver_count {ι : Type*} [Fintype ι] {C : ℕ} (f : ι → BooleanNetwork m 1)
    (hf : ∀ i, (f i).net.count ≤ C) : (andOver f).net.count ≤ Fintype.card ι*(C+1)+1 := by
  apply (all_count _ (c := C) ?_).trans (by simp)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hf _

theorem orOver_count {ι : Type*} [Fintype ι] {C : ℕ} (f : ι → BooleanNetwork m 1)
    (hf : ∀ i, (f i).net.count ≤ C) : (orOver f).net.count ≤ Fintype.card ι*(C+4)+1 := by
  apply (any_count _ (c := C) ?_).trans (by simp)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hf _

private def equalBit (g : BooleanNetwork m 1) (b : Bool) := if b then g else g.bnot

private theorem equalBit_eval (g : BooleanNetwork m 1) (b : Bool) (x : Basis m) :
    (equalBit g b).eval x 0 = true ↔ g.eval x 0 = b := by cases b <;> simp [equalBit]

private theorem equalBit_count (g : BooleanNetwork m 1) (b : Bool) :
    (equalBit g b).net.count ≤ g.net.count + 1 := by cases b <;> simp [equalBit]

private def hot (markers : Fin (n+1) → BooleanNetwork m 1) (t : Fin (n+1)) :=
  andOver fun j => equalBit (markers j) (decide (j=t))

private theorem hot_eval (g : Fin (n+1) → BooleanNetwork m 1) (t : Fin (n+1)) (x : Basis m) :
    (hot g t).eval x 0 = true ↔ ∀ j, (g j).eval x 0 = true ↔ j = t := by
  rw [hot, andOver_eval]
  apply forall_congr'
  intro j
  rw [equalBit_eval, Bool.eq_iff_iff, decide_eq_true_eq]

private theorem hot_count (g : Fin (n+1) → BooleanNetwork m 1) (t : Fin (n+1)) {C : ℕ}
    (hg : ∀ i, (g i).net.count ≤ C) : (hot g t).net.count ≤ (n+1)*(C+2)+1 := by
  apply (andOver_count _ (C := C+1) (fun j => (equalBit_count _ _).trans (Nat.add_le_add_right (hg j) 1))).trans
  simp

/-- Bounds on the input and cursor domains prevent a field from running past the last bit. -/
private def matchWord (inp : Fin n → BooleanNetwork m 1) (b : Fin (n+1)) (z : Slot n)
    (hi : b.val + (emit z).length ≤ n) :=
  andOver fun j : Fin (emit z).length =>
    equalBit (inp ⟨b.val+j.val, by have := j.isLt; omega⟩) ((emit z)[j.val])

private theorem matchWord_eval (inp : Fin n → BooleanNetwork m 1) (b : Fin (n+1))
    (z : Slot n) (hi) (x : Basis m) :
    (matchWord inp b z hi).eval x 0 = true ↔
      emit z <+: (List.ofFn fun i => (inp i).eval x 0).drop b.val := by
  rw [matchWord, andOver_eval, List.prefix_iff_getElem]
  constructor
  · intro hf
    refine ⟨by simp only [List.length_drop, List.length_ofFn]; omega, fun j hj => ?_⟩
    rw [List.getElem_drop, List.getElem_ofFn]
    exact ((equalBit_eval _ _ _).mp (hf ⟨j,hj⟩)).symm
  · rintro ⟨_,h⟩ j
    apply (equalBit_eval _ _ _).mpr
    simpa only [List.getElem_drop, List.getElem_ofFn] using (h j j.isLt).symm

private theorem matchWord_count (inp : Fin n → BooleanNetwork m 1) (b : Fin (n+1)) (z : Slot n) (hi)
    {C : ℕ} (h : ∀ i, (inp i).net.count ≤ C) : (matchWord inp b z hi).net.count ≤ (n+1)*(C+2)+1 := by
  apply (andOver_count _ (C := C+1) (fun _ => (equalBit_count _ _).trans (Nat.add_le_add_right (h _) 1))).trans
  simp only [Fintype.card_fin]
  gcongr
  omega

/-- The Boolean wires supplied to the verifier. Each option-valued slot uses
one indicator for each possible value, including the disabled value. -/
structure Wires (m n s : ℕ) where
  input : Fin n → BooleanNetwork m 1
  field : Fin s → Slot n → BooleanNetwork m 1
  cursor : Fin (s+1) → Fin (n+1) → BooleanNetwork m 1

private def branch (W : Wires m n s) (i : Fin s) (b : Fin (n+1)) (z : Slot n) :
    BooleanNetwork m 1 :=
  if hb : b.val + (emit z).length ≤ n then
    (((W.cursor i.castSucc b).band (W.field i z)).band (matchWord W.input b z hb)).band
      (hot (W.cursor i.succ) ⟨_, Nat.lt_succ_iff.mpr hb⟩)
  else constant false

private theorem branch_eval (W : Wires m n s) (i : Fin s) (b : Fin (n+1)) (z : Slot n) (x : Basis m) :
    (branch W i b z).eval x 0 = true ↔
      (W.field i z).eval x 0 = true ∧ ∃ t, (W.cursor i.castSucc b).eval x 0 = true ∧
        Step (fun j => (W.input j).eval x 0) b t z ∧
        ∀ j, (W.cursor i.succ j).eval x 0 = true ↔ j = t := by
  by_cases hb : b.val + (emit z).length ≤ n
  · simp only [branch, hb, ↓reduceDIte, eval_band, Bool.and_eq_true, matchWord_eval, hot_eval, Step]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
      exact ⟨h2,_,h1,⟨rfl,h3⟩,h4⟩
    · rintro ⟨h2,t,h1,⟨ht,h3⟩,h4⟩
      have eq : t = ⟨_, Nat.lt_succ_iff.mpr hb⟩ := Fin.ext ht
      exact ⟨⟨⟨h1,h2⟩,h3⟩,eq ▸ h4⟩
  · simp only [branch, hb, ↓reduceDIte, eval_constant, Bool.false_eq_true, false_iff]
    rintro ⟨_,t,_,ht,_⟩
    exact hb (ht.1 ▸ Nat.lt_succ_iff.mp t.isLt)

def check (W : Wires m n s) : BooleanNetwork m 1 :=
  (hot (W.cursor 0) 0).band (andOver fun i => orOver fun b => orOver fun z => branch W i b z)

/-- Correctness holds on every proposed Boolean cursor array. Thus malformed
or multiply-marked cursor guesses also reject. -/
theorem check_correct (W : Wires m n s) (x : Basis m) (f : Fin s → Slot n)
    (hf : ∀ i z, (W.field i z).eval x 0 = true ↔ z = f i) :
    (check W).eval x 0 = true ↔ LocalCheck (fun j => (W.input j).eval x 0) f
      (fun i j => (W.cursor i j).eval x 0 = true) := by
  simp only [check, eval_band, Bool.and_eq_true, hot_eval, andOver_eval, orOver_eval,
    branch_eval, hf, exists_eq_left, LocalCheck]

private theorem branch_count (W : Wires m n s) (i : Fin s) (b : Fin (n+1)) (z : Slot n)
    {C : ℕ} (hi : ∀ j, (W.input j).net.count ≤ C) (hf : ∀ i z, (W.field i z).net.count ≤ C)
    (hc : ∀ i j, (W.cursor i j).net.count ≤ C) :
    (branch W i b z).net.count ≤ 2*C + 2*((n+1)*(C+2)+1) + 3 := by
  by_cases hb : b.val + (emit z).length ≤ n
  · rw [branch, dite_eq_left hb]
    simp only [count_band]
    have hm := matchWord_count _ _ _ hb hi
    have hh := hot_count (W.cursor i.succ) ⟨_, Nat.lt_succ_iff.mpr hb⟩ (hc i.succ)
    have := hf i z
    have := hc i.castSucc b
    omega
  · rw [branch, dite_eq_right hb, count_constant]
    omega

/-- The gate bound is cubic in input length, linear in slot count and linear
in the largest input-selector cost. -/
theorem check_count (W : Wires m n s) (C : ℕ)
    (hi : ∀ j, (W.input j).net.count ≤ C) (hf : ∀ i z, (W.field i z).net.count ≤ C)
    (hc : ∀ i j, (W.cursor i j).net.count ≤ C) :
    (check W).net.count ≤ 200*(s+1)*(n+2)^3*(C+1) := by
  let H := (n+1)*(C+2)+1
  let T := 2*C+2*H+3
  have hz i b : (orOver (fun z => branch W i b z)).net.count ≤ (n+2)*(T+4)+1 := by
    apply (orOver_count _ (C := T) (fun z => branch_count _ _ _ _ hi hf hc)).trans
    simp [Slot]
  have hb i : (orOver (fun b => orOver fun z => branch W i b z)).net.count ≤
      (n+1)*((n+2)*(T+4)+1+4)+1 := by
    simpa only [Fintype.card_fin] using orOver_count _ (hz i)
  have ha := andOver_count _ hb
  have hh := hot_count (W.cursor 0) 0 (hc 0)
  rw [check, count_band]
  simp only [Fintype.card_fin] at ha
  calc
    _ ≤ H + (s*((n+1)*((n+2)*(T+4)+1+4)+1+1)+1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hh ha) 1
    _ ≤ _ := by
      dsimp only [H,T]
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- A body of length `b` follows its `b+1`-bit header. The verifier reads
the last cursor at the resulting combined length, rejecting overflow. -/
def frameTest (frame last : Fin (n+1) → BooleanNetwork m 1) : BooleanNetwork m 1 :=
  orOver fun r : Fin (n+1) =>
    if h : 2*r.val+1 ≤ n then (frame r).band (last ⟨_,Nat.lt_succ_iff.mpr h⟩) else constant false

theorem frameTest_correct (frame last : Fin (n+1) → BooleanNetwork m 1) (x : Basis m)
    (r e : Fin (n+1)) (hr : ∀ j, (frame j).eval x 0 = true ↔ j = r)
    (he : ∀ j, (last j).eval x 0 = true ↔ j = e) :
    (frameTest frame last).eval x 0 = true ↔ e.val = 2*r.val+1 := by
  rw [frameTest, orOver_eval]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : 2*j.val+1 ≤ n
    · simp only [dite_eq_left h, eval_band, Bool.and_eq_true, hr, he] at hj
      obtain ⟨rfl,hh⟩ := hj
      exact (congrArg Fin.val hh).symm
    · simp only [dite_eq_right h, eval_constant, Bool.false_eq_true] at hj
  · intro hh
    have h : 2*r.val+1 ≤ n := hh ▸ Nat.lt_succ_iff.mp e.isLt
    exact ⟨r, by simp only [dite_eq_left h, eval_band, Bool.and_eq_true, hr, he, true_and]
                 exact Fin.ext hh.symm⟩

theorem frameTest_count (frame last : Fin (n+1) → BooleanNetwork m 1) {C : ℕ}
    (hr : ∀ i, (frame i).net.count ≤ C) (he : ∀ i, (last i).net.count ≤ C) :
    (frameTest frame last).net.count ≤ (n+1)*(2*C+5)+1 := by
  apply (orOver_count (f := fun r : Fin (n+1) => if h : 2*r.val+1 ≤ n then (frame r).band (last ⟨_,Nat.lt_succ_iff.mpr h⟩) else constant false) (C := 2*C+1) ?_).trans
  · simp
  · intro r
    by_cases h : 2*r.val+1 ≤ n
    · rw [dite_eq_left h, count_band]
      have := hr r
      have := he ⟨_,Nat.lt_succ_iff.mpr h⟩
      omega
    · rw [dite_eq_right h, count_constant]
      omega

end SignedProgram.Unary

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramLookup
section
/-! # Bounded Boolean networks for transition-table lookup

The key compares state, input symbol, and all active work-head symbols.
A priority multiplexer returns the requested action field of the first active
matching row. The encoded program and the current configuration may both be
inputs to the network.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram
open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

variable {n a : ℕ}

/-- The primitive Boolean tests on encoded rows and the machine configuration. -/
structure LookupSignals (n a : ℕ) where
  rowActive : Fin n → BooleanNetwork a 1
  stateEq : Fin n → BooleanNetwork a 1
  inputEq : Fin n → BooleanNetwork a 1
  tapeActive : Fin n → BooleanNetwork a 1
  workEq : Fin n → Fin n → BooleanNetwork a 1

/-- Meaning of each test on a particular input string. -/
structure LookupSignals.Agrees (W : LookupSignals n a) (x : Fin a → Bool) (t : Table n)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol) : Prop where
  row : ∀ i, (W.rowActive i).eval x 0 = decide (i.val < t.rows.val)
  state : ∀ i, (W.stateEq i).eval x 0 = decide ((t.row i).state = q)
  input : ∀ i, (W.inputEq i).eval x 0 = decide ((t.row i).input = s)
  tape : ∀ j, (W.tapeActive j).eval x 0 = decide (j.val < t.tapes.val)
  work : ∀ i j, (W.workEq i j).eval x 0 = decide ((t.row i).reads j = w j)

def rowMatchNet (W : LookupSignals n a) (i : Fin n) : BooleanNetwork a 1 :=
  (((W.rowActive i).band (W.stateEq i)).band (W.inputEq i)).band <|
    all (List.ofFn fun j => (W.tapeActive j).bnot.bor (W.workEq i j))

theorem rowMatchNet_eval (W : LookupSignals n a) (x : Fin a → Bool) (t : Table n)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol)
    (h : W.Agrees x t q s w) (i : Fin n) :
    (rowMatchNet W i).eval x 0 = keyMatch t q s w i := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowMatchNet, eval_band, h.row, h.state, h.input, Bool.and_eq_true,
    decide_eq_true_eq, all_eval, keyMatch]
  have hwork :
      (∀ c ∈ List.ofFn (fun j => (W.tapeActive j).bnot.bor (W.workEq i j)), c.eval x 0 = true) ↔
      ∀ j : Fin n, j.val < t.tapes.val → (t.row i).reads j = w j := by
    simp [List.mem_ofFn, h.tape, h.work, or_iff_not_imp_left]
  rw [hwork]
  tauto

/-- Evaluate whichever Boolean field is requested, with the specified fallback bit. -/
private def priority (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) : List (Fin n) → BooleanNetwork a 1
  | [] => constant fallback
  | i :: rest => mux (rowMatchNet W i) (field i) (priority W field fallback rest)

def lookupBitNet (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) : BooleanNetwork a 1 :=
  priority W field fallback (List.ofFn id)

theorem lookupBitNet_eval (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) (x : Fin a → Bool) (t : Table n) (q : Fin (n+1)) (s : Symbol)
    (w : Fin n → Symbol) (h : W.Agrees x t q s w) :
    (lookupBitNet W field fallback).eval x 0 =
      ((firstRow t q s w).map (fun i => (field i).eval x 0)).getD fallback := by
  have selectBit (is : List (Fin n)) :
      (priority W field fallback is).eval x 0 =
      ((is.find? (keyMatch t q s w)).map (fun i => (field i).eval x 0)).getD fallback := by
    induction is with
    | nil => simp [priority]
    | cons i is ih =>
      simp only [priority, eval_mux, rowMatchNet_eval W x t q s w h, List.find?_cons]
      cases hk : keyMatch t q s w i <;> simp [ih]
  exact selectBit (List.ofFn id)

/-- Bound for each of the primitive input tests. -/
structure LookupSignals.Bounded (W : LookupSignals n a) (C : ℕ) : Prop where
  row : ∀ i, (W.rowActive i).net.count ≤ C
  state : ∀ i, (W.stateEq i).net.count ≤ C
  input : ∀ i, (W.inputEq i).net.count ≤ C
  tape : ∀ j, (W.tapeActive j).net.count ≤ C
  work : ∀ i j, (W.workEq i j).net.count ≤ C

def rowMatchBudget (n C : ℕ) := 3 * C + 4 + n * (2 * C + 6)

theorem rowMatchNet_count (W : LookupSignals n a) {C : ℕ} (h : W.Bounded C) (i : Fin n) :
    (rowMatchNet W i).net.count ≤ rowMatchBudget n C := by
  have h₁ := all_count (List.ofFn fun j => (W.tapeActive j).bnot.bor (W.workEq i j))
    (c := 2 * C + 5) (by
      intro c hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      simp only [count_bor, count_bnot]
      have := h.tape j
      have := h.work i j
      omega)
  simp only [List.length_ofFn, Nat.add_assoc, Nat.reduceAdd] at h₁
  simp only [rowMatchNet, count_band, rowMatchBudget]
  have := h.row i
  have := h.state i
  have := h.input i
  omega

def lookupBitBudget (n C F : ℕ) := 1 + n * (2 * rowMatchBudget n C + F + 7)

/-- Every requested field has polynomial gate count in the table width and signal costs. -/
theorem lookupBitNet_count (W : LookupSignals n a) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) {C F : ℕ} (h : W.Bounded C) (hf : ∀ i, (field i).net.count ≤ F) :
    (lookupBitNet W field fallback).net.count ≤ lookupBitBudget n C F := by
  have aux (is : List (Fin n)) :
      (priority W field fallback is).net.count ≤ 1 + is.length * (2 * rowMatchBudget n C + F + 7) := by
    induction is with
    | nil => simp [priority]
    | cons i is ih =>
      simp only [priority, count_mux, List.length_cons, Nat.add_mul, one_mul]
      have := rowMatchNet_count W h i
      have := hf i
      omega
  simpa [lookupBitNet, lookupBitBudget] using aux (List.ofFn id)

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
section
/-! # One-hot tests for the table key and action fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram
open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

variable {n a : ℕ}

/-- The branch index selects one of the two padded moves stored in the row. -/
structure ActionSignals (n a : ℕ) where
  kind : Fin n → Fin 3 → BooleanNetwork a 1
  out : Fin n → Output → BooleanNetwork a 1
  state : Fin n → Bool → Fin (n+1) → BooleanNetwork a 1
  inputMove : Fin n → Bool → Direction → BooleanNetwork a 1
  workWrite : Fin n → Bool → Fin n → Symbol → BooleanNetwork a 1
  workMove : Fin n → Bool → Fin n → Direction → BooleanNetwork a 1

structure ActionSignals.Agrees (A : ActionSignals n a) (x : Fin a → Bool) (t : Table n) : Prop where
  kind : ∀ i d, (A.kind i d).eval x 0 = decide ((t.row i).kind = d)
  out : ∀ i o, (A.out i o).eval x 0 = decide ((t.row i).out = o)
  state : ∀ i p q, (A.state i p q).eval x 0 = decide (((t.row i).next p).state = q)
  inputMove : ∀ i p d, (A.inputMove i p d).eval x 0 = decide (((t.row i).next p).inputMove = d)
  workWrite : ∀ i p j s, (A.workWrite i p j s).eval x 0 = decide ((((t.row i).next p).work j).1 = s)
  workMove : ∀ i p j d, (A.workMove i p j d).eval x 0 = decide ((((t.row i).next p).work j).2 = d)

structure ActionSignals.Bounded (A : ActionSignals n a) (C : ℕ) : Prop where
  kind : ∀ i d, (A.kind i d).net.count ≤ C
  out : ∀ i o, (A.out i o).net.count ≤ C
  state : ∀ i p q, (A.state i p q).net.count ≤ C
  inputMove : ∀ i p d, (A.inputMove i p d).net.count ≤ C
  workWrite : ∀ i p j s, (A.workWrite i p j s).net.count ≤ C
  workMove : ∀ i p j d, (A.workMove i p j d).net.count ≤ C

/-- Compare two one-hot words by testing for a common asserted letter. -/
def oneHotEqNet {α : Type*} (letters : List α) (u v : α → BooleanNetwork a 1) : BooleanNetwork a 1 :=
  any (letters.map fun i => (u i).band (v i))

theorem oneHotEqNet_eval {α : Type*} [DecidableEq α] (letters : List α)
    (u v : α → BooleanNetwork a 1) (x : Fin a → Bool) (p q : α) (hp : p ∈ letters)
    (hu : ∀ i, (u i).eval x 0 = decide (p = i)) (hv : ∀ i, (v i).eval x 0 = decide (q = i)) :
    (oneHotEqNet letters u v).eval x 0 = decide (p = q) := by
  apply Bool.eq_iff_iff.mpr
  rw [oneHotEqNet, any_eval, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp only [eval_band, hu, hv, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.trans h.2.symm
  · rintro rfl
    exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [hu, hv]⟩

theorem oneHotEqNet_count {α : Type*} (letters : List α) (u v : α → BooleanNetwork a 1)
    {C : ℕ} (hu : ∀ i, (u i).net.count ≤ C) (hv : ∀ i, (v i).net.count ≤ C) :
    (oneHotEqNet letters u v).net.count ≤ letters.length * (2 * C + 5) + 1 := by
  have h := any_count (letters.map (fun i => (u i).band (v i))) (c := 2 * C + 1) (by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp only [count_band]
    have := hu i
    have := hv i
    omega)
  simpa [oneHotEqNet, Nat.add_assoc] using h

/-- One-hot key tests supplied by the table encoding and the tape-window frame. -/
structure KeyInputs (n a : ℕ) where
  rowActive : Fin n → BooleanNetwork a 1
  tapeActive : Fin n → BooleanNetwork a 1
  rowState : Fin n → Fin (n+1) → BooleanNetwork a 1
  configState : Fin (n+1) → BooleanNetwork a 1
  rowInput : Fin n → Symbol → BooleanNetwork a 1
  inputHead : Symbol → BooleanNetwork a 1
  rowRead : Fin n → Fin n → Symbol → BooleanNetwork a 1
  workHead : Fin n → Symbol → BooleanNetwork a 1

private def symbolLetters : List Symbol := [.blank,.zero,.one]

private theorem mem_symbolLetters (s : Symbol) : s ∈ symbolLetters := by cases s <;> simp [symbolLetters]

def keySignalsOfOneHot (F : KeyInputs n a) : LookupSignals n a where
  rowActive := F.rowActive
  tapeActive := F.tapeActive
  stateEq i := oneHotEqNet (List.ofFn id) (F.rowState i) F.configState
  inputEq i := oneHotEqNet symbolLetters (F.rowInput i) F.inputHead
  workEq i j := oneHotEqNet symbolLetters (F.rowRead i j) (F.workHead j)

structure KeyInputs.Agrees (F : KeyInputs n a) (x : Fin a → Bool) (t : Table n)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol) : Prop where
  row : ∀ i, (F.rowActive i).eval x 0 = decide (i.val < t.rows.val)
  tape : ∀ j, (F.tapeActive j).eval x 0 = decide (j.val < t.tapes.val)
  rowState : ∀ i p, (F.rowState i p).eval x 0 = decide ((t.row i).state = p)
  configState : ∀ p, (F.configState p).eval x 0 = decide (q = p)
  rowInput : ∀ i c, (F.rowInput i c).eval x 0 = decide ((t.row i).input = c)
  inputHead : ∀ c, (F.inputHead c).eval x 0 = decide (s = c)
  rowRead : ∀ i j c, (F.rowRead i j c).eval x 0 = decide ((t.row i).reads j = c)
  workHead : ∀ j c, (F.workHead j c).eval x 0 = decide (w j = c)

theorem KeyInputs.Agrees.keySignals {F : KeyInputs n a} {x t q s w} (h : F.Agrees x t q s w) :
    (keySignalsOfOneHot F).Agrees x t q s w where
  row := h.row
  tape := h.tape
  state i := oneHotEqNet_eval _ _ _ _ _ _ (List.mem_ofFn.mpr ⟨_,rfl⟩) (h.rowState i) h.configState
  input i := oneHotEqNet_eval _ _ _ _ _ _ (mem_symbolLetters _) (h.rowInput i) h.inputHead
  work i j := oneHotEqNet_eval _ _ _ _ _ _ (mem_symbolLetters _) (h.rowRead i j) (h.workHead j)

structure KeyInputs.Bounded (F : KeyInputs n a) (C : ℕ) : Prop where
  row : ∀ i, (F.rowActive i).net.count ≤ C
  tape : ∀ j, (F.tapeActive j).net.count ≤ C
  rowState : ∀ i p, (F.rowState i p).net.count ≤ C
  configState : ∀ p, (F.configState p).net.count ≤ C
  rowInput : ∀ i c, (F.rowInput i c).net.count ≤ C
  inputHead : ∀ c, (F.inputHead c).net.count ≤ C
  rowRead : ∀ i j c, (F.rowRead i j c).net.count ≤ C
  workHead : ∀ j c, (F.workHead j c).net.count ≤ C

theorem KeyInputs.Bounded.keySignals {F : KeyInputs n a} {C : ℕ} (h : F.Bounded C) :
    (keySignalsOfOneHot F).Bounded ((n+3) * (2*C+5) + 1) := by
  have hC : C ≤ (n+3) * (2*C+5) + 1 := by nlinarith
  refine ⟨fun i => (h.row i).trans hC, ?_, ?_, fun j => (h.tape j).trans hC, ?_⟩
  · intro i
    have hh := oneHotEqNet_count (List.ofFn id) _ _ (h.rowState i) h.configState
    rw [List.length_ofFn] at hh
    exact hh.trans (by nlinarith)
  · exact fun i => (oneHotEqNet_count symbolLetters _ _ (h.rowInput i) h.inputHead).trans
      (show 3*(2*C+5)+1 ≤ _ by nlinarith)
  · exact fun i j => (oneHotEqNet_count symbolLetters _ _ (h.rowRead i j) (h.workHead j)).trans
      (show 3*(2*C+5)+1 ≤ _ by nlinarith)

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BooleanChoice.SignedBooleanVerifier
section
/-! # Signed polynomial-size verifier circuits for the universal witness

The first output marks a positive contribution, and the second a negative
one. Guess bits can include uniquely checked auxiliary certificates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace BooleanChoice
open ExactQuantumFactoring Filter

def pathCoefficient {n h : ℕ} (c : BooleanNetwork (n+h) 2) (x : Fin n → Bool) : ℤ :=
  ∑ g : Fin h → Bool,
    ((if c.eval (Fin.append x g) 0 then (1:ℤ) else 0) -
      (if c.eval (Fin.append x g) 1 then 1 else 0))

/-- A circuit family of polynomial arity and size whose signed counts are the
coefficients of the universal witness. -/
def PolynomialSignedVerifier : Prop :=
  ∃ C b : ℕ, 0 < C ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (h : ℕ) (c : BooleanNetwork (n+h) 2),
      n + h + c.net.count + 1 ≤ C * n^b ∧ ∀ x, pathCoefficient c x = signedWitness x

end BooleanChoice

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedFrame.SignedFrameUnroll
section
/-! # Unrolling signed-verifier circuits on shrinking frames

A circuit of radius `r+1` takes the immutable bits, one chronological guess,
and the current frame, and emits the frame of radius `r`. Register selection
carries all immutable bits and future guesses at zero gate cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedFrame
open ExactQuantumFactoring
open scoped BigOperators

variable {I W O : ℕ} (F : ℕ → ℕ)

/-- Evaluation of the ticks in decreasing radius and increasing guess position. -/
def run (tick : (r : ℕ) → (Fin I → Bool) → Bool → (Fin (F (r+1)) → Bool) → (Fin (F r) → Bool))
    (imm : Fin I → Bool) :
    (t : ℕ) → (Fin t → Bool) → (Fin (F t) → Bool) → Fin (F 0) → Bool
  | 0, _, frame => frame
  | t+1, bits, frame => run tick imm t (Fin.tail bits) (tick t imm (bits 0) frame)

variable (step : ∀ r, BooleanNetwork ((I+1) + F (r+1)) (F r))

/-- Use external input wires directly for the immutable and guess registers.
The initial frame can itself be computed by an arbitrary circuit on those inputs. -/
def compile : (t : ℕ) → (Fin I → Fin W) → (Fin t → Fin W) →
    BooleanNetwork W (F t) → BooleanNetwork W (F 0)
  | 0, _, _, start => start
  | t+1, imm, bits, start =>
    let immutableBit := BooleanNetwork.select (Fin.append imm (fun _ : Fin 1 => bits 0))
    compile t imm (Fin.tail bits) ((immutableBit.pair start).comp (step t))

def tickEval (r : ℕ) (imm : Fin I → Bool) (bit : Bool) (frame : Fin (F (r+1)) → Bool) :
    Fin (F r) → Bool :=
  (step r).eval (Fin.append (Fin.append imm (fun _ : Fin 1 => bit)) frame)

theorem compile_eval (t : ℕ) (imm : Fin I → Fin W) (bits : Fin t → Fin W)
    (start : BooleanNetwork W (F t)) (x : Fin W → Bool) :
    (compile F step t imm bits start).eval x =
      run F (tickEval F step) (x ∘ imm) t (x ∘ bits) (start.eval x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [compile, ih, BooleanNetwork.eval_comp, BooleanNetwork.eval_pair, BooleanNetwork.eval_select]
    have hp : x ∘ Fin.append imm (fun _ : Fin 1 => bits 0) =
        Fin.append (x ∘ imm) (fun _ : Fin 1 => x (bits 0)) := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [hp]
    rfl

theorem compile_count (t : ℕ) (imm : Fin I → Fin W) (bits : Fin t → Fin W)
    (start : BooleanNetwork W (F t)) :
    (compile F step t imm bits start).net.count =
      start.net.count + ∑ r : Fin t, (step r.val).net.count := by
  induction t with
  | zero => simp [compile]
  | succ t ih =>
    rw [compile, ih, BooleanNetwork.count_comp, BooleanNetwork.count_pair, BooleanNetwork.count_select,
      Fin.sum_univ_castSucc]
    simp [Nat.add_assoc, Nat.add_comm]

/-- The complete verifier initializes on the immutable input, consumes its
guess bits, and reads out the last frame together with the immutable input. -/
def verifier (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O) :
    BooleanNetwork (I+t) O :=
  let imm := BooleanNetwork.select (Fin.castAdd t : Fin I → Fin (I+t))
  let c := compile F step t (Fin.castAdd t) (Fin.natAdd I) (imm.comp start)
  (imm.pair c).comp readout

theorem verifier_eval (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O)
    (imm : Fin I → Bool) (bits : Fin t → Bool) :
    (verifier F step t start readout).eval (Fin.append imm bits) =
      readout.eval (Fin.append imm (run F (tickEval F step) imm t bits (start.eval imm))) := by
  have hl : Fin.append imm bits ∘ Fin.castAdd t = imm := by funext i; simp
  have hr : Fin.append imm bits ∘ Fin.natAdd I = bits := by funext i; simp
  simp only [verifier, BooleanNetwork.eval_comp, BooleanNetwork.eval_pair, BooleanNetwork.eval_select,
    compile_eval, hl, hr]

theorem verifier_count (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O) :
    (verifier F step t start readout).net.count =
      start.net.count + (∑ r : Fin t, (step r.val).net.count) + readout.net.count := by
  simp [verifier, BooleanNetwork.count_comp, BooleanNetwork.count_pair, compile_count]

theorem verifier_count_le (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O)
    (B : ℕ) (hb : ∀ r < t, (step r).net.count ≤ B) :
    (verifier F step t start readout).net.count ≤ start.net.count + t*B + readout.net.count := by
  rw [verifier_count]
  have h : (∑ r : Fin t, (step r.val).net.count) ≤ ∑ _ : Fin t, B :=
    Finset.sum_le_sum fun i _ => hb i i.isLt
  exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using h) start.net.count) readout.net.count

end SignedFrame

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedFrame.SignedFrameVerifier
section
/-! # Splitting immutable certificate bits from chronological verifier guesses -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedFrame
open ExactQuantumFactoring BooleanChoice
open scoped BigOperators

variable {n h O : ℕ} (F : ℕ → ℕ) (step : ∀ r, BooleanNetwork ((n+h+1) + F (r+1)) (F r))

/-- Input bits consist of `n` public bits followed by one private witness. Its
first `h` bits form an immutable certificate and its last `t` bits drive the ticks. -/
def withCertificate (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) O) : BooleanNetwork (n+(h+t)) O :=
  (BooleanNetwork.select (Fin.cast (Nat.add_assoc n h t))).comp (verifier F step t start readout)

theorem withCertificate_eval (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) O) (x : Fin n → Bool) (cert : Fin h → Bool) (bits : Fin t → Bool) :
    (withCertificate F step t start readout).eval (Fin.append x (Fin.append cert bits)) =
      let imm := Fin.append x cert
      readout.eval (Fin.append imm (run F (tickEval F step) imm t bits (start.eval imm))) := by
  rw [withCertificate, BooleanNetwork.eval_comp, BooleanNetwork.eval_select, ← Fin.append_assoc]
  exact verifier_eval F step t start readout _ _

theorem withCertificate_count (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) O) :
    (withCertificate F step t start readout).net.count =
      start.net.count + (∑ r : Fin t, (step r.val).net.count) + readout.net.count := by
  simp [withCertificate, BooleanNetwork.count_comp, verifier_count]

/-- The signed path count separates the sum over certificates from the sum
over chronological choices, without imposing uniqueness on either. -/
theorem pathCoefficient_withCertificate (t : ℕ) (start : BooleanNetwork (n+h) (F t))
    (readout : BooleanNetwork (n+h+F 0) 2) (x : Fin n → Bool) :
    pathCoefficient (withCertificate F step t start readout) x =
      ∑ cert : Fin h → Bool, ∑ bits : Fin t → Bool,
        let imm := Fin.append x cert
        let output := readout.eval (Fin.append imm (run F (tickEval F step) imm t bits (start.eval imm)))
        ((if output 0 then (1:ℤ) else 0) - (if output 1 then 1 else 0)) := by
  unfold pathCoefficient
  rw [← (Fin.appendEquiv h t).sum_comp, Fintype.sum_prod_type]
  have he (y : (Fin h → Bool) × (Fin t → Bool)) :
      Fin.appendEquiv h t y = Fin.append y.1 y.2 := rfl
  simp only [he, withCertificate_eval]

end SignedFrame

end SpectralBooks
end LinearAlgebra
end OAI
end
