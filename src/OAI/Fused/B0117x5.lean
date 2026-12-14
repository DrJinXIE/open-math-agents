-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0117x4
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramLocal
import OAI.Fused.B0081x1
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameEncoding
import OAI.Fused.B0081x4
import OAI.Fused.B0081x5

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramDistinctCircuit
section
/-! # Boolean duplicate-key rejection for the signed verifier's program parser

Compare each active row with each other active row. Keys contain the state,
the input symbol, and the symbols read from the active work tapes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram

open ExactQuantumFactoring BooleanNetwork SignedMachine

variable {n a : ℕ}

private def distinctPair (R : Fin n → LookupSignals n a) (i j : Fin n) : BooleanNetwork a 1 :=
  if i = j then constant true else (((R j).rowActive j).band (rowMatchNet (R j) i)).bnot

def distinctNet (R : Fin n → LookupSignals n a) : BooleanNetwork a 1 :=
  Unary.andOver fun i => Unary.andOver fun j => distinctPair R i j

theorem distinctNet_correct (R : Fin n → LookupSignals n a) (t : Table n) (x : Basis a)
    (h : ∀ j, (R j).Agrees x t (t.row j).state (t.row j).input (t.row j).reads) :
    (distinctNet R).eval x 0 = true ↔ t.Distinct := by
  simp only [distinctNet, Unary.andOver_eval]
  have hp (i j : Fin n) : (distinctPair R i j).eval x 0 = true ↔
      (i.val < t.rows.val → j.val < t.rows.val → (t.row i).state = (t.row j).state →
        (t.row i).input = (t.row j).input →
        (∀ k : Fin n, k.val < t.tapes.val → (t.row i).reads k = (t.row j).reads k) → i = j) := by
    by_cases he : i = j
    · simp [distinctPair, he]
    · rw [distinctPair, ite_eq_right he, eval_bnot, eval_band, (h j).row, rowMatchNet_eval _ _ _ _ _ _ (h j)]
      simp only [keyMatch, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq, he,
        decide_eq_false_iff_not]
      tauto
  simp only [hp, Table.Distinct]

theorem distinctNet_count (R : Fin n → LookupSignals n a) (C : ℕ) (h : ∀ j, (R j).Bounded C) :
    (distinctNet R).net.count ≤ n*(n*(C+rowMatchBudget n C+3)+2)+1 := by
  apply (Unary.andOver_count _ (C := n*(C+rowMatchBudget n C+3)+1) ?_).trans
  · simp [Nat.add_assoc]
  · intro i
    apply (Unary.andOver_count _ (C := C+rowMatchBudget n C+2) ?_).trans
    · simp [Nat.add_assoc]
    · intro j
      by_cases he : i = j
      · rw [distinctPair, ite_eq_left he, count_constant]
        omega
      · rw [distinctPair, ite_eq_right he, count_bnot, count_band]
        have := rowMatchNet_count (R j) (h j) i
        have := (h j).row j
        omega

namespace Hot

open private symbolCode_inj from OAI.Fused.B0117x4

private def rowKey (read : CellReader n a) (j : Fin n) : KeyInputs n a :=
  keyInputs read (fun q => read (.row j .state) q.val)
    (fun s => read (.row j .input) (symbolCode s))
    (fun k s => read (.row j (.read k)) (symbolCode s))

/-- Read every candidate key directly from the guessed program coordinates. -/
def distinctRows (read : CellReader n a) : BooleanNetwork a 1 :=
  distinctNet (fun j => keySignalsOfOneHot (rowKey read j))

theorem distinctRows_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) : (distinctRows read).eval x 0 = true ↔ t.Distinct := by
  apply distinctNet_correct
  intro j
  apply KeyInputs.Agrees.keySignals
  apply keyInputs_agrees h
  all_goals intros; rw [h]; simp only [Cell.value, RowCell.value, Fin.val_inj, symbolCode_inj.eq_iff]

def distinctRowsBound (n C : ℕ) :=
  let K := (n+3)*(2*((n+1)*(C+4)+1)+5)+1
  n*(n*(K+rowMatchBudget n K+3)+2)+1

theorem distinctRows_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (distinctRows read).net.count ≤ distinctRowsBound n C := by
  apply distinctNet_count
  intro j
  apply KeyInputs.Bounded.keySignals
  apply keyInputs_bounded h <;> intros <;> apply h

end Hot
end SignedProgram

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramSlotCircuit
section
/-! # Unary field signals for the signed program decoder

Fixed slot numbers select a physical table coordinate or the frame-length
header. Gates check whether a field is enabled by the row, tape, and action
counts and read its one-hot value. Every circuit handles input lengths zero and one.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot

open SignedMachine ExactQuantumFactoring BooleanNetwork

variable {n a : ℕ}

private def moveEnabled (read : CellReader n a) : MoveCell n → BooleanNetwork a 1
  | .state | .inputMove => constant true
  | .write j | .direction j => activeBit read .tapes j

private def rowEnabled (read : CellReader n a) (i : Fin n) : RowCell n → BooleanNetwork a 1
  | .state | .input | .kind => constant true
  | .read j => activeBit read .tapes j
  | .out => read (.row i .kind) 0
  | .move b c => (if b then read (.row i .kind) 2 else (read (.row i .kind) 0).bnot).band
    (moveEnabled read c)

/-- Is this coordinate emitted by the unary serialization? -/
def activeNet (read : CellReader n a) : Cell n → BooleanNetwork a 1
  | .tapes | .rows => constant true
  | .row i c => (activeBit read .rows i).band (rowEnabled read i c)

theorem activeNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (c : Cell n) : (activeNet read c).eval x 0 = c.active t := by
  have hT := activeBit_eval h .tapes (Nat.le_of_lt_succ t.tapes.isLt)
  have hR := activeBit_eval h .rows (Nat.le_of_lt_succ t.rows.isLt)
  have hm (m : MoveCell n) : (moveEnabled read m).eval x 0 = m.active t.tapes := by
    cases m with
    | state | inputMove => exact eval_constant _ _ _
    | write j | direction j => exact hT j
  have hk (i : Fin n) (v : Fin 3) :
      (read (.row i .kind) v.val).eval x 0 = decide ((t.row i).kind = v) := by
    rw [h]
    simp only [Cell.value, RowCell.value, Fin.val_inj]
  have hr (i : Fin n) (r : RowCell n) : (rowEnabled read i r).eval x 0 = r.active t.tapes (t.row i).kind := by
    cases r with
    | state | input | kind => exact eval_constant _ _ _
    | read j => exact hT j
    | out => exact hk i 0
    | move b m =>
      cases b with
      | false =>
        change (((read (.row i .kind) 0).bnot).band _).eval x 0 =
          (decide ((t.row i).kind ≠ 0) && m.active t.tapes)
        have hk0 : (read (.row i .kind) 0).eval x 0 = decide ((t.row i).kind = 0) := hk i 0
        rw [eval_band, eval_bnot, hk0, hm]
        simp
      | true =>
        change ((read (.row i .kind) 2).band _).eval x 0 =
          (decide ((t.row i).kind = 2) && m.active t.tapes)
        have hk2 : (read (.row i .kind) 2).eval x 0 = decide ((t.row i).kind = 2) := hk i 2
        rw [eval_band, hk2, hm]
  cases c with
  | tapes | rows => exact eval_constant _ _ _
  | row i r => rw [activeNet, eval_band, hR, hr]; rfl

def activeBudget (n C : ℕ) := 2*((n+1)*(C+4)+1)+C+4

theorem activeNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) (c : Cell n) :
    (activeNet read c).net.count ≤ activeBudget n C := by
  let A := (n+1)*(C+4)+1
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hm (m : MoveCell n) : (moveEnabled read m).net.count ≤ A := by
    cases m with
    | state | inputMove => exact hA
    | _ => apply activeBit_count h
  have hr (i : Fin n) (r : RowCell n) : (rowEnabled read i r).net.count ≤ A+C+2 := by
    cases r with
    | state | input | kind => change 1 ≤ _; omega
    | read j => exact (activeBit_count h .tapes j).trans (by change A ≤ _; omega)
    | out => exact (h (.row i .kind) 0).trans (by omega)
    | move b m =>
      have h1 := hm m
      have h2 := h (.row i .kind) 0
      have h3 := h (.row i .kind) 2
      cases b with
      | false =>
        change (((read (.row i .kind) 0).bnot).band (moveEnabled read m)).net.count ≤ _
        rw [count_band, count_bnot]
        omega
      | true =>
        change ((read (.row i .kind) 2).band (moveEnabled read m)).net.count ≤ _
        rw [count_band]
        omega
  cases c with
  | rows | tapes => change 1 ≤ 2*A+C+4; omega
  | row i r =>
    have h1 : (activeBit read .rows i).net.count ≤ A := activeBit_count h _ _
    have h2 := hr i r
    rw [activeNet, count_band]
    change _ ≤ 2*A+C+4
    omega

/-- Out-of-range scalar cell values are clamped in the candidate table's slots.
A separate range test rejects these values on active cells. -/
private def boundedNet (read : CellReader n a) (c : Cell n) (r : Fin (n+1)) :=
  Unary.orOver fun u : Fin (n+3) =>
    if bounded n u.val = r then read c u.val else constant false

private theorem boundedNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (c : Cell n) (r : Fin (n+1)) :
    (boundedNet read c r).eval x 0 = true ↔ r = bounded n (c.value t) := by
  rw [boundedNet, Unary.orOver_eval]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : bounded n j.val = r
    · rw [ite_eq_left he, h, decide_eq_true_eq] at hj
      rw [hj, he]
    · simp only [ite_eq_right he, eval_constant, Bool.false_eq_true] at hj
  · rintro rfl
    let v : Fin (n+3) := ⟨_, (c.value_lt t).trans_le c.arity_bound⟩
    exact ⟨v, by rw [ite_eq_left (show bounded n v.val = _ from rfl), h]; simp [v]⟩

private theorem boundedNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C)
    (c : Cell n) (r : Fin (n+1)) : (boundedNet read c r).net.count ≤ (n+3)*(C+5)+1 := by
  apply (Unary.orOver_count _ (C := C+1) ?_).trans
  · simp [Nat.add_assoc]
  · intro u
    by_cases he : bounded n u.val = r
    · rw [ite_eq_left he]; exact (h _ _).trans (by omega)
    · rw [ite_eq_right he, count_constant]; omega

private def slotCell (read : CellReader n a) (c : Cell n) : Unary.Slot n → BooleanNetwork a 1
  | none => (activeNet read c).bnot
  | some r => (activeNet read c).band (boundedNet read c r)

/-- The one-hot field signals consumed by the cursor checker. -/
def slotNet (read : CellReader n a) (frame : Fin (n+1) → BooleanNetwork a 1)
    (i : Fin (slotsCount n)) (z : Unary.Slot n) : BooleanNetwork a 1 :=
  if h : i.val = 0 then z.elim (constant false) frame
  else slotCell read (cellAt n ⟨i.val-1, by have := i.isLt; omega⟩) z

theorem slotNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (frame : Fin (n+1) → BooleanNetwork a 1) (f : Fin (n+1))
    (hf : ∀ r, (frame r).eval x 0 = true ↔ r = f) (i : Fin (slotsCount n)) (z : Unary.Slot n) :
    (slotNet read frame i z).eval x 0 = true ↔ z = t.slot f i := by
  rw [← slotAt_eq]
  by_cases hi : i.val = 0
  · rw [slotNet, dite_eq_left hi, slotAt, dite_eq_left hi]
    cases z <;> simp [hf]
  · rw [slotNet, dite_eq_right hi, slotAt, dite_eq_right hi]
    let c := cellAt n ⟨i.val-1, by have := i.isLt; omega⟩
    change (slotCell read c z).eval x 0 = true ↔ z = if c.active t then _ else _
    cases z <;> cases ha : c.active t <;> simp [slotCell, activeNet_correct h, ha, boundedNet_correct h]
    rfl

def slotBudget (n C : ℕ) := activeBudget n C + (n+3)*(C+5)+C+3

theorem slotNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C)
    (frame : Fin (n+1) → BooleanNetwork a 1) (hf : ∀ j, (frame j).net.count ≤ C)
    (i : Fin (slotsCount n)) (z : Unary.Slot n) : (slotNet read frame i z).net.count ≤ slotBudget n C := by
  by_cases hi : i.val = 0
  · rw [slotNet,dite_eq_left hi]
    cases z with
    | none => change 1 ≤ _; unfold slotBudget; omega
    | some j => exact (hf j).trans (by unfold slotBudget; omega)
  · rw [slotNet,dite_eq_right hi]
    let c := cellAt n ⟨i.val-1,by have := i.isLt; omega⟩
    change (slotCell read c z).net.count ≤ _
    have ha := activeNet_count h c
    cases z with
    | none => rw [slotCell,count_bnot]; unfold slotBudget; omega
    | some r =>
      have hr := boundedNet_count h c r
      rw [slotCell,count_band]; unfold slotBudget; omega

/-- Every active field has a value at most the input length. There are exactly
two possible out-of-range codes below the common `n+3` bound. -/
def fitsNet (read : CellReader n a) : BooleanNetwork a 1 :=
  Unary.andOver fun c : Cell n =>
    ((activeNet read c).band ((read c (n+1)).bor (read c (n+2)))).bnot

theorem fitsNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) (f : Fin (n+1)) : (fitsNet read).eval x 0 = true ↔ t.Fits f := by
  rw [fitsNet, Unary.andOver_eval, fits_iff]
  apply forall_congr'
  intro c
  have hlt := (c.value_lt t).trans_le c.arity_bound
  rw [eval_bnot, eval_band, eval_bor, h, h, activeNet_correct h]
  cases ha : c.active t <;> simp
  omega

def fitsBudget (n C : ℕ) := (2+n*(8+5*n))*(activeBudget n C+2*C+7)+1

theorem fitsNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (fitsNet read).net.count ≤ fitsBudget n C := by
  apply (Unary.andOver_count _ (C := activeBudget n C+2*C+6) ?_).trans
  · unfold fitsBudget
    gcongr
    exact cells_card_le n
  · intro c
    simp only [count_bnot,count_band,count_bor]
    have := activeNet_count h c
    have := h c (n+1)
    have := h c (n+2)
    omega

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramOneHot
section
/-! # Checking and recovering the canonical one-hot decoder guess -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot
open ExactQuantumFactoring BooleanNetwork
open Unary
open private hot hot_eval hot_count from
  OAI.Fused.B0081x1
open scoped Classical
variable {n : ℕ}

def frameWire (n : ℕ) (j : Fin (n+1)) := guessBit n (.inr (.inl j))
def cursorWire (n : ℕ) (i : Fin (slotsCount n+1)) (j : Fin (n+1)) := guessBit n (.inr (.inr (i,j)))

def codeNet (n : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  andOver fun c : Cell n ↦ orOver fun z : Fin (n+3) ↦
    if z.val < c.arity then hot (fun v : Fin (n+3) ↦ guessBit n (.inl (c,v))) z else constant false

theorem codeNet_correct (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (codeNet n).eval (Fin.append x g) 0 = true ↔ WellCoded g := by
  rw [codeNet,andOver_eval]
  unfold WellCoded
  apply forall_congr'
  intro c
  rw [orOver_eval]
  apply exists_congr
  intro v
  by_cases hv : v.val < c.arity
  · simp [hv,hot_eval]
  · simp [hv]

theorem codeNet_count (n : ℕ) : (codeNet n).net.count ≤
    (2+n*(8+5*n))*((n+3)*((n+3)*2+5)+2)+1 := by
  apply (andOver_count _ (C := (n+3)*((n+3)*2+5)+1) ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (cells_card_le n)) _)
  intro c
  apply (orOver_count _ (C := (n+3)*2+1) ?_).trans (by simp)
  intro j
  by_cases hj : j.val < c.arity
  · rw [ite_eq_left hj]
    exact hot_count _ _ (C := 0) (fun _ ↦ le_rfl)
  · rw [ite_eq_right hj]
    simp

def FrameValid (g : Basis (decodeGuessWidth n)) : Prop :=
  ∃ f : Fin (n+1), ∀ j, g (index (.inr (.inl j))) = true ↔ j = f

def frameOfBits (g : Basis (decodeGuessWidth n)) : Fin (n+1) :=
  if h : FrameValid g then Classical.choose h else 0

theorem frameOfBits_spec {g : Basis (decodeGuessWidth n)} (h : FrameValid g) :
    ∀ j, g (index (.inr (.inl j))) = true ↔ j = frameOfBits g := by
  rw [frameOfBits,dite_eq_left h]
  exact Classical.choose_spec h

def frameCodeNet (n : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  orOver fun z : Fin (n+1) ↦ hot (frameWire n) z

theorem frameCodeNet_correct (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (frameCodeNet n).eval (Fin.append x g) 0 = true ↔ FrameValid g := by
  simp [frameCodeNet,FrameValid,orOver_eval,hot_eval,frameWire]

theorem frameCodeNet_count (n : ℕ) : (frameCodeNet n).net.count ≤ (n+1)*((n+1)*2+5)+1 := by
  exact (orOver_count _ (fun z ↦ hot_count (frameWire n) z (C := 0) (fun _ ↦ le_rfl))).trans
    (by simp)

def unpack (g : Basis (decodeGuessWidth n)) : DecodeWitness n :=
  (tableOfBits g, frameOfBits g, marksOfBits g)

theorem frameValid_encode (w : DecodeWitness n) : FrameValid (encodeGuess w.1 w.2.1 w.2.2) :=
  ⟨w.2.1, by simp⟩

theorem unpack_encode (w : DecodeWitness n) : unpack (encodeGuess w.1 w.2.1 w.2.2) = w := by
  rcases w with ⟨t,f,m⟩
  have hf := ((frameOfBits_spec (frameValid_encode (t,f,m))) f).mp (by simp)
  simp only [unpack,tableOfBits_encodeGuess,← hf,Prod.mk.injEq,true_and]
  exact funext₂ (encodeGuess_mark t f m)

theorem encode_unpack {g : Basis (decodeGuessWidth n)} (hc : WellCoded g) (hf : FrameValid g) :
    encodeGuess (tableOfBits g) (frameOfBits g) (marksOfBits g) = g := by
  funext i
  obtain ⟨(⟨c,v⟩ | (z | ⟨j,u⟩)),rfl⟩ := (Fintype.equivFin (GuessNames n)).surjective i
  · change encodeGuess _ _ _ (index (.inl (c,v))) = g (index (.inl (c,v)))
    have h := fieldBit_correct c v.val (fun _ ↦ false) g hc
    rw [fieldBit,dite_eq_left v.isLt,guessBit_eval] at h
    rw [encodeGuess_table]
    apply (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_eq, Bool.eq_iff_iff.mp h, decide_eq_true_eq]
    exact eq_comm
  · change encodeGuess _ _ _ (index (.inr (.inl z))) = _
    rw [encodeGuess_frame, Bool.eq_iff_iff, decide_eq_true_eq]
    exact (frameOfBits_spec hf z).symm
  · exact encodeGuess_mark _ _ _ _ _

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramZeroPadding
section
/-! # Checking unused one-hot cells -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot
open SignedMachine
open private blankMove blankRow from OAI.LinearAlgebra.SpectralBooks.SignedProgramPadding
open private reconstructRow reconstructRow_value from OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramCells
open private Move.normal Row.normal pad from OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramLocal

private theorem move_normal_val {n : ℕ} (k : Fin (n+1)) (m : Move n) (c : MoveCell n) :
    c.value (Move.normal m k) = if c.active k then c.value m else 0 := by
  cases c with
  | write i | direction i =>
    by_cases h : i.val < k.val <;> simp [Move.normal,pad,MoveCell.value,MoveCell.active,h,symbolCode,directionCode]
  | _ => rfl

private theorem move_blank_val {n : ℕ} (c : MoveCell n) : c.value (blankMove n) = 0 := by cases c <;> rfl

private theorem row_blank_val {n : ℕ} (c : RowCell n) : c.value (blankRow n) = 0 := by
  cases c with
  | move b c => exact move_blank_val _
  | _ => rfl

private theorem row_normal_val {n : ℕ} (k : Fin (n+1)) (r : Row n) (c : RowCell n) :
    c.value (Row.normal r k) = if c.active k r.kind then c.value r else 0 := by
  cases c with
  | state | input | kind => rfl
  | read i =>
    by_cases h : i.val < k.val <;> simp [Row.normal,pad,RowCell.value,RowCell.active,h,symbolCode]
  | out =>
    by_cases h : r.kind = 0 <;> simp [Row.normal,RowCell.value,RowCell.active,h,outputCode]
  | move b c =>
    simp only [Row.normal,RowCell.value,RowCell.active]
    generalize r.kind = tag
    fin_cases tag <;> cases b <;> simp [move_blank_val,move_normal_val]

theorem zeroPadding_iff {n : ℕ} (t : Table n) :
    (∀ c : Cell n, c.active t = false → c.value t = 0) ↔ t.Canonical := by
  rw [← localPadding_iff]
  constructor
  · intro hz i
    have hval (c : RowCell n) : c.value (t.row i) =
        c.value (if i.val < t.rows.val then Row.normal (t.row i) t.tapes else blankRow n) := by
      by_cases h : i.val < t.rows.val
      · rw [ite_eq_left h, row_normal_val]
        by_cases ha : c.active t.tapes (t.row i).kind = true
        · simp [ha]
        · simp only [ite_eq_right ha]
          exact hz (.row i c) (by simp [Cell.active,h,ha])
      · rw [ite_eq_right h, row_blank_val]
        exact hz (.row i c) (by simp [Cell.active,h])
    exact (reconstructRow_value (t.row i)).symm.trans
        ((congrArg (reconstructRow n) (funext hval)).trans (reconstructRow_value _))
  · intro h c hc
    cases c with
    | tapes | rows => contradiction
    | row i c =>
      change c.value (t.row i) = 0
      have he := h i
      by_cases hi : i.val < t.rows.val
      · have ha : c.active t.tapes (t.row i).kind = false := by simpa [Cell.active,hi] using hc
        rw [ite_eq_left hi] at he
        exact (congrArg (fun r ↦ c.value r) he).trans (by rw [row_normal_val]; simp [ha])
      · rw [ite_eq_right hi] at he
        rw [he, row_blank_val]

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramGuessWidth
section
/-! # A cubic bound for the packed decoder witness -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot

/-- Scalar equality flags, the body-length flag, and all cursor marks fit in cubic width. -/
theorem decodeGuessWidth_le_cubic (n : ℕ) : decodeGuessWidth n ≤ 100 * (n + 2) ^ 3 := by
  apply (decodeGuessWidth_le n).trans
  unfold slotsCount
  nlinarith only [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedVerifierAssembly
section
/-! # The full clock, final sign and parse check in the Boolean verifier -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine ExactQuantumFactoring

noncomputable section

abbrev frameWidth (n r : ℕ) := Fintype.card (FrameWire n r)

variable {n h : ℕ}

private def startCircuit (n h r : ℕ) : BooleanNetwork (n+h) (frameWidth n r) :=
  (BooleanNetwork.select (Fin.castAdd h : Fin n → Fin (n+h))).comp (initialFrameCircuit n r)

private theorem start_eval (r : ℕ) (x : Basis n) (g : Basis h) :
    (startCircuit n h r).eval (Fin.append x g) = (Frame.initial x).encodeBits := by
  rw [startCircuit, BooleanNetwork.eval_comp, BooleanNetwork.eval_select]
  have e : Fin.append x g ∘ Fin.castAdd h = x := by funext i; simp
  rw [e, initialFrameCircuit_eval]

private def readoutCircuit (accept : BooleanNetwork (n+h) 1) :
    BooleanNetwork ((n+h)+frameWidth n 0) 2 :=
  let left := BooleanNetwork.select (Fin.castAdd (frameWidth n 0) : Fin (n+h) → _)
  let sign (o : Output) := BooleanNetwork.bit
    (Fin.natAdd (n+h) (Fintype.equivFin (FrameWire n 0) (.inl (.inl o))))
  BooleanNetwork.vector ![(left.comp accept).band (sign .pos), (left.comp accept).band (sign .neg)]

private theorem readout_score (accept : BooleanNetwork (n+h) 1) (imm : Basis (n+h))
    (bits : Basis (frameWidth n 0)) :
    let out := (readoutCircuit accept).eval (Fin.append imm bits)
    ((if out 0 then (1 : ℤ) else 0) - (if out 1 then 1 else 0)) =
      if accept.eval imm 0 then
        (if bits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .pos))) then 1 else 0) -
        (if bits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .neg))) then 1 else 0)
      else 0 := by
  have e : Fin.append imm bits ∘ Fin.castAdd (frameWidth n 0) = imm := by funext i; simp
  cases ha : accept.eval imm 0 <;> simp [readoutCircuit, BooleanNetwork.eval_comp, e, ha]

private theorem frame_score (f : Frame n 0) :
    ((if f.encodeBits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .pos))) then (1 : ℤ) else 0) -
      (if f.encodeBits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .neg))) then 1 else 0)) =
      f.output.value := by
  cases he : f.control with
  | inl o => cases o <;> simp [Frame.encode, Frame.output, he, Output.value]
  | inr q => simp [Frame.encode, Frame.output, he, Output.value]

variable (step : (r : ℕ) → BooleanNetwork ((n+h+1)+frameWidth n (r+1)) (frameWidth n r))

private theorem unroll_encoded (imm : Basis (n+h)) (t : Table n)
    (hs : ∀ r b (f : Frame n (r+1)), f.bounded →
      SignedFrame.tickEval (frameWidth n) step r imm b f.encodeBits = (f.tick t b).encodeBits)
    (r : ℕ) (b : Basis r) (f : Frame n r) (hf : f.bounded) :
    SignedFrame.run (frameWidth n) (SignedFrame.tickEval _ step) imm r b f.encodeBits =
      (Frame.run t r b f).encodeBits := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [SignedFrame.run, hs _ _ f hf, Frame.run, ih _ _ (Frame.bounded_tick ..)]

/-- Compile the full clock and reject all inputs with an invalid parse certificate. -/
def fullVerifier (accept : BooleanNetwork (n+h) 1) : BooleanNetwork (n+(h+n^100)) 2 :=
  SignedFrame.withCertificate (frameWidth n) step (n^100)
    (startCircuit n h (n^100)) (readoutCircuit accept)

/-- Over the valid parse certificate the signed count is the original path sum.
All other certificates contribute zero through the final two output gates. -/
theorem fullVerifier_coefficient (accept : BooleanNetwork (n+h) 1)
    (table : Basis h → Table n)
    (sound : ∀ x g, accept.eval (Fin.append x g) 0 = true →
      ProgramCode.decode (List.ofFn x) = some (table g).program)
    (unique : ∀ (x : Basis n) (p : Program), ProgramCode.decode (List.ofFn x) = some p →
      ∃! g : Basis h, accept.eval (Fin.append x g) 0 = true)
    (tick : ∀ x g, accept.eval (Fin.append x g) 0 = true →
      ∀ r b (f : Frame n (r+1)), f.bounded →
      SignedFrame.tickEval (frameWidth n) step r (Fin.append x g) b f.encodeBits =
        (f.tick (table g) b).encodeBits) (x : Basis n) :
    BooleanChoice.pathCoefficient (fullVerifier step accept) x = signedWitness x := by
  classical
  rw [fullVerifier, SignedFrame.pathCoefficient_withCertificate]
  simp_rw [readout_score]
  cases hd : ProgramCode.decode (List.ofFn x) with
  | none =>
    have bad (g : Basis h) : accept.eval (Fin.append x g) 0 = false := by
      cases he : accept.eval (Fin.append x g) 0
      · rfl
      · exact by cases hd.symm.trans (sound x g he)
    simp [bad, signedWitness, hd]
  | some p =>
    obtain ⟨g, hg, hall⟩ := unique x p hd
    rw [Finset.sum_eq_single g]
    · simp only [hg, ↓reduceIte, start_eval, unroll_encoded step _ (table g) (tick x g hg)
        _ _ _ (Frame.bounded_initial x), frame_score, sum_run_eq_signedWitness _ _ (sound x g hg)]
    · intro g' _ hne
      have bad : accept.eval (Fin.append x g') 0 = false := by
        cases he : accept.eval (Fin.append x g') 0
        · rfl
        · exact (hne (hall g' he)).elim
      simp [bad]
    · simp

/-- Each compiled tick is used once. Parsing is tested at both signed output wires. -/
theorem fullVerifier_count (accept : BooleanNetwork (n+h) 1) :
    (fullVerifier step accept).net.count ≤ frameWidth n (n^100) +
      (∑ r : Fin (n^100), (step r.val).net.count) + 2*(accept.net.count+1) := by
  rw [fullVerifier, SignedFrame.withCertificate_count]
  have hstart : (startCircuit n h (n^100)).net.count ≤ frameWidth n (n^100) := by
    simpa [startCircuit, BooleanNetwork.count_comp] using initialFrameCircuit_count n (n^100)
  have hend : (readoutCircuit accept).net.count = 2*(accept.net.count+1) := by
    simp [readoutCircuit, BooleanNetwork.count_comp, Fin.sum_univ_two, two_mul]
  rw [hend]
  omega

end
end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedPackedStep
section
/-! # A signed-machine tick on the packed verifier registers

The immutable input and encoded program precede one branch bit and the old
tableau row. The circuit reads the table directly from this prefix and the
state and head symbols directly from the encoded row.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram

open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

abbrev packedStepWidth (n r : ℕ) :=
  ((n + Hot.decodeGuessWidth n) + 1) + Fintype.card (FrameWire n (r+1))

private def prefixWire (n r : ℕ) (i : Fin (n + Hot.decodeGuessWidth n)) : Fin (packedStepWidth n r) :=
  i.castSucc.castAdd _

def packedStepReader (n r : ℕ) : Hot.CellReader n (packedStepWidth n r) :=
  Hot.packedReader n (prefixWire n r)

def packedStepPrev (n r : ℕ) (w : FrameWire n (r+1)) : BooleanNetwork (packedStepWidth n r) 1 :=
  bit ((Fintype.equivFin _ w).natAdd ((n + Hot.decodeGuessWidth n) + 1))

def packedStepChoice (n r : ℕ) : BooleanNetwork (packedStepWidth n r) 1 :=
  bit ((Fin.natAdd (n + Hot.decodeGuessWidth n) (0 : Fin 1)).castAdd _)

def packedStepKey (n r : ℕ) : KeyInputs n (packedStepWidth n r) :=
  Hot.keyInputs (packedStepReader n r)
    (fun q => packedStepPrev n r (.inl (.inr q)))
    (fun s => packedStepPrev n r (.inr (none, Cell.center (r+1), s)))
    (fun j s => packedStepPrev n r (.inr (some j, Cell.center (r+1), s)))

/-- One complete tick with the immutable table, choice bit, and one-hot frame
in the layout used by the tableau unrolling circuit. -/
def packedStep (n r : ℕ) : BooleanNetwork (packedStepWidth n r) (Fintype.card (FrameWire n r)) :=
  frameStepNet (packedStepPrev n r) (keySignalsOfOneHot (packedStepKey n r))
    (Hot.actionSignals (packedStepReader n r)) (packedStepChoice n r)

/-- The packed tick computes the next row for every valid table encoding and
every frame whose live state belongs to the bounded state range. -/
theorem packedStep_eval {n r : ℕ} (x : Basis n) (g : Basis (Hot.decodeGuessWidth n))
    (b : Bool) (f : Frame n (r+1)) (hg : Hot.WellCoded g) (hf : f.bounded) :
    (packedStep n r).eval (Fin.append (Fin.append (Fin.append x g) (fun _ : Fin 1 => b)) f.encodeBits) =
      (f.tick (Hot.tableOfBits g) b).encodeBits := by
  let input := Fin.append (Fin.append (Fin.append x g) (fun _ : Fin 1 => b)) f.encodeBits
  have ht : (packedStepReader n r).Agrees input (Hot.tableOfBits g) := by
    apply Hot.packedReader_agrees _ _ x g hg
    funext i
    change input ((i.castAdd 1).castAdd _) = _
    simp [input]
  have hp (w : FrameWire n (r+1)) : (packedStepPrev n r w).eval input 0 = f.encode w := by
    simp [packedStepPrev, input]
  have hb : (packedStepChoice n r).eval input 0 = b := by
    simp [packedStepChoice, input]
  have hw : f.lookupAgrees (Hot.tableOfBits g) input (keySignalsOfOneHot (packedStepKey n r)) := by
    intro q hq
    have hqn : q ≤ n := by simpa [Frame.bounded, hq] using hf
    refine ⟨Nat.lt_succ_of_le hqn, ?_⟩
    apply KeyInputs.Agrees.keySignals
    apply Hot.keyInputs_agrees ht
    · intro p
      rw [hp]
      simp [Frame.encode, hq, Fin.ext_iff]
    · intro s
      exact hp _
    · intro j s
      exact hp _
  exact (frameStepNet_eval_encodeBits _ _ _ _ input _ f (Hot.actionSignals_agrees ht) hp hw).trans
    (congrArg (fun v => (f.tick (Hot.tableOfBits g) v).encodeBits) hb)

/-- Cost bound for the table lookup signals supplied to one tick. -/
def packedStepSignalBudget (n : ℕ) := (n+3)*(2*((n+1)*5+1)+5)+1

theorem packedStep_count_budget (n r : ℕ) :
    (packedStep n r).net.count ≤ Fintype.card (FrameWire n r) *
      frameTickBitBudget n (packedStepSignalBudget n) := by
  have hr : (packedStepReader n r).Bounded 1 := Hot.packedReader_bounded _
  have h1 : 1 ≤ packedStepSignalBudget n := Nat.le_add_left 1 _
  apply frameStepNet_count
  · intro w
    simp [packedStepPrev]
  · exact (Hot.keyInputs_bounded hr _ _ _
      (fun _ => by simp [packedStepPrev]) (fun _ => by simp [packedStepPrev])
      (fun _ _ => by simp [packedStepPrev])).keySignals
  · exact Hot.actionSignals_bounded (fun c v => (hr c v).trans h1)
  · simp [packedStepChoice]

end SignedProgram

end

end SpectralBooks
end LinearAlgebra
end OAI
end
