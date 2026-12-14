-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramCells
import OAI.Fused.B0014
import OAI.Fused.B0081x1

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramHot
section
/-! # One-hot Boolean guesses for the decoder

A guess consists of the table's scalar equality flags, the body-length flag
and the cursor rows. All unused scalar values must be false.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot

open ExactQuantumFactoring BooleanNetwork
open scoped Classical
variable {n : ℕ}

abbrev GuessNames (n : ℕ) := (Cell n × Fin (n+3)) ⊕ (Fin (n+1) ⊕ (Fin (slotsCount n+1) × Fin (n+1)))
def decodeGuessWidth (n : ℕ) := Fintype.card (GuessNames n)

def index (c : GuessNames n) : Fin (decodeGuessWidth n) := Fintype.equivFin _ c

def guessBit (n : ℕ) (c : GuessNames n) : BooleanNetwork (n + decodeGuessWidth n) 1 :=
  bit (Fin.natAdd n (index c))

@[simp] theorem guessBit_eval (c : GuessNames n) (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (guessBit n c).eval (Fin.append x g) 0 = g (index c) := Fin.append_right _ _ _

@[simp] theorem guessBit_count (c : GuessNames n) : (guessBit n c).net.count = 0 := rfl

def fieldBit (n : ℕ) (c : Cell n) (v : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  if hv : v < n+3 then guessBit n (.inl (c,⟨v,hv⟩)) else constant false

theorem fieldBit_count (n : ℕ) (c : Cell n) (v : ℕ) : (fieldBit n c v).net.count ≤ 1 := by
  by_cases h : v < n+3
  · rw [fieldBit,dite_eq_left h]
    simp
  · rw [fieldBit,dite_eq_right h]
    simp

private def valueOf (g : Basis (decodeGuessWidth n)) (c : Cell n) : ℕ :=
  if h : ∃ v : Fin (n+3), g (index (.inl (c,v))) = true then (Classical.choose h).val else 0

def tableOfBits {n : ℕ} (g : Basis (decodeGuessWidth n)) : Table n :=
  reconstruct n (valueOf g)

/-- Each coordinate is a legal scalar, and every bit of its one-hot row is
forced. The frame and cursor bits are checked separately. -/
def WellCoded {n : ℕ} (g : Basis (decodeGuessWidth n)) : Prop :=
  ∀ c : Cell n, ∃ a : Fin (n+3), a.val < c.arity ∧
    ∀ v : Fin (n+3), g (index (.inl (c,v))) = true ↔ v = a

private theorem valueOf_spec {g : Basis (decodeGuessWidth n)} (hg : WellCoded g) (c : Cell n) :
    valueOf g c < c.arity ∧ ∀ v : Fin (n+3), g (index (.inl (c,v))) = true ↔ v.val = valueOf g c := by
  obtain ⟨a,ha,he⟩ := hg c
  have hex : ∃ v : Fin (n+3), g (index (.inl (c,v))) = true := ⟨a,(he a).mpr rfl⟩
  have hval : valueOf g c = a.val := by
    rw [valueOf,dite_eq_left hex,(he _).mp (Classical.choose_spec hex)]
  simp only [hval]
  exact ⟨ha,fun v ↦ (he v).trans Fin.ext_iff⟩

theorem fieldBit_correct (c : Cell n) (v : ℕ) (x : Basis n) (g : Basis (decodeGuessWidth n))
    (h : WellCoded g) :
    (fieldBit n c v).eval (Fin.append x g) 0 = decide (c.value (tableOfBits g) = v) := by
  unfold tableOfBits
  rw [value_reconstruct _ (fun c ↦ (valueOf_spec h c).1)]
  apply Bool.eq_iff_iff.mpr
  by_cases hv : v < n+3
  · rw [fieldBit,dite_eq_left hv,guessBit_eval, decide_eq_true_eq]
    exact ((valueOf_spec h c).2 ⟨v,hv⟩).trans eq_comm
  · rw [fieldBit,dite_eq_right hv,eval_constant,decide_eq_true_eq]
    have hlt := ((valueOf_spec h c).1).trans_le c.arity_bound
    simp [show valueOf g c ≠ v by omega]

/-- Exactly one setting of the raw bits represents a given table, frame and cursor mask. -/
def encodeGuess (t : Table n) (f : Fin (n+1)) (m : Marks n) : Basis (decodeGuessWidth n) :=
  fun i ↦ match (Fintype.equivFin (GuessNames n)).symm i with
    | .inl (c,v) => decide (v.val = c.value t)
    | .inr (.inl v) => decide (v = f)
    | .inr (.inr (i,v)) => m i v

@[simp] theorem encodeGuess_table (t : Table n) (f : Fin (n+1)) (m : Marks n) (c : Cell n) (v : Fin (n+3)) :
    encodeGuess t f m (index (.inl (c,v))) = decide (v.val = c.value t) := by simp [encodeGuess,index]

@[simp] theorem encodeGuess_frame (t : Table n) (f v : Fin (n+1)) (m : Marks n) :
    encodeGuess t f m (index (.inr (.inl v))) = decide (v = f) := by simp [encodeGuess,index]

@[simp] theorem encodeGuess_mark (t : Table n) (f : Fin (n+1)) (m : Marks n) (i : Fin (slotsCount n + 1))
    (v : Fin (n+1)) : encodeGuess t f m (index (.inr (.inr (i,v)))) = m i v := by simp [encodeGuess,index]

theorem wellCoded_encodeGuess (t : Table n) (f : Fin (n+1)) (m : Marks n) : WellCoded (encodeGuess t f m) := by
  intro c
  refine ⟨⟨_, (c.value_lt t).trans_le c.arity_bound⟩, c.value_lt t, ?_⟩
  intro v
  simp [Fin.ext_iff]

@[simp] theorem tableOfBits_encodeGuess (t : Table n) (f : Fin (n+1)) (m : Marks n) :
    tableOfBits (encodeGuess t f m) = t := by
  rw [tableOfBits, ← reconstruct_value t]
  congr 1
  funext c
  let v : Fin (n+3) := ⟨c.value t, (c.value_lt t).trans_le c.arity_bound⟩
  have h := ((valueOf_spec (wellCoded_encodeGuess t f m) c).2 v).mp (by simp [v])
  simpa [v, reconstruct_value] using h.symm

def marksOfBits (g : Basis (decodeGuessWidth n)) : Marks n := fun i v ↦ g (index (.inr (.inr (i,v))))

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramHotLookup
section
/-! # Reading instruction fields for one transition

The typed cells are the same coordinates checked by the program parser. A raw
reader may be lifted along a wire projection when the simulation has a larger
input register.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot
open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork

variable {n a : ℕ}

/-- Each read tests whether the natural value of one table cell equals its argument. -/
abbrev CellReader (n a : ℕ) := Cell n → ℕ → BooleanNetwork a 1

def CellReader.Agrees (read : CellReader n a) (x : Fin a → Bool) (t : Table n) : Prop :=
  ∀ c v, (read c v).eval x 0 = decide (c.value t = v)

def CellReader.Bounded (read : CellReader n a) (C : ℕ) : Prop :=
  ∀ c v, (read c v).net.count ≤ C

theorem fieldBit_agrees (x : Basis n) (g : Basis (decodeGuessWidth n)) (h : WellCoded g) :
    CellReader.Agrees (fieldBit n) (Fin.append x g) (tableOfBits g) :=
  fun c v => fieldBit_correct c v x g h

theorem fieldBit_bounded (n : ℕ) : CellReader.Bounded (fieldBit n) 1 :=
  fieldBit_count n

/-- Read the checked table from selected input wires of a larger circuit. -/
noncomputable def packedReader (n : ℕ) (ρ : Fin (n + decodeGuessWidth n) → Fin a) : CellReader n a :=
  fun c v => (select ρ).comp (fieldBit n c v)

theorem packedReader_agrees (ρ : Fin (n + decodeGuessWidth n) → Fin a) (input : Basis a)
    (x : Basis n) (g : Basis (decodeGuessWidth n)) (hg : WellCoded g)
    (hρ : input ∘ ρ = Fin.append x g) :
    (packedReader n ρ).Agrees input (tableOfBits g) := by
  intro c v
  simpa only [packedReader, eval_comp, eval_select, hρ] using
    (show (fieldBit n c v).eval (Fin.append x g) 0 = _ from fieldBit_correct c v x g hg)

theorem packedReader_bounded (ρ : Fin (n + decodeGuessWidth n) → Fin a) :
    (packedReader n ρ).Bounded 1 := by
  intro c v
  simpa only [packedReader, count_comp, count_select, Nat.zero_add] using fieldBit_count n c v

/-- Read a row or tape only if its index is less than the stored count. -/
def activeBit (read : CellReader n a) (count : Cell n) (i : Fin n) : BooleanNetwork a 1 :=
  any (((List.ofFn (id : Fin (n+1) → Fin (n+1))).filter (fun k => decide (i.val < k.val))).map
    (fun k => read count k.val))

theorem activeBit_eval {read : CellReader n a} {x : Fin a → Bool} {t : Table n}
    (hread : read.Agrees x t) (count : Cell n) (hk : count.value t ≤ n) (i : Fin n) :
    (activeBit read count i).eval x 0 = decide (i.val < count.value t) := by
  apply Bool.eq_iff_iff.mpr
  rw [activeBit, any_eval, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    rw [hread] at he
    exact (of_decide_eq_true he) ▸ (of_decide_eq_true (List.mem_filter.mp hk).2)
  · intro hi
    let k : Fin (n+1) := ⟨count.value t, by omega⟩
    exact ⟨_, List.mem_map.mpr ⟨k, List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨k,rfl⟩, decide_eq_true hi⟩, rfl⟩, by rw [hread]; exact decide_eq_true rfl⟩

theorem activeBit_count {read : CellReader n a} {C : ℕ} (hread : read.Bounded C)
    (count : Cell n) (i : Fin n) : (activeBit read count i).net.count ≤ (n+1)*(C+4)+1 := by
  unfold activeBit
  refine (any_count _ (c := C) (fun p hp => ?_)).trans ?_
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact hread _ _
  · simp only [List.length_map]
    have h := List.length_filter_le (fun k : Fin (n+1) => decide (i.val < k.val)) (List.ofFn id)
    rw [List.length_ofFn] at h
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

def actionSignals (read : CellReader n a) : ActionSignals n a where
  kind i d := read (.row i .kind) d.val
  out i o := read (.row i .out) (outputCode o)
  state i b q := read (.row i (.move b .state)) q.val
  inputMove i b d := read (.row i (.move b .inputMove)) (directionCode d)
  workWrite i b j s := read (.row i (.move b (.write j))) (symbolCode s)
  workMove i b j d := read (.row i (.move b (.direction j))) (directionCode d)

private theorem symbolCode_inj : Function.Injective symbolCode := by
  intro s t h; cases s <;> cases t <;> simp_all [symbolCode]
private theorem directionCode_inj : Function.Injective directionCode := by
  intro s t h; cases s <;> cases t <;> simp_all [directionCode]
private theorem outputCode_inj : Function.Injective outputCode := by
  intro s t h; cases s <;> cases t <;> simp_all [outputCode]

theorem actionSignals_agrees {read : CellReader n a} {x : Fin a → Bool} {t : Table n}
    (h : read.Agrees x t) : (actionSignals read).Agrees x t := by
  unfold CellReader.Agrees at h
  constructor <;> intros <;> simp only [actionSignals, h, Cell.value, RowCell.value, MoveCell.value,
    Fin.val_inj, outputCode_inj.eq_iff, directionCode_inj.eq_iff, symbolCode_inj.eq_iff]

theorem actionSignals_bounded {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (actionSignals read).Bounded C := by
  constructor <;> intros <;> apply h

/-- Join table-cell reads with the current frame's state and head-symbol reads. -/
def keyInputs (read : CellReader n a) (state : Fin (n+1) → BooleanNetwork a 1)
    (inputHead : Symbol → BooleanNetwork a 1) (workHead : Fin n → Symbol → BooleanNetwork a 1) :
    KeyInputs n a where
  rowActive := activeBit read .rows
  tapeActive := activeBit read .tapes
  rowState i q := read (.row i .state) q.val
  configState := state
  rowInput i s := read (.row i .input) (symbolCode s)
  inputHead := inputHead
  rowRead i j s := read (.row i (.read j)) (symbolCode s)
  workHead := workHead

theorem keyInputs_agrees {read : CellReader n a} {x : Fin a → Bool} {t : Table n}
    (h : read.Agrees x t) {q : Fin (n+1)} {s : Symbol} {w : Fin n → Symbol}
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1)
    (hq : ∀ p, (state p).eval x 0 = decide (q = p))
    (hs : ∀ c, (inputHead c).eval x 0 = decide (s = c))
    (hw : ∀ j c, (workHead j c).eval x 0 = decide (w j = c)) :
    (keyInputs read state inputHead workHead).Agrees x t q s w := by
  refine ⟨activeBit_eval h .rows (Nat.le_of_lt_succ t.rows.isLt),
    activeBit_eval h .tapes (Nat.le_of_lt_succ t.tapes.isLt), ?_, hq, ?_, hs, ?_, hw⟩
  all_goals unfold CellReader.Agrees at h; intros; simp only [keyInputs, h, Cell.value, RowCell.value, Fin.val_inj, symbolCode_inj.eq_iff]

theorem keyInputs_bounded {read : CellReader n a} {C : ℕ} (h : read.Bounded C)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1)
    (hq : ∀ p, (state p).net.count ≤ C) (hs : ∀ c, (inputHead c).net.count ≤ C)
    (hw : ∀ j c, (workHead j c).net.count ≤ C) :
    (keyInputs read state inputHead workHead).Bounded ((n+1)*(C+4)+1) := by
  have hc : C ≤ (n+1)*(C+4)+1 := by nlinarith
  exact ⟨activeBit_count h .rows, activeBit_count h .tapes, fun _ _ => (h _ _).trans hc,
    fun p => (hq p).trans hc, fun _ _ => (h _ _).trans hc, fun c => (hs c).trans hc,
    fun _ _ _ => (h _ _).trans hc, fun j c => (hw j c).trans hc⟩

/-- A one-bit field of the first enabled row, compiled from the packed table
and the current frame's state and head selectors. -/
noncomputable def packedLookupBit (ρ : Fin (n + decodeGuessWidth n) → Fin a)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1) (field : Fin n → BooleanNetwork a 1)
    (fallback : Bool) : BooleanNetwork a 1 :=
  lookupBitNet (keySignalsOfOneHot (keyInputs (packedReader n ρ) state inputHead workHead)) field fallback

theorem packedLookupBit_eval (ρ : Fin (n + decodeGuessWidth n) → Fin a) (input : Basis a)
    (x : Basis n) (g : Basis (decodeGuessWidth n)) (hg : WellCoded g)
    (hρ : input ∘ ρ = Fin.append x g)
    (q : Fin (n+1)) (s : Symbol) (w : Fin n → Symbol)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1)
    (hq : ∀ p, (state p).eval input 0 = decide (q = p))
    (hs : ∀ c, (inputHead c).eval input 0 = decide (s = c))
    (hw : ∀ j c, (workHead j c).eval input 0 = decide (w j = c))
    (field : Fin n → BooleanNetwork a 1) (fallback : Bool) :
    (packedLookupBit ρ state inputHead workHead field fallback).eval input 0 =
      ((firstRow (tableOfBits g) q s w).map (fun i => (field i).eval input 0)).getD fallback :=
  lookupBitNet_eval _ field fallback input (tableOfBits g) q s w
    (keyInputs_agrees (packedReader_agrees ρ input x g hg hρ) state inputHead workHead hq hs hw).keySignals

theorem packedLookupBit_count (ρ : Fin (n + decodeGuessWidth n) → Fin a)
    (state : Fin (n+1) → BooleanNetwork a 1) (inputHead : Symbol → BooleanNetwork a 1)
    (workHead : Fin n → Symbol → BooleanNetwork a 1) {C F : ℕ} (hC : 1 ≤ C)
    (hq : ∀ p, (state p).net.count ≤ C) (hs : ∀ c, (inputHead c).net.count ≤ C)
    (hw : ∀ j c, (workHead j c).net.count ≤ C)
    (field : Fin n → BooleanNetwork a 1) (hf : ∀ i, (field i).net.count ≤ F) (fallback : Bool) :
    (packedLookupBit ρ state inputHead workHead field fallback).net.count ≤
      lookupBitBudget n ((n+3) * (2*((n+1)*(C+4)+1)+5)+1) F := by
  have hr : (packedReader n ρ).Bounded C := fun c v => (packedReader_bounded ρ c v).trans hC
  exact lookupBitNet_count _ field fallback (keyInputs_bounded hr state inputHead workHead hq hs hw).keySignals hf

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramOrder
section
/-! # From the physical coordinates to the parser slot order -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot
open SignedMachine

def MoveCell.active {n : ℕ} (tapes : Fin (n+1)) : MoveCell n → Bool
  | .state | .inputMove => true
  | .write i | .direction i => decide (i.val < tapes.val)

def RowCell.active {n : ℕ} (tapes : Fin (n+1)) (kind : Fin 3) : RowCell n → Bool
  | .state | .input | .kind => true
  | .read j => decide (j.val < tapes.val)
  | .out => decide (kind = 0)
  | .move b c => (if b then decide (kind = 2) else decide (kind ≠ 0)) && c.active tapes

def Cell.active {n : ℕ} (t : Table n) : Cell n → Bool
  | .tapes | .rows => true
  | .row i c => decide (i.val < t.rows.val) && c.active t.tapes (t.row i).kind

private def copies {α : Type*} {n : ℕ} (f : Fin n → List α) : List α := (List.ofFn f).flatten

def moves (n : ℕ) : List (MoveCell n) :=
  [.state,.inputMove] ++ copies fun i ↦ [.write i,.direction i]

def rowCells (n : ℕ) : List (RowCell n) :=
  [.state,.input] ++ (List.ofFn .read) ++ [.kind,.out] ++
    (moves n).map (.move false) ++ (moves n).map (.move true)

def cells (n : ℕ) : List (Cell n) :=
  [.tapes,.rows] ++ copies fun i ↦ (rowCells n).map (.row i)

private theorem len_copies {α : Type*} {n l : ℕ} {f : Fin n → List α} (h : ∀ i, (f i).length = l) :
    (copies f).length = n*l := by
  simp [copies,List.length_flatten,List.map_ofFn,Function.comp_def,h,List.ofFn_const]

@[simp] theorem moves_length (n : ℕ) : (moves n).length = 2+2*n := by
  rw [moves, List.length_append, len_copies (l := 2) (fun _ ↦ rfl)]
  simp [Nat.mul_comm]

@[simp] theorem rowCells_length (n : ℕ) : (rowCells n).length = 8+5*n := by
  simp [rowCells]
  omega

@[simp] theorem cells_length (n : ℕ) : (cells n).length = 2+n*(8+5*n) := by
  rw [cells, List.length_append,len_copies (l := 8+5*n) (fun _ ↦ by simp)]
  rfl

theorem mem_moves {n : ℕ} (c : MoveCell n) : c ∈ moves n := by
  cases c <;> simp [moves,copies,List.mem_flatten,List.mem_ofFn]

theorem mem_rowCells {n : ℕ} (c : RowCell n) : c ∈ rowCells n := by
  cases c with
  | move b c => cases b <;> simp [rowCells,mem_moves]
  | _ => simp [rowCells,List.mem_ofFn]

theorem mem_cells {n : ℕ} (c : Cell n) : c ∈ cells n := by
  cases c with
  | row i r =>
    simp only [cells,List.cons_append,List.nil_append,List.mem_cons, reduceCtorEq,false_or,copies, List.mem_flatten,List.mem_ofFn]
    exact ⟨_, ⟨i,rfl⟩,List.mem_map.mpr ⟨r,mem_rowCells r,rfl⟩⟩
  | _ => simp [cells]

theorem cells_card_le (n : ℕ) : Fintype.card (Cell n) ≤ 2+n*(8+5*n) := by
  classical
  have he : (cells n).toFinset = Finset.univ := Finset.ext (by simp [mem_cells])
  simpa [he] using (cells n).toFinset_card_le

theorem decodeGuessWidth_le (n : ℕ) : decodeGuessWidth n ≤
    (2+n*(8+5*n))*(n+3)+(n+1)+(slotsCount n+1)*(n+1) := by
  unfold decodeGuessWidth GuessNames
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h := Nat.mul_le_mul_right (n+3) (cells_card_le n)
  omega

private theorem map_copies {α β : Type*} {n : ℕ} (g : α → β) (f : Fin n → List α) :
    (copies f).map g = copies fun i ↦ (f i).map g := by
  simp [copies,List.map_flatten,List.map_ofFn,Function.comp_def]

private def selectValue (b : Bool) (x : ℕ) := if b then some x else none

private theorem mask_map {α : Type*} (b : Bool) (ls : List α) (on : α → Bool) (v : α → ℕ) :
    mask b (ls.map (fun c ↦ selectValue (on c) (v c))) =
      ls.map (fun c ↦ selectValue (b && on c) (v c)) := by
  cases b <;> simp [mask,selectValue]

private theorem move_slots {n : ℕ} (k : Fin (n+1)) (m : Move n) :
    m.fields k = (moves n).map (fun c ↦ selectValue (c.active k) (c.value m)) := by
  simp only [moves,List.map_append,List.map_cons,List.map_nil,map_copies,Move.fields,MoveCell.active,
    MoveCell.value,selectValue,ite_true]
  congr 1
  unfold blocks copies
  congr 2
  funext i
  by_cases h : i.val < k.val <;> simp [h,mask]

private theorem row_slots {n : ℕ} (k : Fin (n+1)) (r : Row n) :
    r.fields k = (rowCells n).map (fun c ↦ selectValue (c.active k r.kind) (c.value r)) := by
  have hread : blocks k (fun i ↦ [some (symbolCode (r.reads i))]) =
      List.ofFn (fun i : Fin n ↦ selectValue (decide (i.val < k.val)) (symbolCode (r.reads i))) := by
    unfold blocks
    have h (i : Fin n) : mask (decide (i.val < k.val)) [some (symbolCode (r.reads i))] =
        [selectValue (decide (i.val < k.val)) (symbolCode (r.reads i))] := by
      by_cases hi : i.val < k.val <;> simp [mask,selectValue,hi]
    simp_rw [h]
    have H := List.map_ofFn (f := fun i : Fin n ↦ selectValue (decide (i.val < k.val)) (symbolCode (r.reads i))) (g := fun v : Option ℕ ↦ [v])
    simp only [Function.comp_def] at H
    rw [← H]
    generalize List.ofFn _ = ls
    induction ls <;> simp [*]
  simp only [rowCells, Row.fields, hread,List.map_append,List.map_ofFn,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,RowCell.value,RowCell.active, Bool.false_eq_true, ite_false,ite_true,
    move_slots, mask_map]
  generalize r.kind = z
  fin_cases z <;> simp [selectValue,mask]

theorem body_slots {n : ℕ} (t : Table n) :
    t.bodyFields = (cells n).map (fun c ↦ selectValue (c.active t) (c.value t)) := by
  simp only [Table.bodyFields, cells,List.map_append, List.map_cons,List.map_nil,map_copies,List.map_map,
    Function.comp_def, Cell.value,Cell.active,blocks,row_slots,mask_map]
  rfl

theorem fits_iff {n : ℕ} (t : Table n) (f : Fin (n+1)) :
    t.Fits f ↔ ∀ c : Cell n, c.active t = true → c.value t ≤ n := by
  constructor
  · intro h c hc
    apply h
    rw [Table.fields,body_slots]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, mem_cells c, by simp [selectValue,hc]⟩)
  · intro h v hv
    rw [Table.fields,body_slots,List.mem_cons] at hv
    rcases hv with he | hm
    · exact Option.some.inj he ▸ Nat.le_of_lt_succ f.isLt
    · obtain ⟨c,_,hc⟩ := List.mem_map.mp hm
      by_cases ha : c.active t = true
      · have he : c.value t = v := by simpa [selectValue,ha] using hc
        exact he ▸ h c ha
      · simp [selectValue,ha] at hc

def cellAt (n : ℕ) (i : Fin (slotsCount n - 1)) : Cell n :=
  (cells n)[i.val]'(by rw [cells_length]; have := i.isLt; unfold slotsCount at this; omega)

def slotAt {n : ℕ} (t : Table n) (f : Fin (n+1)) (i : Fin (slotsCount n)) : Unary.Slot n :=
  if hi : i.val = 0 then some f else
    let c := cellAt n ⟨i.val-1,by have := i.isLt; omega⟩
    if c.active t then some (bounded n (c.value t)) else none

theorem slotAt_eq {n : ℕ} (t : Table n) (f : Fin (n+1)) (i : Fin (slotsCount n)) :
    slotAt t f i = t.slot f i := by
  unfold slotAt Table.slot
  split
  next hi =>
    have he : i = ⟨0,by simp [slotsCount]⟩ := Fin.ext hi
    subst i
    simp [Table.fields]
  next hi =>
    rcases i with ⟨j,hj⟩
    cases j with
    | zero => contradiction
    | succ j =>
      simp [Table.fields, body_slots, cellAt, selectValue]

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI
end
