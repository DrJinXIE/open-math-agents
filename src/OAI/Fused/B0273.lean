-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0264
import Mathlib.Algebra.BigOperators.Fin
import OAI.Fused.B0134
import OAI.Fused.B0098x0
import OAI.Fused.B0159x0
import OAI.Fused.B0161

-- SOURCE OAI.Computability.VPVNP.OracleTallyCircuit
section
/-!
# Boolean circuit checking row counts

The coefficient oracle of §8.1 counts the selected terminal and production events.
Each event flag may increment the counts of any fixed set of rows. At each stage this
circuit maintains one bit for every row and every count from zero through the number
of flags. Its final layer compares those bits with the supplied one-hot target table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleTally

open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Flag wires followed by the row and count coordinates of the one-hot table. -/
abbrev Input (Rows : Type*) (k : ℕ) := Fin k ⊕ Rows × Fin (k + 1)

variable {Rows : Type*} {k : ℕ}

/-- Number of selected flags that are set in this row. -/
def rowCount (selected : Rows → Fin k → Bool) (x : Fin k → Bool) (r : Rows) : ℕ :=
  ∑ i, if selected r i && x i then 1 else 0

/-- The target marks exactly the attained count in each row. -/
def RowCountsOK (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) : Prop :=
  ∀ r j, target r j = decide (rowCount selected x r = j.val)

theorem rowCount_le (selected : Rows → Fin k → Bool) (x : Fin k → Bool) (r : Rows) :
    rowCount selected x r ≤ k := by
  calc
    rowCount selected x r ≤ ∑ _ : Fin k, 1 := by
      unfold rowCount
      apply Finset.sum_le_sum
      intro i _
      split <;> decide
    _ = k := by simp

/-- An all-zero target row for a count greater than `k` is rejected as well. -/
theorem rowCountsOK_oneHot_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (wanted : Rows → ℕ) :
    RowCountsOK selected x (fun r j ↦ decide (wanted r = j.val)) ↔
      ∀ r, rowCount selected x r = wanted r := by
  constructor
  · intro h r
    let j : Fin (k+1) := ⟨rowCount selected x r, Nat.lt_succ_of_le (rowCount_le _ _ _)⟩
    have hj := h r j
    simpa [j, eq_comm] using hj
  · intro h r j
    rw [h]

private def prefixCount (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (r : Rows) (t : ℕ) : ℕ :=
  ∑ a ∈ Finset.range t, if h : a < k then
    (if selected r ⟨a,h⟩ && x ⟨a,h⟩ then 1 else 0) else 0

private theorem prefixCount_full (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (r : Rows) : prefixCount selected x r k = rowCount selected x r :=
  (Finset.sum_fin_eq_sum_range (fun i ↦ if selected r i && x i then 1 else 0)).symm

private def initialExpr : Input Rows k → Expr (Input Rows k)
  | .inl i => .input (.inl i)
  | .inr (_, j) => .const (decide (0 = j.val))

private def previousExpr (r : Rows) (j : Fin (k+1)) : Expr (Input Rows k) :=
  if j.val = 0 then .const false
  else .input (.inr (r, ⟨j.val - 1, by have := j.isLt; omega⟩))

private def layerExpr (selected : Rows → Fin k → Bool) (t : ℕ) :
    Input Rows k → Expr (Input Rows k)
  | .inl i => .input (.inl i)
  | .inr (r, j) =>
    if ht : t < k then
      if selected r ⟨t, ht⟩ then
        Expr.mux (.input (.inl ⟨t, ht⟩)) (previousExpr r j) (.input (.inr (r, j)))
      else .input (.inr (r, j))
    else .input (.inr (r, j))

variable [Fintype Rows]

private noncomputable def scan (selected : Rows → Fin k → Bool) (t : ℕ) :
    Frame (Input Rows k) (Input Rows k) :=
  ((Frame.initial id).step initialExpr).steps (layerExpr selected) t

private theorem scan_eval (selected : Rows → Fin k → Bool) (x : Input Rows k → Bool) (t : ℕ) :
    (∀ i, (scan selected t).eval x (.inl i) = x (.inl i)) ∧
    (∀ r j, (scan selected t).eval x (.inr (r,j)) =
      decide (prefixCount selected (x ∘ Sum.inl) r t = j.val)) := by
  induction t with
  | zero =>
    constructor <;> intros <;> simp [scan, initialExpr, Expr.eval, prefixCount]
  | succ t ih =>
    have hs : scan selected (t+1) = (scan selected t).step (layerExpr selected t) := rfl
    constructor
    · intro i
      simpa [hs, layerExpr, Expr.eval] using ih.1 i
    · intro r j
      rw [hs, Frame.step_eval]
      have hc : prefixCount selected (x ∘ Sum.inl) r (t+1) =
          prefixCount selected (x ∘ Sum.inl) r t +
          (if ht : t < k then (if selected r ⟨t,ht⟩ && x (.inl ⟨t,ht⟩) then 1 else 0)
            else 0) := Finset.sum_range_succ _ _
      rw [hc]
      by_cases ht : t < k
      · cases hr : selected r ⟨t, ht⟩ <;> cases hx : x (.inl ⟨t,ht⟩) <;>
          simp [layerExpr, ht, hr, hx, ih.1, ih.2, Expr.eval]
        by_cases hj : j.val = 0
        · simp [previousExpr, hj, Expr.eval]
        · simp only [previousExpr, ite_eq_right hj, Expr.eval, ih.2]
          apply Bool.eq_iff_iff.mpr
          simp
          omega
      · simp [layerExpr, ht, Expr.eval, ih.2]

/-- The completed table of attained counts, before checking the supplied target. -/
noncomputable def counters (selected : Rows → Fin k → Bool) :
    Frame (Input Rows k) (Rows × Fin (k+1)) :=
  (scan selected k).select Sum.inr

theorem counters_eval (selected : Rows → Fin k → Bool) (input : Input Rows k → Bool)
    (r : Rows) (j : Fin (k+1)) :
    (counters selected).eval input (r,j) = decide (rowCount selected (input ∘ Sum.inl) r = j.val) := by
  simp only [counters, Frame.select_eval, (scan_eval selected input k).2, prefixCount_full]

private def mismatch (a : Rows × Fin (k+1)) : Expr (Input Rows k ⊕ Input Rows k) :=
  let target := Expr.input (.inl (.inr a))
  let attained := Expr.input (.inr (.inr a))
  Expr.mux target (.not attained) attained

omit [Fintype Rows] in
private theorem mismatch_eval (v : Input Rows k ⊕ Input Rows k → Bool) (a : Rows × Fin (k+1)) :
    (mismatch a).eval v = true ↔ v (.inl (.inr a)) ≠ v (.inr (.inr a)) := by
  cases ht : v (.inl (.inr a)) <;> cases hc : v (.inr (.inr a)) <;>
    simp [mismatch, Expr.eval, ht, hc]

private noncomputable def outputExpr (_ : Unit) : Expr (Input Rows k ⊕ Input Rows k) :=
  .not (Expr.disjoin (Finset.univ.toList.map mismatch))

/-- Finished network over both the flag bits and the queried target table. -/
noncomputable def frame (selected : Rows → Fin k → Bool) : Frame (Input Rows k) Unit :=
  (scan selected k).withInput.step outputExpr

/-- The output rejects every differing entry, including extra marks in a target row. -/
theorem frame_eval_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) :
    (frame selected).eval (Sum.elim x (Function.uncurry target)) () = true ↔
      RowCountsOK selected x target := by
  simp only [frame, Frame.step_eval, outputExpr, Expr.eval, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  simp only [ne_eq, Expr.eval_disjoin_true,  List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    exists_exists_eq_and, mismatch_eval, not_exists, not_not, Frame.withInput_eval_inl,
    Frame.withInput_eval_inr, Sum.elim_inr]
  simp only [Prod.forall, (scan_eval selected _ k).2, prefixCount_full]
  rfl

/-- Deterministic transcript verifier for the row counts. -/
noncomputable def verifier (selected : Rows → Fin k → Bool) :=
  (frame selected).circuit ()

theorem verifier_eval_iff (selected : Rows → Fin k → Bool) (x : Fin k → Bool)
    (target : Rows → Fin (k+1) → Bool) :
    (verifier selected).eval (Sum.elim x (Function.uncurry target)) = true ↔
      RowCountsOK selected x target := by
  rw [verifier, Frame.circuit_eval, frame_eval_iff]

omit [Fintype Rows] in
private theorem layerExpr_size (selected : Rows → Fin k → Bool) (t : ℕ) (i : Input Rows k) :
    (layerExpr selected t i).size ≤ 8 := by
  rcases i with i | ⟨r,j⟩
  · change 1 ≤ 8
    decide
  · by_cases ht : t < k
    · cases hr : selected r ⟨t,ht⟩ <;> by_cases hj : j.val = 0 <;>
        simp [layerExpr, ht, hr, hj, Expr.mux, Expr.size, previousExpr]
    · simp [layerExpr, ht, Expr.size]

private theorem outputExpr_size (u : Unit) :
    (outputExpr (Rows := Rows) (k := k) u).size ≤ Fintype.card Rows * (k+1) * 10 + 2 := by
  have hs := Expr.size_disjoin_le (Finset.univ.toList.map (mismatch (Rows := Rows) (k := k))) 9
    (fun e he ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp he; rfl)
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hs
  exact Nat.add_le_add_right hs 1

/-- One constant-size local expression per live wire at every clock tick, followed by
one constant-size mismatch check per table entry and a disjunction. -/
theorem frame_size_le (selected : Rows → Fin k → Bool) :
    (frame selected).size ≤
      (k + Fintype.card Rows * (k+1)) + k * ((k + Fintype.card Rows * (k+1)) * 8) +
        (Fintype.card Rows * (k+1) * 10 + 2) := by
  let first : Frame (Input Rows k) (Input Rows k) := (Frame.initial id).step initialExpr
  have hi : first.size ≤ Fintype.card (Input Rows k) := by
    have h := Frame.step_size_le (Frame.initial id) (initialExpr (Rows := Rows) (k := k)) 1
      (by rintro (i | ⟨r,j⟩) <;> rfl)
    simpa [first] using h
  have hs := Frame.steps_size_le first (layerExpr selected) k 8 (fun t _ i ↦ layerExpr_size _ t i)
  have hf := Frame.step_size_le (scan selected k).withInput outputExpr
    (Fintype.card Rows * (k+1) * 10 + 2) outputExpr_size
  simp only [Frame.withInput_size, Fintype.card_unit, one_mul] at hf
  change (frame selected).size ≤ (first.steps (layerExpr selected) k).size + _ at hf
  simp only [Input, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hi hs
  omega

/-- Size bound in the AND/NOT gate model used by the transcript verifier. -/
theorem verifier_size_le (selected : Rows → Fin k → Bool) :
    (frame selected).circuitSize () ≤ 4 *
      ((k + Fintype.card Rows * (k+1)) + k * ((k + Fintype.card Rows * (k+1)) * 8) +
        (Fintype.card Rows * (k+1) * 10 + 2)) :=
  ((frame selected).circuitSize_le ()).trans (Nat.mul_le_mul_left _ (frame_size_le selected))

end OracleTally

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseOracleCircuit
section
/-!
# A polynomial-size Boolean checker for coefficient queries

The query contains the input word and a fixed-width binary exponent at each
label address. Guess bits select events. Static advice supplies the incidence
clauses and the terminal and label tags of each event. The circuit accepts
exactly those flags whose leaf and production tallies match the query.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar VerifierNetwork HardnessCNF
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)
open scoped Classical

variable {m D k L W : ℕ} {H : Type} [Fintype H]
/-- A paired input variable indexed by a word position and one of its two Boolean values. -/
abbrev Var (m : ℕ) := Fin m × Bool
/-- A terminal or binary production label for the grammar on the paired input variables through
degree `D`. -/
abbrev Label (m D : ℕ) (H : Type) := GrammarLabel (Var m) H D
/-- A tally row indexed by either a paired input variable or a grammar production label. -/
abbrev Row (m D : ℕ) (H : Type) := Var m ⊕ Label m D H
/-- The checker input addresses for the public word and packed label exponents, followed by a
separate address space for the guessed event flags. -/
abbrev Input (m L W k : ℕ) := Fin (m + L * W) ⊕ Fin k

/-- Public query layout, with the word first and little-endian label exponents next. -/
def query (x : Fin m → Bool) (z : Fin L → ℕ) (W : ℕ) : Fin (m + L * W) → Bool :=
  Fin.append x fun j ↦ let ij := finProdFinEquiv.symm j; (z ij.1).testBit ij.2.val

/-- Test whether the candidate event at a flag address carries the terminal or production tag
counted by the given row. -/
noncomputable def mask (M : ParseOracleMetadata (Var m) H D k) :
    Row m D H → Fin k → Bool
  | .inl v, i => decide (M.terminal i = some v)
  | .inr l, i => decide (M.label i = some l)

/-- The queried count at each terminal and production. -/
noncomputable def wanted (addr : Label m D H → Fin L) (x : Fin m → Bool)
    (z : Fin L → ℕ) : Row m D H → ℕ :=
  Sum.elim (pairedExponent x) (z ∘ addr)

private def targetExpr (addr : Label m D H → Fin L) (r : Row m D H) (j : Fin (k+1)) :
    Expr (Input m L W k) :=
  match r with
  | .inl (i, b) =>
    let x : Expr (Input m L W k) := .input (.inl (Fin.castAdd (L*W) i))
    let matchingBit := if b then x else .not x
    if j.val = 0 then .not matchingBit else if j.val = 1 then matchingBit else .const false
  | .inr l =>
    OracleBinaryTarget.expr (fun t : Fin W ↦ .inl (Fin.natAdd m (finProdFinEquiv (addr l, t)))) j.val

omit [Fintype H] in
private theorem target_eval (addr : Label m D H → Fin L) (x : Fin m → Bool) (z : Fin L → ℕ)
    (hz : ∀ l, z (addr l) < 2^W) (flags : Fin k → Bool) (r : Row m D H) (j : Fin (k+1)) :
    (targetExpr addr r j).eval (Sum.elim (query x z W) flags) = decide (wanted addr x z r = j.val) := by
  rcases r with ⟨i,b⟩ | l
  · cases b <;> cases hx : x i <;> by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;>
      simp [targetExpr, wanted, pairedExponent_apply, query, Expr.eval, hx, h₀, h₁] <;> omega
  · apply OracleBinaryTarget.expr_eval _ _ _ (hz l)
    intro i
    simp only [Sum.elim_inl, query, Fin.append_right, Equiv.symm_apply_apply]

private def initExpr (addr : Label m D H → Fin L) :
    OracleTally.Input (Row m D H) k → Expr (Input m L W k)
  | .inl i => .input (.inr i)
  | .inr (r,j) => targetExpr addr r j

private noncomputable def tallyInput (addr : Label m D H → Fin L) (W k : ℕ) :
    Frame (Input m L W k) (OracleTally.Input (Row m D H) k) :=
  (Frame.initial id).step (initExpr addr)

private noncomputable def tallyFrame (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) : Frame (Input m L W k) Unit :=
  (OracleTally.frame (mask M)).subst (tallyInput addr W k)

private def finish (M : ParseOracleMetadata (Var m) H D k) (_ : Unit) :
    Expr (Input m L W k ⊕ Unit) :=
  .and (.input (.inr ())) (OracleCNFExpr.formula (fun i ↦ .inl (.inr i)) M.clauses)

/-- The query evaluator is independent of all actual queried exponent and word values. -/
noncomputable def frame (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) : Frame (Input m L W k) Unit :=
  (tallyFrame M addr W).withInput.step (finish M)

omit [Fintype H] in
private theorem rowCount_mask (M : ParseOracleMetadata (Var m) H D k)
    (flags : Fin k → Bool) (r : Row m D H) :
    OracleTally.rowCount (mask M) flags r =
      Sum.elim (tallyFlags M.terminal flags) (tallyFlags M.label flags) r := by
  cases r <;> simp only [OracleTally.rowCount, mask, Sum.elim_inl, Sum.elim_inr,
    tallyFlags_apply, Finset.card_filter, Bool.and_eq_true, decide_eq_true_eq, and_comm]

theorem frame_eval_iff (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) (flags : Fin k → Bool) :
    (frame M addr W).eval (Sum.elim (query x z W) flags) () = true ↔
      M.Accepts (pairedExponent x) e flags := by
  let bits := Sum.elim (query x z W) flags
  have hi : (tallyInput addr W k).eval bits =
      Sum.elim flags (Function.uncurry fun r j ↦ decide (wanted addr x z r = j.val)) := by
    funext i
    cases i with
    | inl i => simp [tallyInput, initExpr, Expr.eval, bits]
    | inr ij =>
      have hi0 : (Frame.initial (id : Input m L W k → _)).eval bits = bits :=
        funext fun _ ↦ Frame.initial_eval ..
      rw [tallyInput, Frame.step_eval, hi0]
      exact target_eval addr x z hz flags ij.1 ij.2
  change (frame M addr W).eval bits () = true ↔ _
  rw [frame, Frame.step_eval]
  simp only [finish, Expr.eval, Bool.and_eq_true, Frame.withInput_eval_inr, OracleCNFExpr.formula_eval_iff]
  have hflags : (tallyFrame M addr W).withInput.eval bits ∘ (fun i : Fin k ↦ .inl (.inr i)) = flags := by
    funext i
    simp [bits]
  rw [hflags, tallyFrame, Frame.subst_eval, hi, OracleTally.frame_eval_iff,
    OracleTally.rowCountsOK_oneHot_iff]
  simp only [rowCount_mask, wanted, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, he, ParseOracleMetadata.Accepts, DFunLike.ext_iff]
  tauto

omit [Fintype H] in
private theorem init_size_le (addr : Label m D H → Fin L) (u : OracleTally.Input (Row m D H) k) :
    (initExpr (W := W) addr u).size ≤ W*3 + 3 := by
  rcases u with i | ⟨r,j⟩
  · change 1 ≤ _; omega
  · cases r with
    | inl v =>
      rcases v with ⟨i,b⟩
      cases b <;> by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;>
        simp [initExpr, targetExpr, h₀, h₁, Expr.size]
    | inr l => exact (OracleBinaryTarget.expr_size_le _ _).trans (by omega)

/-- The frame size is polynomial in the static flag count, row count, exponent
word width, and length of the incidence formula. -/
theorem frame_size_le (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) :
    let r := Fintype.card (Row m D H)
    (frame M addr W).size ≤
      ((k + r*(k+1))*(W*3+3) + (k + r*(k+1)) + k*((k+r*(k+1))*8) +
        (r*(k+1)*10+2) + (3*literalCount M.clauses + 3*M.clauses.length+4)) := by
  have hinit := Frame.step_size_le (Frame.initial (id : Input m L W k → _)) (initExpr addr)
    (W*3+3) (fun u ↦ init_size_le addr u)
  have hin : Fintype.card (OracleTally.Input (Row m D H) k) =
      k + Fintype.card (Row m D H)*(k+1) := by
    change Fintype.card (Fin k ⊕ Row m D H × Fin (k+1)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Frame.initial_size, zero_add, hin] at hinit
  change (tallyInput addr W k).size ≤ _ at hinit
  have hscan := OracleTally.frame_size_le (mask M)
  have hfinish := Frame.step_size_le (tallyFrame M addr W).withInput (finish M)
    (3*literalCount M.clauses+3*M.clauses.length+4) (by
      intro i
      have h := OracleCNFExpr.formula_size_le (W := Input m L W k ⊕ Unit) (fun j ↦ .inl (.inr j)) M.clauses
      change 1 + _ + 1 ≤ _
      omega)
  simp only [Frame.withInput_size, tallyFrame, Frame.subst_size,
    Fintype.card_unit, one_mul] at hfinish
  change (frame M addr W).size ≤ _ at hfinish
  omega

/-- The circuit size is polynomial in the static flag count, row count, exponent
word width, and length of the incidence formula. -/
theorem circuitSize_le (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) :
    let r := Fintype.card (Row m D H)
    (frame M addr W).circuitSize () ≤ 4 *
      ((k + r*(k+1))*(W*3+3) + (k + r*(k+1)) + k*((k+r*(k+1))*8) +
        (r*(k+1)*10+2) + (3*literalCount M.clauses + 3*M.clauses.length+4)) :=
  ((frame M addr W).circuitSize_le ()).trans (Nat.mul_le_mul_left _ (frame_size_le M addr W))

end ParseOracle

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseOracleRun
section
/-!
# Deterministic stack execution of the grammar coefficient query

One fixed bit-stack control enumerates event flags and evaluates the advised circuit
on the word and binary histogram coordinates. The output stack contains the full
integer coefficient in little-endian binary. The supplied advice depends on the
table dimensions, root and coordinate ordering, independently of the queried values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar UniversalCountStack RAMTape

variable {m D L W : ℕ} {H : Type} [Fintype H]
open scoped Classical

/-- The number of candidate event flags, one for each bounded event code on the paired
variables and grammar states. -/
abbrev Flags (m D : ℕ) (H : Type) [Fintype H] := Fintype.card (EventCode (Var m) H D)

/-- Circuit supplied as advice. Its ordered gate stream is independent of both
the input word and the queried monomial. -/
noncomputable def checker (d : Fin D) (h : H) (addr : Label m D H → Fin L) (W : ℕ) :=
  (frame (parseOracleMetadata (Var m) H D d h) addr W).circuit ()

theorem count_checker (d : Fin D) (h : H) (addr : Label m D H → Fin L)
    (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) :
    (∑ flags, ((checker d h addr W).eval (Sum.elim (query x z W) flags)).toNat) =
      ((labelQuery d h x).coeff e).toNat := by
  let M := parseOracleMetadata (Var m) H D d h
  rw [coeff_labelQuery_eq_flagCount, Int.toNat_natCast, Finset.card_filter]
  refine Finset.sum_congr rfl fun flags _ ↦ ?_
  have ok : (checker d h addr W).eval (Sum.elim (query x z W) flags) = true ↔
      M.Accepts (pairedExponent x) e flags := by
    rw [checker, VerifierNetwork.Frame.circuit_eval]
    exact frame_eval_iff M addr x z hz e he flags
  cases hb : (checker d h addr W).eval (Sum.elim (query x z W) flags) <;> simp [hb] at ok
  · simp only [M] at ok; simp [ok]
  · simp only [M] at ok; simp [ok]

/-- Space and per-candidate time hold along every intermediate machine step.
The accepting flags are counted once each, including when several have the
same histogram. -/
theorem coefficient_query_runs (d : Fin D) (h : H) (addr : Label m D H → Fin L)
    (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) :
    let c := checker d h addr W
    let k := Flags m D H
    let aux := scalarInputs c (query x z W)
    ∃ t ≤ 2^k * perChoice c,
      SpaceRun countCircuit.standalone (stackLimit c) t (some countCircuit.entry)
        (bank aux (digits k 0) (digits (k+1) 0) [] []) none
        (bank aux (digits k 0) (digits (k+1) ((labelQuery d h x).coeff e).toNat) [] []) := by
  simpa only [count_checker d h addr x z hz e he] using
    countCircuit_runs (checker d h addr W) (query x z W)

/-- The result bits represent the full integer, since the number of satisfying flag
words is at most two to the width of the enumeration. -/
theorem coefficient_query_value (d : Fin D) (h : H) (x : Fin m → Bool) (e : Label m D H →₀ ℕ) :
    (TapeWord.value (digits (Flags m D H+1) ((labelQuery d h x).coeff e).toNat) : ℤ) =
      (labelQuery d h x).coeff e := by
  classical
  rw [coeff_labelQuery_eq_flagCount, Int.toNat_natCast, value_digits, Nat.mod_eq_of_lt]
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin (Flags m D H) → Bool))
    ((parseOracleMetadata (Var m) H D d h).Accepts (pairedExponent x) e)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact h.trans_lt (by rw [pow_succ]; have := Nat.pow_pos (n := Flags m D H) (by decide : 0 < 2); omega)

end ParseOracle

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseOracleResources
section
/-!
# Resource bounds for the grammar coefficient checker

At length `n` the grammar of §8.1 has `n^(C+5)` states at each positive degree.
The bounds below are uniform over the root state and layer and over the placement
of grammar labels in the joint parameter list. The word and exponent values are
runtime inputs. They do not contribute to the advice length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar UniversalCountStack

/-- The `n^(C+5)` states available at each positive degree of the length-`n` parse grammar. -/
abbrev States (C n : ℕ) := Fin (n ^ (C + 5))

/-- Number of independently enumerated event flags, including invalid events that
the fixed incidence clauses force to zero. -/
def flagCount (C n : ℕ) : ℕ :=
  let S := n ^ (C + 5)
  n * n * S * (n * 2 + n * S * S)

theorem flags_eq_flagCount (C n : ℕ) : Flags n n (States C n) = flagCount C n := by
  simpa only [States, Var, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, flagCount] using
    EventCode.card (Var n) (States C n) n

/-- There is one tally row for each terminal variable and each grammar label. -/
def rowBound (C n : ℕ) : ℕ :=
  let S := n ^ (C + 5)
  n * 2 + (S * (n * 2) + n ^ 2 * S ^ 3)

theorem card_row_le (C n : ℕ) : Fintype.card (Row n n (States C n)) ≤ rowBound C n := by
  change Fintype.card (Var n ⊕ Label n n (States C n)) ≤ _
  rw [Fintype.card_sum]
  apply Nat.add_le_add
  · simp [Var]
  · simpa only [States, Var, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
      card_grammarLabel_le (Var n) (States C n) n

/-- Bound on the AND/NOT circuit gates for the queried exponent width. -/
def gateBound (C n W : ℕ) : ℕ :=
  let k := flagCount C n
  let r := rowBound C n
  let wires := k + r * (k+1)
  4 * (wires * (W*3+3) + wires + k*(wires*8) + (r*(k+1)*10+2) +
    (3*(k+k*(5*k+4)) + 3*(1+k*(k+4)) + 4))

/-- Length of the compiled gate stream, including its unary addresses. -/
def adviceBound (C n L W : ℕ) : ℕ :=
  let g := gateBound C n W
  (g+2) * (2*(g+(n+L*W)+flagCount C n+2)+3)

/-- Uniform instruction budget for one choice of the event flags. -/
def choiceBound (C n L W : ℕ) : ℕ :=
  let k := flagCount C n
  32 * (adviceBound C n L W + (gateBound C n W+2) + (n+L*W) + k + 1) + 8*k + 9

/-- Bounds the height of every stack throughout enumeration. -/
def stackBound (C n L W : ℕ) : ℕ :=
  (n+L*W) + adviceBound C n L W + (flagCount C n+1) + choiceBound C n L W

/-- A polynomial exponent bounding the time to enumerate all flags. -/
def timeExponent (C n L W : ℕ) : ℕ := flagCount C n + choiceBound C n L W

variable {C n L : ℕ} (d : Fin n) (h : States C n)
  (addr : Label n n (States C n) → Fin L) (W : ℕ)

theorem checker_frame_size_le :
    4 * (frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).size ≤
      gateBound C n W := by
  let M := parseOracleMetadata (Var n) (States C n) n d h
  apply (Nat.mul_le_mul_left 4 (frame_size_le M addr W)).trans
  have hl : HardnessCNF.literalCount M.clauses ≤
      flagCount C n + flagCount C n * (5 * flagCount C n + 4) := by
    rw [← flags_eq_flagCount]
    exact literalCount_incidenceCNF_le _ _ _ _
  have hc : M.clauses.length ≤ 1 + flagCount C n * (flagCount C n + 4) := by
    rw [← flags_eq_flagCount]
    exact length_incidenceCNF_le _ _ _ _
  dsimp only [gateBound]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  gcongr <;> exact card_row_le ..

theorem checker_gates_le :
    (frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).circuitSize () ≤
      gateBound C n W :=
  ((frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).circuitSize_le ()).trans
    (checker_frame_size_le d h addr W)

theorem checker_advice_le : (AdviceCircuit.encode (AdviceCircuit.compile (checker d h addr W))).length ≤
    adviceBound C n L W := by
  apply (AdviceCircuit.compile_size _).trans
  dsimp only [adviceBound]
  change (_+2) * (2*(_+(n+L*W)+Flags n n (States C n)+2)+3) ≤ _
  rw [flags_eq_flagCount]
  gcongr <;> exact checker_gates_le d h addr W

theorem checker_perChoice_le : perChoice (checker d h addr W) ≤ choiceBound C n L W := by
  dsimp only [perChoice, choiceBound]
  rw [AdviceCircuit.compile_length]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  have ha := checker_advice_le d h addr W
  have hg := checker_gates_le d h addr W
  omega

theorem checker_stackLimit_le : stackLimit (checker d h addr W) ≤ stackBound C n L W := by
  have ha := checker_advice_le d h addr W
  have hc := checker_perChoice_le d h addr W
  dsimp only [stackLimit, stackBound]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  omega

theorem checker_time_le :
    2^(Flags n n (States C n)) * perChoice (checker d h addr W) ≤ 2^(timeExponent C n L W) := by
  conv_rhs => rw [timeExponent, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (flags_eq_flagCount C n).le)
    ((checker_perChoice_le d h addr W).trans Nat.lt_two_pow_self.le)

/-- Run the actual checker on the joint query, with bounds independent of the
choice of layer, root state, address map, and queried values. -/
theorem coefficient_query_runs_bounded (x : Fin n → Bool) (z : Fin L → ℕ)
    (hz : ∀ l, z (addr l) < 2^W) (e : Label n n (States C n) →₀ ℕ)
    (he : ∀ l, z (addr l) = e l) :
    let c := checker d h addr W
    let k := Flags n n (States C n)
    let aux := scalarInputs c (query x z W)
    ∃ t ≤ 2^(timeExponent C n L W),
      SpaceRun countCircuit.standalone (stackBound C n L W) t (some countCircuit.entry)
        (bank aux (digits k 0) (digits (k+1) 0) [] []) none
        (bank aux (digits k 0) (digits (k+1) ((labelQuery d h x).coeff e).toNat) [] []) := by
  obtain ⟨t, ht, hr⟩ := coefficient_query_runs d h addr x z hz e he
  exact ⟨t, ht.trans (checker_time_le d h addr W), hr.mono_cap (checker_stackLimit_le d h addr W)⟩

theorem flagCount_polynomial (C : ℕ) : PolynomiallyBounded (flagCount C) := by
  let hn := PolynomiallyBounded.id
  let hS := hn.pow (C+5)
  exact ((hn.mul hn).mul hS).mul ((hn.mul (.const 2)).add ((hn.mul hS).mul hS))

theorem rowBound_polynomial (C : ℕ) : PolynomiallyBounded (rowBound C) := by
  let hn := PolynomiallyBounded.id
  let hS := hn.pow (C+5)
  let hV := hn.mul (.const 2)
  exact hV.add ((hS.mul hV).add ((hn.pow 2).mul (hS.pow 3)))

variable {width labels : ℕ → ℕ}

theorem gateBound_polynomial (C : ℕ) (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ gateBound C n (width n)) := by
  let hk := flagCount_polynomial C
  let hr := rowBound_polynomial C
  let cells := hr.mul (hk.add (.const 1))
  let wires := hk.add cells
  let hLit := hk.add (hk.mul (((PolynomiallyBounded.const 5).mul hk).add (.const 4)))
  let hLen := (PolynomiallyBounded.const 1).add (hk.mul (hk.add (.const 4)))
  let hCNF := (((PolynomiallyBounded.const 3).mul hLit).add
    ((PolynomiallyBounded.const 3).mul hLen)).add (.const 4)
  exact (PolynomiallyBounded.const 4).mul
    (((((wires.mul ((hW.mul (.const 3)).add (.const 3))).add wires).add
      (hk.mul (wires.mul (.const 8)))).add ((cells.mul (.const 10)).add (.const 2))).add hCNF)

theorem adviceBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ adviceBound C n (labels n) (width n)) := by
  let hg := gateBound_polynomial C hW
  let hu := PolynomiallyBounded.id.add (hL.mul hW)
  let total := ((hg.add hu).add (flagCount_polynomial C)).add (.const 2)
  exact (hg.add (.const 2)).mul (((PolynomiallyBounded.const 2).mul total).add (.const 3))

theorem choiceBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ choiceBound C n (labels n) (width n)) := by
  let hk := flagCount_polynomial C
  let hu := PolynomiallyBounded.id.add (hL.mul hW)
  let ha := adviceBound_polynomial C hL hW
  let hg := (gateBound_polynomial C hW).add (.const 2)
  exact (((PolynomiallyBounded.const 32).mul ((((ha.add hg).add hu).add hk).add (.const 1))).add
    ((PolynomiallyBounded.const 8).mul hk)).add (.const 9)

theorem stackBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ stackBound C n (labels n) (width n)) :=
  (((PolynomiallyBounded.id.add (hL.mul hW)).add (adviceBound_polynomial C hL hW)).add
    ((flagCount_polynomial C).add (.const 1))).add (choiceBound_polynomial C hL hW)

theorem timeExponent_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ timeExponent C n (labels n) (width n)) :=
  (flagCount_polynomial C).add (choiceBound_polynomial C hL hW)

end ParseOracle

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.JointScalarCore
section
/-!
# Gates and bit addresses of the joint scalar query

The input contains the sign selector, the unsigned equation address, and one
fixed-width exponent per formal coordinate. Witnesses for the parse, the
clocked computation, and the fixed motif comparison occupy separate banks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace JointScalar

open VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin Expr.eval_disjoin_true Expr.size_disjoin_le Expr.input)

/-- Evaluate two verifier frames on a shared input and expose both sets of outputs, indexed by
their disjoint union. -/
noncomputable def parallel {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : Frame X (A ⊕ B) :=
  let retained := (q.subst (Frame.initial (Sum.inl : X → X ⊕ A))).withInput.subst p.withInput
  retained.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)

@[simp] theorem parallel_eval {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) (x : X → Bool) (i : A ⊕ B) :
    (parallel p q).eval x i = Sum.elim (p.eval x) (q.eval x) i := by
  cases i with
  | inl i => simp [parallel]
  | inr i =>
    simp only [parallel, Frame.select_eval, Sum.elim_inr, Frame.subst_eval, Frame.withInput_eval_inr]
    congr 1
    funext j
    simp

@[simp] theorem parallel_size {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : (parallel p q).size = p.size + q.size := by simp [parallel]

/-- A linear-size conjunction checking that every specified bit is zero. -/
def allZero {X : Type*} {k : ℕ} (wire : Fin k → X) : Expr X :=
  .not (Expr.disjoin (List.ofFn fun j => .input (wire j)))

theorem allZero_eval {X : Type*} {k : ℕ} (wire : Fin k → X) (x : X → Bool) :
    (allZero wire).eval x = decide (∀ j, x (wire j) = false) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rw [allZero, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬(_ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, Expr.eval, not_exists, Bool.not_eq_true]

theorem allZero_size {X : Type*} {k : ℕ} (wire : Fin k → X) :
    (allZero wire).size ≤ 2*k + 2 := by
  have h := Expr.size_disjoin_le (List.ofFn fun j => Expr.input (wire j)) 1 (by
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

/-- Number of bits for the sign selector, equation address and fixed-width array of formal
exponents. -/
abbrev queryWidth (n high t W : ℕ) := 1 + ((n + high) + t * W)
/-- Combined width of the parse flags, clocked computation choices and motif coefficient
witness. -/
abbrev witnessWidth (flags clock motif : ℕ) := flags + (clock + motif)
/-- Input addresses of the signed coefficient checker, divided between the coefficient query
and its witness. -/
abbrev Input (n high t W flags clock motif : ℕ) :=
  Fin (queryWidth n high t W) ⊕ Fin (witnessWidth flags clock motif)

section

variable {n high t W flags clock motif : ℕ}

/-- First query wire, which selects the positive or negative part of the requested coefficient. -/
def polarity : Input n high t W flags clock motif := .inl 0

/-- Query wire carrying a specified little-endian bit of the joint equation address. -/
def rowWire (j : Fin (n + high)) : Input n high t W flags clock motif :=
  .inl ((j.castAdd (t*W)).natAdd 1)

/-- Query wire carrying bit `b` of the fixed-width exponent of formal label `j`. -/
def exponentWire (j : Fin t) (b : Fin W) : Input n high t W flags clock motif :=
  .inl (((finProdFinEquiv (j,b)).natAdd (n+high)).natAdd 1)

/-- Witness wire carrying one parse-event flag at the start of the witness array. -/
def flagWire (j : Fin flags) : Input n high t W flags clock motif := .inr (j.castAdd (clock+motif))
/-- Witness wire carrying one clocked machine choice after the parse-event flags. -/
def choiceWire (j : Fin clock) : Input n high t W flags clock motif := .inr ((j.castAdd motif).natAdd flags)
/-- Witness wire carrying one bit of the motif coefficient witness after the parse and
clocked-choice fields. -/
def motifWire (j : Fin motif) : Input n high t W flags clock motif := .inr ((j.natAdd clock).natAdd flags)

/-- Physical little-endian row and exponent words. The sign bit is the head. -/
def query (negative : Bool) (row : ℕ) (a : Fin t → ℕ) : Fin (queryWidth n high t W) → Bool :=
  Fin.append (fun _ : Fin 1 => negative)
    (Fin.append (fun j : Fin (n + high) => row.testBit j.val)
      (fun j : Fin (t*W) => (a (finProdFinEquiv.symm j).1).testBit (finProdFinEquiv.symm j).2.val))

/-- The physical witness bit string has the three banks in this order. -/
def witnesses (f : Fin flags → Bool) (u : Fin clock → Bool) (m : Fin motif → Bool) :
    Fin (witnessWidth flags clock motif) → Bool := Fin.append f (Fin.append u m)

/-- Supply the signed row and exponent query together with the parse, clock and motif witness
bits to the checker. -/
def assignment (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
    (u : Fin clock → Bool) (m : Fin motif → Bool) : Input n high t W flags clock motif → Bool :=
  Sum.elim (query negative row a) (witnesses f u m)

variable (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
  (u : Fin clock → Bool) (m : Fin motif → Bool)

@[simp] theorem assignment_polarity :
    assignment (n := n) (high := high) (W := W) negative row a f u m polarity = negative := rfl

@[simp] theorem assignment_rowWire (j : Fin (n+high)) :
    assignment (W := W) negative row a f u m (rowWire j) = row.testBit j.val := by
  simp [assignment, query, rowWire]

@[simp] theorem assignment_exponentWire (j : Fin t) (b : Fin W) :
    assignment (n := n) (high := high) negative row a f u m (exponentWire j b) = (a j).testBit b.val := by
  simp only [assignment, exponentWire, query, Sum.elim_inl, Fin.append_right, Equiv.symm_apply_apply]

@[simp] theorem assignment_flagWire (j : Fin flags) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (flagWire j) = f j := by
  simp [assignment, witnesses, flagWire]

@[simp] theorem assignment_choiceWire (j : Fin clock) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (choiceWire j) = u j := by
  simp [assignment, witnesses, choiceWire]

@[simp] theorem assignment_motifWire (j : Fin motif) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (motifWire j) = m j := by
  simp [assignment, witnesses, motifWire]

end

/-- Split a sum over joint witnesses into three independent sums in physical
bit order. This permits zero padding on every inactive bank without changing
the number of accepted witnesses. -/
theorem sum_witnesses {a b c : ℕ} (p : (Fin (witnessWidth a b c) → Bool) → ℕ) :
    (∑ w, p w) = ∑ f : Fin a → Bool, ∑ u : Fin b → Bool, ∑ m : Fin c → Bool, p (witnesses f u m) := by
  let join (a b : ℕ) : ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a+b) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm.trans (finSumFinEquiv.arrowCongr (Equiv.refl _))
  have h (a b : ℕ) (f : Fin a → Bool) (u : Fin b → Bool) : join a b (f,u) = Fin.append f u := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [join]
  rw [← (join a (b+c)).sum_comp p, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [← (join b c).sum_comp (fun w => p (join a (b+c) (f,w))), Fintype.sum_prod_type]
  simp only [h, witnesses]

end JointScalar

end VPVNP
end Computability
end OAI
end
