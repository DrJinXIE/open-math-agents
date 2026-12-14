-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0264
import OAI.Fused.B0006
import OAI.Fused.B0087
import OAI.Fused.B0135
import OAI.Fused.B0161
import OAI.Fused.B0021
import OAI.Fused.B0102x1
import OAI.Fused.B0022
import Mathlib.Data.Fin.Tuple.Sort

-- SOURCE OAI.Computability.BorderVNP.ParseBatchSortCompare
section
/-!
# Boolean comparators for the batched parse table

A record is compared by reading its bits most significant first. The code of
a tuple of fields is their concatenation in sort-key order. The first unequal
bit decides the order, including the tag and request-number tie breakers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Numeric value of a fixed-width binary record with most significant bit first. -/
def value : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | w + 1, x => (x 0).toNat * 2 ^ w + value (fun i => x i.succ)

/-- All fixed-width records fit in the corresponding range of natural numbers. -/
theorem value_lt {w : ℕ} (x : Fin w → Bool) : value x < 2 ^ w := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    have h := ih (fun i => x i.succ)
    cases hx : x 0 <;> simp only [value, hx, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, zero_add, pow_succ] <;> omega

/-- Numeric sorting retains all bits, including fields used to break equal-key ties. -/
theorem value_injective (w : ℕ) : Function.Injective (@value w) := by
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim ..
  | succ w ih =>
    intro x y h
    have hx := value_lt (fun i : Fin w => x i.succ)
    have hy := value_lt (fun i : Fin w => y i.succ)
    have hheads : x 0 = y 0 := by
      cases h₀ : x 0 <;> cases h₁ : y 0 <;> simp_all [value]
      omega
    have ht : (fun i : Fin w => x i.succ) = (fun i : Fin w => y i.succ) := by
      apply ih
      simpa only [value, hheads, Nat.add_right_inj] using h
    funext i
    exact Fin.cases hheads (fun j => congrFun ht j) i

private def sameBit {ι : Type*} (a b : Expr ι) : Expr ι :=
  .or (.and a b) (.and (.not a) (.not b))

/-- Boolean expression comparing the two complete records. The recursive comparison
occurs only once in each bit's expression. -/
def leExpr {ι : Type*} : {w : ℕ} → (Fin w → ι) → (Fin w → ι) → Expr ι
  | 0, _, _ => .const true
  | _ + 1, x, y =>
    let a : Expr ι := .input (x 0)
    let b : Expr ι := .input (y 0)
    .or (.and (.not a) b) (.and (sameBit a b) (leExpr (fun i => x i.succ) (fun i => y i.succ)))

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

/-- Multiplexer over expressions. -/
def mux {ι : Type*} (flag yes no : Expr ι) : Expr ι :=
  .or (.and flag yes) (.and (.not flag) no)

/-- The two alternative fields of a multiplexer are selected by the comparator's decision. -/
theorem mux_eval {ι : Type*} (flag yes no : Expr ι) (x : ι → Bool) :
    (mux flag yes no).eval x = if flag.eval x then yes.eval x else no.eval x := by
  cases h : flag.eval x <;>
    simp [mux, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval, h]

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchSort
section
/-!
# Batched Boolean sorting of binary parse records

Each of Batcher's addressed layers emits one comparison per record and then
uses its shared output to multiplex every bit of that record. The resulting
ordered Boolean DAG has linear cost in the total number of bits per layer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Live bits in a padded batch of fixed-width records. -/
abbrev Pins (b w : ℕ) := Fin (2 ^ b) × Fin w

variable {σ : Type*} [Fintype σ] {b w : ℕ}

private theorem step_size {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (es : ρ → Expr τ) :
    (f.step es).size = f.size + ∑ j, (es j).size := by
  simp only [Frame.step, Frame.size, CircuitBatch.Frame.step_gate_count_sum,
    StatementCircuit.Expr.size_rename]
  congr 1
  exact (Fintype.equivFin ρ).symm.sum_comp (fun j => (es j).size)

private def mate (j : ℕ) (hj : j < b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i.val, partner_lt i.isLt hj⟩

private def flags (j : ℕ) (hj : j < b) : Pins b w ⊕ Fin (2 ^ b) → Expr (Pins b w)
  | .inl z => .input z
  | .inr i => leExpr (fun k => (i, k)) (fun k => (mate j hj i, k))

private def move (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    Expr (Pins b w ⊕ Fin (2 ^ b)) :=
  let p := mate j hj i.1
  let first := if i.1.val < p.val then dir i.1.val else !(dir i.1.val)
  let own : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl i)
  let other : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl (p, i.2))
  if first then mux (.input (.inr i.1)) own other else mux (.input (.inr i.1)) other own

/-- One addressed comparator layer. The first expression batch computes the
comparison flags. The second reads them by fanout to route each payload bit. -/
noncomputable def layer (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) : Frame σ (Pins b w) := (f.step (flags j hj)).step (move j hj dir)

private theorem flags_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) :
    (f.step (flags j hj)).size = f.size + 2 ^ b * (16 * w + 1) := by
  rw [step_size, Fintype.sum_sum_type]
  simp only [flags, StatementCircuit.Expr.size, leExpr_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem move_size (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    (move j hj dir i).size = 8 := by
  dsimp only [move]
  split <;> split <;> rfl

/-- Exact gate count of a layer in the AND/OR/NOT fragment. -/
theorem layer_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    (layer f j hj dir).size = f.size + 2 ^ b * (24 * w + 1) := by
  simp only [layer, step_size (f.step (flags j hj)), flags_size, move_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

/-- The live bits decode to the indicated integer array on the padded block. -/
def Represents (f : Frame σ (Pins b w)) (x : σ → Bool) (a : ℕ → ℕ) : Prop :=
  ∀ i : Fin (2 ^ b), value (fun k => f.eval x (i, k)) = a i.val

private theorem layer_row (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) (x : σ → Bool) (i : Fin (2 ^ b)) :
    (fun k => (layer f j hj dir).eval x (i, k)) =
      let p := mate j hj i
      let own := fun k => f.eval x (i, k)
      let other := fun k => f.eval x (p, k)
      let up := if i.val < p.val then dir i.val else !(dir i.val)
      if up then (if value own ≤ value other then own else other)
      else (if value own ≤ value other then other else own) := by
  dsimp only
  funext k
  simp only [layer, Frame.step_eval, move, apply_ite]
  split <;> simp [mux_eval, StatementCircuit.Expr.eval, flags, leExpr_eval, Function.comp_def, ite_apply]

/-- Bitwise routing realizes the integer compare-exchange layer at each occupied
and padding slot. -/
theorem represents_layer {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ}
    (h : Represents f x a) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    Represents (layer f j hj dir) x (comparatorLayer j dir a) := by
  intro i
  rw [layer_row]
  dsimp only
  have hi' := h i
  have hp' := h (mate j hj i)
  simp only [hi', hp']
  cases hd : dir i.val <;> by_cases hi : i.val < (mate j hj i).val <;>
    by_cases hl : a i.val ≤ a (mate j hj i).val <;>
    simp only [mate] at hi hl hp' ⊢ <;>
    simp [hi, hl, hd, comparatorLayer, lower, upper, min_def, max_def, hi', hp']
  all_goals omega

/-- Compile the decreasing strides of one Batcher merge phase. -/
noncomputable def strides (dir : ℕ → Bool) : (k : ℕ) → k ≤ b →
    Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides dir k (by omega) (layer f k (by omega) dir)

/-- Compile all phases in increasing order of block size. -/
noncomputable def phases : (k : ℕ) → k ≤ b → Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides (phaseDirection (k + 1)) (k + 1) hk (phases k (by omega) f)

private theorem strides_size (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (strides dir k hk f).size = f.size + k * (2 ^ b * (24 * w + 1)) := by
  induction k generalizing f with
  | zero => simp [strides]
  | succ k ih => rw [strides, ih, layer_size]; ring

private theorem represents_strides (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b)
    {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (strides dir k hk f) x (runStrides k dir a) := by
  induction k generalizing f a with
  | zero => exact h
  | succ k ih => exact ih _ (represents_layer h k (by omega) dir)

private theorem represents_phases (k : ℕ) (hk : k ≤ b) {f : Frame σ (Pins b w)}
    {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (phases k hk f) x (runPhases k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact represents_strides _ _ hk (ih (by omega))

/-- A sort uses at most a quadratic number of addressed layers. -/
theorem phases_size (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (phases k hk f).size ≤ f.size + k ^ 2 * (2 ^ b * (24 * w + 1)) := by
  induction k with
  | zero => simp [phases]
  | succ k ih =>
    rw [phases, strides_size]
    have hh := ih (by omega)
    calc
      _ ≤ (f.size + k ^ 2 * (2 ^ b * (24 * w + 1))) + (k + 1) * (2 ^ b * (24 * w + 1)) :=
        Nat.add_le_add_right hh _
      _ ≤ _ := by rw [Nat.add_assoc, ← Nat.add_mul]; gcongr; nlinarith

/-- The outputs of the Boolean DAG are the records of the ascending Batcher sort.
The earlier gates of an incoming frame remain shared by all outputs. -/
theorem phases_correct (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i, k))) =
      sort b true (fun i => value (fun k => f.eval x (i, k))) := by
  let a (j : ℕ) := if h : j < 2 ^ b then value (fun k => f.eval x (⟨j,h⟩, k)) else 0
  have ha : Represents f x a := fun i => by simp [a, i.isLt]
  have he := represents_phases b le_rfl ha
  have hs := block_runPhases b 0 a
  simp only [Nat.zero_mod, decide_true] at hs
  have hab : block b 0 a = fun i => value (fun k => f.eval x (i, k)) := by
    funext i
    simp [block, a, i.isLt]
  rw [hab] at hs
  funext i
  exact (he i).trans (by simpa [block, a, i.isLt] using congrFun hs i)

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section
/-! # Binary address arithmetic for parse-table records

Words are most significant bit first. The carry expression for any one position reads
each lower position with constant overhead, even when the Boolean expressions are
compiled as trees. An overflowing sum or difference is computed modulo the word size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

/-- Unsigned numerical interpretation of a word of Boolean formulas. -/
def wordValue (z : σ → Bool) (a : Fin w → Expr σ) : ℕ := value (fun i => (a i).eval z)

private def xorBit (a b : Expr σ) : Expr σ := .and (.or a b) (.not (.and a b))

private def nextCarry (a b c : Expr σ) : Expr σ :=
  .or (.and a b) (.and (.or a b) c)

private theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Carry out of a pair of words with a specified initial carry. -/
def carryWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Expr σ
  | 0, _, _ => .const cin
  | _+1, a, b => nextCarry (a 0) (b 0) (carryWord cin (fun i => a i.succ) (fun i => b i.succ))

/-- The low bits of a sum with a specified carry into the least significant bit. -/
def sumWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _, _ => fun i => i.elim0
  | _+1, a, b =>
    let atail := fun i => a i.succ
    let btail := fun i => b i.succ
    Fin.cons (xorBit (xorBit (a 0) (b 0)) (carryWord cin atail btail))
      (sumWord cin atail btail)

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- Addition of two unsigned binary records. -/
def addWord (a b : Fin w → Expr σ) : Fin w → Expr σ := sumWord false a b

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

/-- Unsigned subtraction in two's complement, including the final carry into the low bit. -/
def subWord (a b : Fin w → Expr σ) : Fin w → Expr σ :=
  sumWord true a (fun i => .not (b i))

private theorem complement_value (z : σ → Bool) (a : Fin w → Expr σ) :
    wordValue z (fun i => StatementCircuit.Expr.not (a i)) + wordValue z a + 1 = 2^w := by
  induction w with
  | zero => simp [wordValue, value]
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    cases h : (a 0).eval z <;>
      simp only [wordValue, value, StatementCircuit.Expr.eval, h, Bool.not_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add, pow_succ] at ht ⊢ <;> omega

/-- Exact value of subtraction for a non-underflowing pair of unsigned operands. -/
theorem subWord_value (z : σ → Bool) (a b : Fin w → Expr σ) (h : wordValue z b ≤ wordValue z a) :
    wordValue z (subWord a b) = wordValue z a - wordValue z b := by
  let neg := fun i => StatementCircuit.Expr.not (b i)
  have hc := complement_value z b
  have hs := sumWord_value_carry z true a neg
  have hl := value_lt (fun i => ((sumWord true a neg) i).eval z)
  change wordValue z (sumWord true a neg) < 2^w at hl
  change wordValue z neg + wordValue z b + 1 = 2^w at hc
  change wordValue z (sumWord true a neg) = _
  cases he : (carryWord true a neg).eval z <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add] at hs <;> omega

/-- Increment an unsigned record using one carry into an all-zero second operand. -/
def incWord (a : Fin w → Expr σ) : Fin w → Expr σ := sumWord true a (fun _ => .const false)

private theorem zero_value (z : σ → Bool) : wordValue z (fun _ : Fin w => .const false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [wordValue, value, StatementCircuit.Expr.eval] using ih

/-- Increment computes successor whenever the result fits. -/
theorem incWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : wordValue z a + 1 < 2^w) :
    wordValue z (incWord a) = wordValue z a + 1 := by
  have hs := sumWord_value_carry z true a (fun _ => .const false)
  rw [zero_value] at hs
  cases he : (carryWord true a (fun _ => .const false)).eval z <;>
    simp only [he, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add, add_zero] at hs
  all_goals dsimp only [incWord]; omega

private def firstBit : {w : ℕ} → (Fin w → Expr σ) → Expr σ
  | 0, _ => .const false
  | _+1, a => a 0

/-- Shift left by one. This is just rewiring followed by a zero in the low position. -/
def doubleWord : {w : ℕ} → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _ => fun i => i.elim0
  | _+1, a =>
    let tail := fun i => a i.succ
    Fin.cons (firstBit tail) (doubleWord tail)

private theorem double_value_carry (z : σ → Bool) (a : Fin w → Expr σ) :
    ((firstBit a).eval z).toNat * 2^w + wordValue z (doubleWord a) = 2 * wordValue z a := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    change ((a 0).eval z).toNat * 2^(w+1) + (((firstBit (fun i => a i.succ)).eval z).toNat * 2^w +
      wordValue z (doubleWord fun i => a i.succ)) =
      2 * (((a 0).eval z).toNat * 2^w + wordValue z (fun i => a i.succ))
    rw [ht, pow_succ]
    ring

/-- Doubling is exact when its high bit stays within the word. -/
theorem doubleWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : 2 * wordValue z a < 2^w) :
    wordValue z (doubleWord a) = 2 * wordValue z a := by
  have hd := double_value_carry z a
  cases he : (firstBit a).eval z <;> simp [he] at hd <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

/-- Subtraction's complement costs one extra NOT per input-bit occurrence. -/
theorem subWord_size_le (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (subWord a b i).size ≤ (8*(D+1)+8)*w + 8*(D+1) + 14 :=
  sumWord_size_le true a (fun j => .not (b j)) (D+1) (fun j => (ha j).trans (Nat.le_succ _))
    (fun j => Nat.succ_le_succ (hb j)) i

/-- Shifting only selects existing input bits or a single zero constant. -/
theorem doubleWord_size_le (a : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (i : Fin w) : (doubleWord a i).size ≤ max D 1 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [doubleWord, Fin.cons_zero]
      cases w with
      | zero => exact Nat.le_max_right _ _
      | succ w => exact (ha (Fin.succ 0)).trans (Nat.le_max_left _ _)
    · simpa only [doubleWord, Fin.cons_succ] using ih (fun i => a i.succ) (fun i => ha i.succ) j

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierLeavesEncoding
section
/-!
# Padded leaf keys for a preorder query block

A key uses a dummy tag, the selected bit and the binary position. Internal
records and the unused sorting lanes have a single, fixed dummy code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchSort

variable {α : Type*} {m g n rows cap : ℕ}

/-- Fill unused sorting lanes with one fixed value. -/
def pad (rows : Fin rows → α) (dummy : α) (i : Fin cap) : α :=
  if h : i.val < _ then rows ⟨i.val,h⟩ else dummy

private theorem ofFn_pad (a : Fin rows → α) (z : α) (h : rows ≤ cap) :
    List.ofFn (pad (cap := cap) a z) = List.ofFn a ++ List.replicate (cap-rows) z := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj hk
    simp only [List.getElem_ofFn, pad, List.getElem_append, List.length_ofFn]
    split <;> simp_all

/-- The numeric position in a canonical record fits the word width. -/
theorem position_lt (g n : ℕ) (i : Fin m) : i.val < 2 ^ recordWidth m g n :=
  i.isLt.trans_le ((le_max_left ..).trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

/-- The prefix discriminates dummy keys and the selected bit. The position field
retains the same bit order as the physical record. -/
def keyBits (g n : ℕ) : Option (Fin m × Bool) → Fin (recordWidth m g n + 2) → Bool
  | none => Fin.cons true (fun _ => false)
  | some (i, b) => Fin.cons false (Fin.cons b (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩))

/-- Distinct labels, including the dummy, have distinct binary keys. -/
theorem keyBits_injective (m g n : ℕ) : Function.Injective (@keyBits m g n) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) e
  · rfl
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := Fin.cons_inj.mp e
    have ht := Fin.cons_inj.mp h.2
    have hij : i = j := Fin.ext (congrArg (fun z : Fin (2 ^ recordWidth m g n) => z.val) ((RAMSerialization.wordBits _).injective ht.2))
    rw [hij, ht.1]

/-- The two sorting arrays contain the same padded words exactly when the queried
variables have the multiset prescribed by the actual leaf records. -/
theorem padded_keys_iff (d : Fin n) (q : Fin m → Fin m × Bool)
    (records : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ cap) :
    (List.ofFn fun i : Fin cap => value (keyBits g n (pad (terminal ∘ records) none i))).Perm
      (List.ofFn fun i : Fin cap => value (keyBits g n (pad (some ∘ q) none i))) ↔
        Matches d q (List.ofFn records) := by
  let K := value ∘ (@keyBits m g n)
  have hK : Function.Injective K := (value_injective _).comp (keyBits_injective m g n)
  have hrep : Multiset.replicate (cap - m) (none : Option (Fin m × Bool)) =
      Multiset.replicate d.val none + Multiset.replicate (cap - rows) none := by
    rw [← Multiset.replicate_add]
    congr 1; omega
  change (List.ofFn (K ∘ pad (cap := cap) (terminal ∘ records) none)).Perm
    (List.ofFn (K ∘ pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [← List.map_ofFn, ← List.map_ofFn, ← Multiset.coe_eq_coe]
  change Multiset.map K (List.ofFn (pad (cap := cap) (terminal ∘ records) none)) =
    Multiset.map K (List.ofFn (pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [(Multiset.map_injective hK).eq_iff, ofFn_pad _ _ hcap, ofFn_pad _ _ (by omega : m ≤ cap)]
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  change _ ↔ (List.map terminal (List.ofFn records) : Multiset (Option (Fin m × Bool))) =
    Multiset.replicate d.val none + Multiset.map some (List.ofFn q)
  rw [hrep, ← add_assoc, add_left_inj]
  simp [List.map_ofFn, Function.comp_def, add_comm]

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRawWord
section
/-! # Converting raw parse-record fields to arithmetic words

The physical encoding puts the least significant bit first. The comparison and
arithmetic expressions read the most significant bit first, with zero extension
when a larger working width is needed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- Reading the low `w` bits from most to least significant reconstructs the residue. -/
theorem bigValue_testBit (w a : ℕ) :
    value (fun i : Fin w => a.testBit (w-1-i.val)) = a % 2^w := by
  induction w with
  | zero => simp [value, Nat.mod_one]
  | succ w ih =>
    have ht (i : Fin w) : w-i.succ.val = w-1-i.val := by
      simp only [Fin.val_succ]
      omega
    have hb : (a.testBit w).toNat = a / 2^w % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : a / 2^w % 2 = 1 <;> simp [h]
      omega
    simp only [value, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ht, ih, hb,
      pow_succ, Nat.mod_mul (a := 2^w) (b := 2)]
    ring

/-- A constant width-`w` word in most-significant-bit-first order. -/
def constWord {ι : Type*} (w a : ℕ) : Fin w → Expr ι :=
  fun i => .const (a.testBit (w-1-i.val))

/-- A constant word has its prescribed value when the width is sufficient. -/
theorem constWord_value {ι : Type*} (z : ι → Bool) (w a : ℕ) (ha : a < 2^w) :
    wordValue z (constWord w a) = a :=
  (bigValue_testBit w a).trans (Nat.mod_eq_of_lt ha)

/-- Each constant output bit uses a single constant formula node. -/
theorem constWord_size {ι : Type*} (w a : ℕ) (i : Fin w) :
    ((constWord w a i : Expr ι)).size = 1 := rfl

/-- Reverse the bit order of one raw word and zero-pad it to the working width. -/
def rawWord {v : ℕ} (w : ℕ) (f : Fin 6) (i : Fin w) : Expr (BitSlot v) :=
  if h : w-1-i.val < v then .input (.inr (f, ⟨w-1-i.val,h⟩)) else .const false

/-- Extending a raw physical word preserves its unsigned value exactly. -/
theorem rawWord_value {v w : ℕ} (hw : v ≤ w) (f : Fin 6) (z : BitSlot v → Bool) :
    wordValue z (rawWord w f) = (fieldsOfBits z).word f := by
  let a := (RAMSerialization.wordBits v).symm (fun j => z (.inr (f,j)))
  have he (i : Fin w) : (rawWord w f i).eval z = a.val.testBit (w-1-i.val) := by
    by_cases hi : w-1-i.val < v
    · simp only [rawWord, hi, dite_eq_left, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
      exact (congrFun ((RAMSerialization.wordBits v).apply_symm_apply (fun j => z (.inr (f,j))))
        ⟨w-1-i.val, hi⟩).symm.trans (LiveHeader.testBit_wordBits a _).symm
    · have hlt := a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
      simp [rawWord, hi, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        Nat.testBit_eq_false_of_lt hlt]
  simp only [wordValue, he, bigValue_testBit, word_fieldsOfBits]
  exact Nat.mod_eq_of_lt (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw))

/-- Every bit of an extended field costs exactly one node. -/
theorem rawWord_size {v w : ℕ} (f : Fin 6) (i : Fin w) :
    ((rawWord w f i : Expr (BitSlot v))).size = 1 := by
  unfold rawWord
  split <;> rfl

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchExprSubstitution
section
/-! # Connecting fixed-width Boolean expressions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {ι κ : Type*} {w : ℕ}

/-- Replace each input pin by a supplied Boolean expression. -/
def plugExpr (f : ι → Expr κ) : Expr ι → Expr κ
  | .input i => f i
  | .const b => .const b
  | .not e => .not (plugExpr f e)
  | .and e g => .and (plugExpr f e) (plugExpr f g)
  | .or e g => .or (plugExpr f e) (plugExpr f g)

/-- The interpreted plugged expression is the original expression on the computed inputs. -/
theorem plugExpr_eval (f : ι → Expr κ) (e : Expr ι) (x : κ → Bool) :
    (plugExpr f e).eval x = e.eval (fun i => (f i).eval x) := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.eval]

/-- Replacing input pins by expressions of size at most `D` multiplies total size by at
most `D`, even if every occurrence is copied. -/
theorem plugExpr_size (f : ι → Expr κ) (e : Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (hf : ∀ i, (f i).size ≤ D) : (plugExpr f e).size ≤ e.size * D := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.size, Nat.add_mul] <;> omega

/-- Compare the values of two computed words. -/
def wordLE (a b : Fin w → Expr ι) : Expr ι :=
  plugExpr (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k))

/-- Comparison tests the mathematical order on the unsigned values. -/
theorem wordLE_eval (a b : Fin w → Expr ι) (x : ι → Bool) :
    (wordLE a b).eval x = decide (wordValue x a ≤ wordValue x b) := by
  rw [wordLE, plugExpr_eval, leExpr_eval]
  rfl

/-- Explicit cost of comparing two computed words with a common per-bit expression bound. -/
theorem wordLE_size (a b : Fin w → Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (ha : ∀ k, (a k).size ≤ D) (hb : ∀ k, (b k).size ≤ D) :
    (wordLE a b).size ≤ (15*w+1)*D := by
  simpa only [wordLE, leExpr_size] using
    plugExpr_size (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k)) hd
      (fun i => Sum.recOn i ha hb)

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchFormatCircuit
section
/-!
# A fixed-width Boolean expression for the local field checks

The bounds on the variable set, the state set and the number of layers may be supplied
as fixed words shared by all records. The validity expression is linear in the word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Word operands used by a local field check, including the fixed bounds. -/
inductive FormatWord
  | parent | layer | split | left | right | position | variables | states | layers | zero
  deriving DecidableEq

instance : Fintype FormatWord := Fintype.ofList
  [.parent, .layer, .split, .left, .right, .position, .variables, .states, .layers, .zero]
  (by intro a; cases a <;> simp)

/-- Two single bits (the production tag and terminal bit) and fixed-width word operands. -/
abbrev FormatPin (w : ℕ) := Bool ⊕ (FormatWord × Fin w)

/-- Read one high-bit-first word. -/
def formatWord {w : ℕ} (z : FormatPin w → Bool) (f : FormatWord) : ℕ :=
  value (fun k => z (.inr (f, k)))

/-- Interpret the eight guessed fields of a local record. -/
def fieldsFromPins {w : ℕ} (z : FormatPin w → Bool) : Fields :=
  ⟨z (.inl false), formatWord z .parent, formatWord z .layer, formatWord z .split,
    formatWord z .left, formatWord z .right, formatWord z .position, z (.inl true)⟩

private def leWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  leExpr (fun i => .inr (a, i)) (fun i => .inr (b, i))

private def ltWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  .not (leWord w b a)

/-- Boolean expression checking precisely the canonical range and unused-field constraints
of `unpack` for a single record. -/
def formatExpr (w : ℕ) : Expr (FormatPin w) :=
  let bin := (ltWord w .layer .layers).and ((ltWord w .split .layer).and
    ((ltWord w .left .states).and ((ltWord w .right .states).and
    ((leWord w .position .zero).and (.not (.input (.inl true)))))))
  let leaf := (ltWord w .position .variables).and ((leWord w .layer .zero).and
    ((leWord w .split .zero).and ((leWord w .left .zero).and (leWord w .right .zero))))
  (ltWord w .parent .states).and (mux (.input (.inl false)) bin leaf)

/-- Exact size of the per-row range and canonical-padding test. -/
theorem formatExpr_size (w : ℕ) : (formatExpr w).size ≤ 165*w + 40 := by
  simp [formatExpr, leWord, ltWord, mux, StatementCircuit.Expr.size, leExpr_size]
  omega

/-- The local bit test accepts precisely when the decoded row is a canonical in-range record. -/
theorem formatExpr_eval {w : ℕ} (z : FormatPin w → Bool) (hzero : formatWord z .zero = 0) :
    (formatExpr w).eval z = true ↔
      ∃ t, unpack (formatWord z .variables) (formatWord z .states) (formatWord z .layers)
        (fieldsFromPins z) = some t := by
  have cmp (a b : FormatWord) : (leWord w a b).eval z = decide (formatWord z a ≤ formatWord z b) :=
    leExpr_eval _ _ _
  rw [← Option.isSome_iff_exists]
  simp only [formatExpr, ltWord, mux_eval, StatementCircuit.Expr.eval, cmp, fieldsFromPins]
  cases z (.inl false) <;> cases z (.inl true) <;>
    simp [hzero, unpack, apply_dite]

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedScan
section
/-! # Boolean circuit for segmented prefix sums of sorted wire records

Each row appends just its new sum bits. The input pins and all old sum pins are
retained by wire selection, so their arithmetic gates are shared by later rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

/-- Read one unsigned, most-significant-bit-first field in the raw table. -/
def read {σ : Type*} {w : ℕ} (x : σ → Bool) (pins : ℕ → Fin w → σ) (i : ℕ) : ℕ :=
  value (x ∘ pins i)

private def equalKey {ι : Type*} (a b : Fin k → ι) : Expr ι := .and (leExpr a b) (leExpr b a)

private theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

private abbrev Previous (σ : Type*) (rows w : ℕ) := σ ⊕ (Fin rows × Fin w)

private def rowExpr (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (t : ℕ) → Fin w → Expr (Previous σ t w)
  | 0, b => .input (.inl (width 0 b))
  | t+1, b =>
    let flag := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
    let cur := fun i => StatementCircuit.Expr.input (.inl (width (t+1) i))
    let prev := fun i => StatementCircuit.Expr.input (.inr (Fin.last t, i))
    mux flag (addWord cur prev b) (cur b)

private theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

private def retain (t w : ℕ) (row : Fin (t+1) × Fin w) : Previous σ t w ⊕ Fin w :=
  Fin.lastCases (.inr row.2) (fun i => .inl (.inr (i, row.2))) row.1

variable [Fintype σ]

private noncomputable def advance (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) :
    Frame (Previous σ t w) (Fin (t+1) × Fin w) :=
  (((Frame.initial id).step (rowExpr key width t)).withInput).select (retain t w)

/-- Compile all inclusive per-key prefix totals. Each earlier row remains a live block of wires. -/
noncomputable def scan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (rows : ℕ) → Frame σ (Fin rows × Fin w)
  | 0 => Frame.initial (fun p => p.1.elim0)
  | t+1 => (advance key width t).subst (scan key width t).withInput

private theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

private theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

private def offsetBits (width : ℕ → Fin w → σ) (rows : ℕ) (i : Fin rows × Fin w) :
    Expr (Previous σ rows w) :=
  subWord (fun b => .input (.inr (i.1,b))) (fun b => .input (.inl (width i.1 b))) i.2

/-- Compile the first wire offset of each bundle within its key bucket. -/
noncomputable def offsetScan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    Frame σ (Fin rows × Fin w) :=
  (scan key width rows).withInput.step (offsetBits width rows)

/-- Reading exclusive offsets adds only one subtraction per row. -/
theorem offsetScan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (offsetScan key width rows).size ≤ rows * (w*(60*k+40*w+63)) := by
  have h := Frame.step_size_le (scan key width rows).withInput (offsetBits width rows)
    (24*w+30) (fun i => subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) i.2)
  simp only [Frame.withInput_size, Fintype.card_prod, Fintype.card_fin] at h
  have hs := scan_size key width rows
  change (offsetScan key width rows).size ≤ _ at h
  calc
    _ ≤ (scan key width rows).size + rows*w*(24*w+30) := h
    _ ≤ rows*(w*(60*k+16*w+33)) + rows*w*(24*w+30) := Nat.add_le_add_right hs _
    _ = _ := by ring

/-- For a sorted table the exclusive offset sums precisely the widths of earlier rows
in the same bucket. -/
theorem offsetScan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (sorted : ∀ i j, i ≤ j → j < rows → read x key i ≤ read x key j) (i : Fin rows) :
    value (fun b => (offsetScan key width rows).eval x (i,b)) =
      ∑ j ∈ Finset.range i.val, if read x key j = read x key i then read x width j else 0 := by
  let z := (scan key width rows).withInput.eval x
  let total := fun b : Fin w => (StatementCircuit.Expr.input (.inr (i,b)) : Expr (Previous σ rows w))
  let cur := fun b : Fin w => (StatementCircuit.Expr.input (.inl (width i b)) : Expr (Previous σ rows w))
  have ht : wordValue z total = segmentTotal (read x key) (read x width) i := by
    simpa [wordValue, z, total, StatementCircuit.Expr.eval] using scan_value key width rows x fits i
  have hc : wordValue z cur = read x width i := by
    simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
  have hle : wordValue z cur ≤ wordValue z total := by
    rw [hc, ht]
    exact width_le_total _ _ _
  simp only [offsetScan, Frame.step_eval, offsetBits]
  change wordValue z (subWord total cur) = _
  rw [subWord_value _ _ _ hle, hc, ht]
  exact total_sub_eq_sum _ _ _ (fun a b hab hbi => sorted a b hab (lt_of_le_of_lt hbi i.isLt))

end PackedScan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchSortBounds
section
/-!
# Correctness, multiplicity and size of the bit-record sort

The sorting phases retain all records, even duplicates. Padding any positive batch to
the next power of two costs less than a factor of two, so logarithmic-width records have
a Boolean gate bound linear in the batch size times a cubic logarithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The complete bit records are in ascending numeric order after all phases. -/
theorem phases_monotone (f : Frame σ (Pins b w)) (x : σ → Bool) :
    Monotone (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i,k))) := by
  rw [phases_correct]
  exact sort_monotone ..

/-- All sorted bit records form a permutation of the original records, including
the full payload fields, padding rows, and all multiplicities. -/
theorem phases_perm (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (List.ofFn (fun i : Fin (2 ^ b) => fun k => (phases b le_rfl f).eval x (i,k))).Perm
      (List.ofFn (fun i : Fin (2 ^ b) => fun k => f.eval x (i,k))) := by
  let raw := fun i : Fin (2 ^ b) => fun k => f.eval x (i,k)
  have h := sort_perm b true (fun i => value (raw i))
  change (List.ofFn (sort b true (fun i => value (fun k => f.eval x (i,k))))).Perm _ at h
  rw [← phases_correct] at h
  have hbits := h.map (Function.invFun (@value w))
  have hinv (v : Fin w → Bool) : Function.invFun value (value v) = v :=
    Function.leftInverse_invFun (value_injective w) v
  simpa only [List.map_ofFn, Function.comp_def, hinv, raw] using hbits

/-- Explicit gate overhead for an arbitrary positive number of rows, including
power-of-two padding. -/
theorem padded_size (k : ℕ) (hk : 0 < k) (f : Frame σ (Pins (Nat.clog 2 k) w)) :
    (phases (Nat.clog 2 k) le_rfl f).size ≤
      f.size + 50 * k * (Nat.clog 2 k) ^ 2 * (w + 1) := by
  apply (phases_size _ le_rfl f).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (Nat.clog 2 k) ^ 2 * (2 * k * (25 * (w + 1))) := by
      gcongr
      · exact (TeamSorting.padding_lt_twice hk).le
      · omega
    _ = _ := by ring

/-- For a sort of at most `A*n*r` rows with `B(1+⌈log₂(2nr)⌉)` bits per row, the
absolute overhead is bounded by `C*n*r*(1+⌈log₂(2nr)⌉)^3` with the displayed constant. -/
theorem batch_size (n r A B k w : ℕ) (hk : 0 < k) (hm : k ≤ A * (n*r))
    (hw : w ≤ B * (Nat.clog 2 (2*n*r) + 1)) (f : Frame σ (Pins (Nat.clog 2 k) w)) :
    (phases (Nat.clog 2 k) le_rfl f).size ≤ f.size +
      (50*A*(Nat.clog 2 A+1)^2*(B+1)) * (n*r) * (Nat.clog 2 (2*n*r)+1)^3 := by
  apply (padded_size k hk f).trans
  apply Nat.add_le_add_left
  let L := Nat.clog 2 (2*n*r)
  have hn : n*r ≤ 2*n*r := by nlinarith
  have hlog : Nat.clog 2 k ≤ Nat.clog 2 A + L := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    exact hm.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) A)
      (hn.trans (Nat.le_pow_clog (by decide) _)))
  have hlog' : Nat.clog 2 k ≤ (Nat.clog 2 A + 1) * (L + 1) := hlog.trans (by nlinarith)
  have hw' : w + 1 ≤ (B + 1) * (L + 1) := by change w ≤ B * (L + 1) at hw; nlinarith
  calc
    _ ≤ 50 * (A * (n*r)) * ((Nat.clog 2 A + 1) * (L+1)) ^ 2 * ((B+1) * (L+1)) := by gcongr
    _ = _ := by dsimp [L]; ring

end ParseBatchSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchLookup
section
/-!
# Simultaneous addressed reads in Lemma 2.3

Each read proposes its answer before sorting. The table row comes first on
ties of the address. Comparing adjacent records therefore forces every proposed
answer, even if many requests read the same address. A request for an absent
address fails. The answers are already attached to the original request ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- A table row or a request, carrying an address and its value. -/
structure Row (α : Type*) where
  /-- The table address used by the row. -/
  address : ℕ
  /-- Table rows have the zero tag and requests have the one tag. -/
  request : Bool
  /-- Supplied table data or a proposed read result. -/
  payload : α

/-- Address-major sorting puts a table row before all reads of its address. -/
def Row.key {α : Type*} (r : Row α) : ℕ := 2 * r.address + r.request.toNat

/-- All table entries are present, and the provided table rows have their true values. -/
def TableSpec {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α) : Prop :=
  (∀ i, (rows i).request = false → table (rows i).address = some (rows i).payload) ∧
  (∀ a v, table a = some v → ∃ i, (rows i).request = false ∧ (rows i).address = a)

/-- A read must immediately follow a row of the same address and value. This local check
also excludes a first-position request, since that position has no predecessor. -/
def Adjacent {k : ℕ} {α : Type*} (rows : Fin k → Row α) : Prop :=
  ∀ i, (rows i).request = true → ∃ j : Fin k, j.val + 1 = i.val ∧
    (rows j).address = (rows i).address ∧ (rows j).payload = (rows i).payload

private theorem address_mono {k : ℕ} {α : Type*} {rows : Fin k → Row α}
    (hs : Monotone (fun i => (rows i).key)) : Monotone (fun i => (rows i).address) := by
  intro i j hij
  change (rows i).address ≤ (rows j).address
  have h := hs hij
  cases ha : (rows i).request <;> cases hb : (rows j).request <;>
    simp only [Row.key, ha, hb, Bool.toNat_true, Bool.toNat_false] at h <;> omega

/-- The adjacent checks accept exactly the true values of all simultaneous reads.
No injectivity of the requested addresses is required. -/
theorem adjacent_iff {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α)
    (ht : TableSpec table rows) (hs : Monotone (fun i => (rows i).key)) :
    Adjacent rows ↔ ∀ i, table (rows i).address = some (rows i).payload := by
  constructor
  · intro h i
    generalize he : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      cases hr : (rows i).request with
      | false => exact ht.1 i hr
      | true =>
        obtain ⟨j, hj, ha, hv⟩ := h i hr
        rw [← ha, ← hv]
        exact ih j.val (by omega) j rfl
  · intro h i hi
    obtain ⟨j, hj, ha⟩ := ht.2 _ _ (h i)
    have hji : j < i := by
      by_contra! hn
      have hh := hs hn
      simp only [Row.key, hi, hj, ha, Bool.toNat_true, Bool.toNat_false] at hh
      omega
    let prev : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hjprev : j ≤ prev := by change j.val ≤ i.val - 1; change j.val < i.val at hji; omega
    have hprevi : prev ≤ i := by change i.val - 1 ≤ i.val; omega
    have hp : (rows prev).address = (rows i).address := le_antisymm (address_mono hs hprevi)
      (ha ▸ address_mono hs hjprev)
    refine ⟨prev, ?_, hp, Option.some.inj ?_⟩
    · change i.val - 1 + 1 = i.val
      change j.val < i.val at hji
      omega
    · rw [← h prev, ← h i, hp]

/-- Concatenate high bits with a lower field. The width is written with the lower field
first in the addition so that recursion exposes the high bits in order. -/
def prepend {α : Type*} {w : ℕ} : {a : ℕ} → (Fin a → α) → (Fin w → α) → Fin (w + a) → α
  | 0, _, tail => tail
  | _ + 1, head, tail => Fin.cons (head 0) (prepend (fun i => head i.succ) tail)

/-- The numeric sort key of concatenated fields has the high field in the high bits. -/
theorem value_prepend {a w : ℕ} (head : Fin a → Bool) (tail : Fin w → Bool) :
    value (prepend head tail) = value head * 2 ^ w + value tail := by
  induction a with
  | zero => simp [prepend, value]
  | succ a ih =>
    simp only [prepend, value, Fin.cons_zero, Fin.cons_succ]
    change (head 0).toNat * 2 ^ (w + a) + value (prepend (fun i => head i.succ) tail) = _
    rw [ih, pow_add]
    ring

/-- An address, followed by its table/read tag and then an arbitrary payload, forms a
binary sort key. Low fields can also include a request number or fixed padding. -/
def bits {α : Type*} {a w : ℕ} (address : Fin a → α) (request : α) (tail : Fin w → α) :
    Fin ((w + 1) + a) → α := prepend address (Fin.cons request tail)

/-- The numeric address/tag key is recovered by discarding exactly the low field. -/
theorem bits_key {a w : ℕ} (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    value (bits address request tail) / 2 ^ w = 2 * value address + request.toNat := by
  have hval : value (bits address request tail) =
      value tail + (2 * value address + request.toNat) * 2 ^ w := by
    rw [bits, value_prepend]
    simp only [value, Fin.cons_zero, Fin.cons_succ, pow_succ]
    ring
  rw [hval, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

/-- Sorting the complete binary keys orders the address and tag even when lower
fields break ties. -/
theorem keys_mono_of_bits {k a w : ℕ} (address : Fin k → Fin a → Bool)
    (request : Fin k → Bool) (tail : Fin k → Fin w → Bool)
    (h : Monotone (fun i => value (bits (address i) (request i) (tail i)))) :
    Monotone (fun i => 2 * value (address i) + (request i).toNat) := by
  intro i j hij
  dsimp only
  rw [← bits_key (address i) (request i) (tail i), ← bits_key (address j) (request j) (tail j)]
  exact Nat.div_le_div_right (h hij)

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchLookupSort
section
/-!
# Joining the Boolean sort to the simultaneous table-read checks

The tag and address are obtained from the sorted binary word itself. The
arbitrary low-order suffix can store a request identifier and proposed data.
All table rows and all requests, with their multiplicities, are carried by the sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Decode the sort key of an actual row. The payload is any selected group of
bits, so a caller may also reserve an identifier in the low field. -/
def fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : Row α where
  address := value x / 2^low / 2
  request := decide (value x / 2^low % 2 = 1)
  payload := get x

/-- Extracting the combined address/tag key drops the low bits. -/
theorem key_fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : (fromWord low get x).key = value x / 2 ^ low := by
  unfold fromWord Row.key
  let k := value x / 2 ^ low
  change 2*(k/2) + (decide (k % 2 = 1)).toNat = k
  by_cases hk : k%2 = 1 <;> simp [hk] <;> omega

/-- The address and request flag of a packed record decode without consulting its suffix. -/
theorem fromWord_bits {α : Type*} {a w : ℕ} (get : (Fin ((w + 1) + a) → Bool) → α)
    (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    fromWord w get (bits address request tail) =
      ⟨value address, request, get (bits address request tail)⟩ := by
  unfold fromWord
  rw [bits_key]
  cases request <;> simp
  omega

/-- Local comparisons on the outputs of the actual Boolean DAG accept precisely
the true answers on its original table and request ports. A failed read is rejected
on every internal assignment. -/
theorem checks_after_sort_iff {α σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) (low : ℕ) (get : (Fin w → Bool) → α) (table : ℕ → Option α)
    (ht : TableSpec table (fun i => fromWord low get (fun k => f.eval x (i,k)))) :
    Adjacent (fun i => fromWord low get (fun k => (phases b le_rfl f).eval x (i,k))) ↔
      ∀ i, table (fromWord low get (fun k => f.eval x (i,k))).address =
        some (get (fun k => f.eval x (i,k))) := by
  let before := fun i : Fin (2^b) => fun k => f.eval x (i,k)
  let after := fun i : Fin (2^b) => fun k => (phases b le_rfl f).eval x (i,k)
  have perm : (List.ofFn after).Perm (List.ofFn before) := phases_perm f x
  have forward (i) : ∃ j, after i = before j := by
    have hi : after i ∈ List.ofFn after := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mp hi)
    exact ⟨j,hj.symm⟩
  have backward (i) : ∃ j, before i = after j := by
    have hi : before i ∈ List.ofFn before := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mpr hi)
    exact ⟨j,hj.symm⟩
  have htable : TableSpec table (fun i => fromWord low get (after i)) := by
    constructor
    · intro i
      obtain ⟨j,hj⟩ := forward i
      dsimp only
      rw [hj]
      exact ht.1 j
    · intro a v hv
      obtain ⟨i,hi,ha⟩ := ht.2 a v hv
      obtain ⟨j,hj⟩ := backward i
      refine ⟨j, ?_⟩
      dsimp only
      rw [← hj]
      exact ⟨hi,ha⟩
  have hs : Monotone (fun i => (fromWord low get (after i)).key) := by
    intro i j hij
    change (fromWord low get (after i)).key ≤ (fromWord low get (after j)).key
    rw [key_fromWord, key_fromWord]
    exact Nat.div_le_div_right (phases_monotone f x hij)
  rw [adjacent_iff table _ htable hs]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := backward i
    change table (fromWord low get (before i)).address = some (get (before i))
    rw [hj]
    exact h j
  · intro h i
    obtain ⟨j,hj⟩ := forward i
    change table (fromWord low get (after i)).address = some (get (after i))
    rw [hj]
    exact h j

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section
/-! # Binary sort keys for use rows and end markers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- The standard numerical enumeration of fixed-width, most-significant-first words. -/
noncomputable def numberWords (w : ℕ) : (Fin w → Bool) ≃ Fin (2^w) :=
  Equiv.ofBijective (fun v => ⟨value v, value_lt v⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => value_injective w (congrArg Fin.val e), by simp⟩

@[simp] theorem value_encode {w : ℕ} (i : Fin (2^w)) :
    value ((numberWords w).symm i) = i.val :=
  congrArg Fin.val ((numberWords w).apply_symm_apply i)

private def cat {T : Type*} {w : ℕ} : {a : ℕ} → (Fin a → T) → (Fin w → T) → Fin (w+a) → T
  | 0, _, tail => tail
  | _+1, head, tail => Fin.cons (head 0) (cat (fun i => head i.succ) tail)

private theorem value_cat {a w : ℕ} (v : Fin a → Bool) (t : Fin w → Bool) :
    value (cat v t) = value v * 2^w + value t := by
  induction a with
  | zero => simp [value, cat]
  | succ a ih =>
    simp only [value, cat, Fin.cons_zero, Fin.cons_succ]
    change (v 0).toNat * 2^(w+a) + value (cat (fun i => v i.succ) t) = _
    rw [ih, pow_add]; ring

private def suffix {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, i => i
  | a+1, i => (suffix a i).succ

private theorem cat_suffix {T : Type*} {a w : ℕ} (v : Fin a → T) (t : Fin w → T) (j : Fin w) :
    cat v t (suffix a j) = t j := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [cat, suffix] using ih (fun i => v i.succ)

private theorem cat_map {T E : Type*} (f : T → E) {a w : ℕ} (v : Fin a → T) (t : Fin w → T) :
    f ∘ cat v t = cat (f ∘ v) (f ∘ t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [cat, Function.comp_def] using congrFun (ih (fun i => v i.succ)) j

/-- Padding tag, parameter label, end-marker tag, and claimed sorted position. -/
def word {T : Type*} {a b : ℕ} (pad : T) (label : Fin a → T) (endTag : T) (pos : Fin b → T) :
    Fin ((b+1+a)+1) → T := Fin.cons pad (cat label (Fin.cons endTag pos))

/-- The end marker bit sits just after the label. -/
def tagPin (a b : ℕ) : Fin ((b+1+a)+1) := (suffix a (0 : Fin (b+1))).succ

/-- Payload bits carry the candidate position within the complete sorted array. -/
def positionPin (a b : ℕ) (j : Fin b) : Fin ((b+1+a)+1) := (suffix a j.succ).succ

@[simp] theorem word_tag {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T) (v : Fin b → T) :
    word p l m v (tagPin a b) = m := by simp [word, tagPin, cat_suffix]

@[simp] theorem word_position {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T)
    (v : Fin b → T) (j : Fin b) : word p l m v (positionPin a b j) = v j := by
  simp [word, positionPin, cat_suffix]

/-- Reading a symbolic record through a pin assignment reads each of its fields. -/
theorem word_map {T E : Type*} (f : T → E) {a b : ℕ} (p : T) (l : Fin a → T)
    (m : T) (v : Fin b → T) : f ∘ word p l m v = word (f p) (f ∘ l) (f m) (f ∘ v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have e := cat_map f l (Fin.cons m v)
  rw [Fin.comp_cons] at e
  exact congrFun e j

/-- Discarding the position field leaves the lexicographic label and row kind. -/
theorem word_key {a b : ℕ} (p : Bool) (l : Fin a → Bool) (m : Bool) (v : Fin b → Bool) :
    value (word p l m v) / 2^b = 2*(p.toNat * 2^a + value l) + m.toNat := by
  have h : value (word p l m v) =
      value v + (2*(p.toNat * 2^a + value l) + m.toNat) * 2^b := by
    simp only [word, value, Fin.cons_zero, Fin.cons_succ, value_cat, pow_add, pow_one]
    ring
  rw [h, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierAdjacent
section
/-! # Boolean gates for adjacent read verification

After the address-major sort in Lemma 2.3, every request must agree with its
predecessor in both the address and the proposed value. The first slot accepts
only table rows. A final conjunction checks every slot, sharing the already
computed sort wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup
open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {τ : Type*} {k a w : ℕ}

private def mismatch (u v : τ) : Expr τ :=
  StatementCircuit.Expr.mux (.input u) (.not (.input v)) (.input v)

private theorem mismatch_eval (z : τ → Bool) (u v : τ) :
    (mismatch u v).eval z = true ↔ z u ≠ z v := by
  cases h : z u <;> cases h' : z v <;> simp [mismatch, StatementCircuit.Expr.eval, h, h']

private def sameWord (u v : Fin w → τ) : Expr τ :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i => mismatch (u i) (v i)))

private theorem sameWord_eval (z : τ → Bool) (u v : Fin w → τ) :
    (sameWord u v).eval z = true ↔ z ∘ u = z ∘ v := by
  rw [sameWord, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, mismatch_eval, funext_iff, Function.comp_def]

private theorem sameWord_size (u v : Fin w → τ) : (sameWord u v).size ≤ 10 * w + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i => mismatch (u i) (v i)) 9 (by
    rintro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

private def predecessor (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Interpret the indicated live pins as an addressed batch of words. -/
def pinRows (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (z : τ → Bool) : Fin k → Row (Fin w → Bool) :=
  fun i => ⟨value (z ∘ address i), z (request i), z ∘ payload i⟩

/-- The local test at one sorted position, including the special first position. -/
def adjacentExpr (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) : Expr τ :=
  let noRead : Expr τ := .not (.input (request i))
  if i.val = 0 then noRead
  else .or noRead (.and (sameWord (address (predecessor i)) (address i))
    (sameWord (payload (predecessor i)) (payload i)))

/-- Each row check implements exactly its local implication in `Adjacent`. -/
theorem adjacentExpr_eval (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) (z : τ → Bool) :
    (adjacentExpr address request payload i).eval z = true ↔
      (pinRows address request payload z i).request = true →
        ∃ j : Fin k, j.val + 1 = i.val ∧
          (pinRows address request payload z j).address = (pinRows address request payload z i).address ∧
          (pinRows address request payload z j).payload = (pinRows address request payload z i).payload := by
  by_cases hi : i.val = 0
  · cases htag : z (request i) <;> simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
  · have hpred : (predecessor i).val + 1 = i.val := by dsimp [predecessor]; omega
    cases htag : z (request i) with
    | false => simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
    | true =>
      simp only [adjacentExpr, ite_eq_right hi, pinRows, StatementCircuit.Expr.eval, htag,
        Bool.not_true, Bool.false_or, Bool.and_eq_true, sameWord_eval, true_implies]
      constructor
      · rintro ⟨ha, hp⟩
        exact ⟨predecessor i, hpred, congrArg value ha, hp⟩
      · rintro ⟨j, hj, ha, hp⟩
        have hji : j = predecessor i := Fin.ext (by omega)
        subst j
        exact ⟨value_injective a ha, hp⟩

/-- Linear cost of one local adjacency test in the widths of the two compared fields. -/
theorem adjacentExpr_size (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) :
    (adjacentExpr address request payload i).size ≤ 10 * (a + w) + 8 := by
  have ha := sameWord_size (address (predecessor i)) (address i)
  have hp := sameWord_size (payload (predecessor i)) (payload i)
  unfold adjacentExpr
  split <;> simp only [StatementCircuit.Expr.size] <;> omega

private def allRows (k : ℕ) : Expr (Fin k) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (.input i)))

private theorem allRows_eval (z : Fin k → Bool) :
    (allRows k).eval z = true ↔ ∀ i, z i = true := by
  rw [allRows, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval]

private theorem allRows_size (k : ℕ) : (allRows k).size ≤ 3 * k + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (.input i)) 2 (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

variable {σ : Type*} [Fintype σ] [Fintype τ]

/-- Append the per-row comparisons and the accepting conjunction to the incoming frame. -/
noncomputable def adjacentFrame (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) : Frame σ Unit :=
  (f.step (adjacentExpr address request payload)).step (fun _ => allRows k)

/-- The physical Boolean frame accepts exactly the sorted batch's adjacent-read predicate. -/
theorem adjacentFrame_eval (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) (x : σ → Bool) :
    (adjacentFrame f address request payload).eval x () = true ↔
      Adjacent (pinRows address request payload (f.eval x)) := by
  simp only [adjacentFrame, Frame.step_eval, allRows_eval, adjacentExpr_eval, Adjacent]

/-- The added gates are linear in the number of rows times their bit width, including
a constant final gate budget for an empty batch. -/
theorem adjacentFrame_size (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) :
    (adjacentFrame f address request payload).size ≤ f.size + k * (10 * (a + w) + 11) + 2 := by
  have h₁ := Frame.step_size_le f (adjacentExpr address request payload) _ (adjacentExpr_size address request payload)
  have h₂ := Frame.step_size_le (f.step (adjacentExpr address request payload))
    (fun _ : Unit => allRows k) _ (fun _ => allRows_size k)
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₁ h₂
  apply h₂.trans
  nlinarith

end ParseBatchLookup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierCountArithmetic
section
/-!
# Binary arithmetic for counts between sorted markers

Each key supplies a guessed zero-based marker rank and a count. The first rank must equal
its count. For subsequent keys the rank increases by one marker plus the new count.
Both operands are zero-extended before addition. Even their maximum sum with carry one
fits in the extended width, so the checks use natural-number equality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k b : ℕ}

/-- Key, count-selector (false for rank), and MSB-first bit position. -/
abbrev ArithmeticPin (k b : ℕ) := Fin k × Bool × Fin b

/-- Read a rank or a count from the physical input pins. -/
def pinValue (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) : ℕ :=
  value fun j => z (i, count, j)

/-- Previous key, with zero used at the left boundary. -/
def previousKey (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Natural-number consistency of all guessed ranks and counts. -/
def RankEquations (rank count : Fin k → ℕ) : Prop :=
  ∀ i, rank i = if i.val = 0 then count i else rank (previousKey i) + 1 + count i

/-- On a nonempty key range the equations split into the first rank and the successive ranks. -/
theorem rankEquations_succ_iff (rank count : Fin (k + 1) → ℕ) :
    RankEquations rank count ↔
      rank 0 = count 0 ∧ ∀ j : Fin k, rank j.succ = rank j.castSucc + 1 + count j.succ := by
  have hp (j : Fin k) : previousKey j.succ = j.castSucc := Fin.ext (by simp [previousKey])
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun j => by simpa [hp] using h j.succ⟩
  · rintro ⟨h₀, hs⟩ i
    exact Fin.cases (by simpa using h₀) (fun j => by simpa [hp] using hs j) i

private def extendedWord (i : Fin k) (count : Bool) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  Fin.cons (.const false) (fun j => .input (i, count, j))

private theorem extendedWord_value (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) :
    wordValue z (extendedWord i count) = pinValue z i count := by
  simp only [wordValue, extendedWord, value, Fin.cons_zero, Fin.cons_succ, StatementCircuit.Expr.eval,
    Bool.toNat_false, zero_mul, zero_add, pinValue]

private theorem extendedWord_size (i : Fin k) (count : Bool) (j : Fin (b + 1)) :
    (extendedWord i count j).size ≤ 1 :=
  Fin.cases (by rfl) (fun _ => by rfl) j

private def expected (i : Fin k) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  if i.val = 0 then extendedWord i true
  else sumWord true (extendedWord (previousKey i) false) (extendedWord i true)

private theorem expected_value (z : ArithmeticPin k b → Bool) (i : Fin k) :
    wordValue z (expected i) =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  unfold expected
  split
  · exact extendedWord_value z i true
  · have ha := value_lt fun j : Fin b => z (previousKey i, false, j)
    have hb := value_lt fun j : Fin b => z (i, true, j)
    change pinValue z (previousKey i) false < 2 ^ b at ha
    change pinValue z i true < 2 ^ b at hb
    have hs := sumWord_value_carry z true (extendedWord (previousKey i) false) (extendedWord i true)
    rw [extendedWord_value, extendedWord_value, Bool.toNat_true, pow_succ] at hs
    cases hc : (carryWord true (extendedWord (previousKey i) false) (extendedWord i true)).eval z <;>
      simp only [hc, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add] at hs <;> omega

private theorem expected_size (i : Fin k) (j : Fin (b + 1)) :
    (expected i j).size ≤ 16 * (b + 1) + 22 := by
  unfold expected
  split
  · exact (extendedWord_size i true j).trans (by omega)
  · exact sumWord_size_le true _ _ 1 (extendedWord_size (previousKey i) false)
      (extendedWord_size i true) j

private def checkKey (i : Fin k) : Expr (ArithmeticPin k b) :=
  .and (wordLE (extendedWord i false) (expected i)) (wordLE (expected i) (extendedWord i false))

private theorem checkKey_eval (z : ArithmeticPin k b → Bool) (i : Fin k) :
    (checkKey i).eval z = true ↔ pinValue z i false =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  simp only [checkKey, StatementCircuit.Expr.eval, Bool.and_eq_true, wordLE_eval, decide_eq_true_eq,
    extendedWord_value, expected_value]
  exact le_antisymm_iff.symm

private theorem checkKey_size (i : Fin k) :
    (checkKey (b := b) i).size ≤ 1280 * (b + 1) ^ 2 := by
  let D := 16 * (b + 1) + 22
  have hd : 1 ≤ D := by dsimp [D]; omega
  have hr (j : Fin (b + 1)) : (extendedWord i false j).size ≤ D :=
    (extendedWord_size i false j).trans hd
  have h₁ := wordLE_size (extendedWord i false) (expected i) hd hr (expected_size i)
  have h₂ := wordLE_size (expected i) (extendedWord i false) hd (expected_size i) hr
  change _ + _ + 1 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 1).trans
  dsimp only [D]
  ring_nf
  omega

private def allKeys (k b : ℕ) : Expr (ArithmeticPin k b) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (checkKey i)))

private theorem allKeys_eval (z : ArithmeticPin k b → Bool) :
    (allKeys k b).eval z = true ↔ RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  rw [allKeys, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval, RankEquations, ← checkKey_eval]

private theorem allKeys_size (k b : ℕ) : (allKeys k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (checkKey (b := b) i)) (1280 * (b + 1) ^ 2 + 1) (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact Nat.add_le_add_right (checkKey_size i) 1)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  apply (Nat.add_le_add_right h 1).trans
  ring_nf
  omega

/-- Physical verification of the entire binary histogram, with one designated output. -/
noncomputable def countArithmeticFrame (k b : ℕ) : Frame (ArithmeticPin k b) Unit :=
  (Frame.initial id).step fun _ => allKeys k b

/-- The physical output accepts exactly the nonwrapping rank equations. -/
theorem countArithmeticFrame_eval (z : ArithmeticPin k b → Bool) :
    (countArithmeticFrame k b).eval z () = true ↔
      RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  have h : (Frame.initial (id : ArithmeticPin k b → ArithmeticPin k b)).eval z = z :=
    funext fun j => Frame.initial_eval id z j
  simpa only [countArithmeticFrame, Frame.step_eval, h] using allKeys_eval z

/-- The gate count is linear in the number of keys and quadratic in the guessed bit width. -/
theorem countArithmeticFrame_size (k b : ℕ) :
    (countArithmeticFrame k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  simpa only [countArithmeticFrame, Frame.initial_size, Fintype.card_unit, one_mul, zero_add] using
    Frame.step_size_le (Frame.initial id) (fun _ : Unit => allKeys k b) _ (fun _ => allKeys_size k b)

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierCountEquations
section
/-! # Recovering occurrence counts from all sorted marker ranks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

/-- When the ranks are the true positions of the sorted end markers, their arithmetic
equations determine the histogram uniquely, including keys with no occurrences. -/
theorem rankEquations_markerRank_iff {U : Type*} [Fintype U] {k : ℕ}
    (label : U → Fin k) (count : Fin k → ℕ) :
    RankEquations (markerRank label) count ↔ count = useCount label := by
  cases k with
  | zero =>
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  | succ k =>
    rw [rankEquations_succ_iff]
    simp only [markerRank_zero, markerRank_succ, Nat.add_left_cancel_iff]
    constructor
    · rintro ⟨h₀, hs⟩
      funext i
      exact Fin.cases h₀.symm (fun j => (hs j).symm) i
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchRawFormat
section
/-! # Field checks on the physical parse-record input pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private def operand (m g n w v : ℕ) : FormatWord → Fin w → Expr (BitSlot v)
  | .parent => rawWord w 0
  | .layer => rawWord w 1
  | .split => rawWord w 2
  | .left => rawWord w 3
  | .right => rawWord w 4
  | .position => rawWord w 5
  | .variables => constWord w m
  | .states => constWord w g
  | .layers => constWord w n
  | .zero => constWord w 0

private def pins (m g n : ℕ) :
    FormatPin (recordWidth m g n + 3) → Expr (BitSlot (recordWidth m g n))
  | .inl t => .input (.inl t)
  | .inr (f,i) => operand m g n _ _ f i

/-- Evaluate the range and padding tests on the actual guessed record, supplying the
bounds as constants and converting its six numerical fields to the working bit order. -/
def rawFormat (m g n : ℕ) : Expr (BitSlot (recordWidth m g n)) :=
  plugExpr (pins m g n) (formatExpr (recordWidth m g n+3))

/-- Acceptance of the physical expression is precisely successful canonical decoding. -/
theorem rawFormat_eval (m g n : ℕ) (z : BitSlot (recordWidth m g n) → Bool) :
    (rawFormat m g n).eval z = true ↔ ∃ t, unpack m g n (fieldsOfBits z) = some t := by
  let w := recordWidth m g n + 3
  let y (i : FormatPin w) := (pins m g n i).eval z
  have hmax : max m (max g n) < 2^w := by
    have h : max m (max g n) + 1 ≤ 2^recordWidth m g n := Nat.le_pow_clog (by decide) _
    exact (Nat.lt_of_succ_le h).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hf (f : FormatWord) : formatWord y f = wordValue z (operand m g n w _ f) := rfl
  have hz : formatWord y .zero = 0 := (hf _).trans (constWord_value z w 0 (by positivity))
  have hm : formatWord y .variables = m := (hf _).trans (constWord_value z w m (by omega))
  have hg : formatWord y .states = g := (hf _).trans (constWord_value z w g (by omega))
  have hn : formatWord y .layers = n := (hf _).trans (constWord_value z w n (by omega))
  have hw : recordWidth m g n ≤ w := by dsimp [w]; omega
  have hfields : fieldsFromPins y = fieldsOfBits z := by
    simp only [fieldsFromPins, hf, operand, rawWord_value hw, Fields.word]
    rfl
  rw [rawFormat, plugExpr_eval]
  exact (formatExpr_eval y hz).trans (by rw [hm, hg, hn, hfields])

/-- Physical bit selection and fixed bounds retain the original linear size estimate. -/
theorem rawFormat_size (m g n : ℕ) : (rawFormat m g n).size ≤ 165*(recordWidth m g n+3)+40 := by
  have hs (i : FormatPin (recordWidth m g n+3)) : (pins m g n i).size ≤ 1 := by
    rcases i with t | ⟨f,i⟩
    · exact le_rfl
    · cases f <;> simp [pins, operand, rawWord_size, constWord_size]
  exact (plugExpr_size _ _ le_rfl hs).trans (by simpa only [Nat.mul_one] using formatExpr_size _)

end ParseRecords

end BorderVNP
end Computability
end OAI
end
