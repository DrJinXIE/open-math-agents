-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0364
import OAI.Fused.B0289

-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
section
/-! # Gate circuit joining two exterior partial translations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord from OAI.Fused.B0289

namespace PairGate

/-- Two physical fragment slots. -/
abbrev Raw (w : ℕ) := Bool × Column w

/-- The two slots together with the three sums for the old end, merged width and source end. -/
abbrev Mid (w : ℕ) := Raw w ⊕ (Fin 3 × Fin w)

variable {w : ℕ}

/-- An operand of the address adder. -/
def inputWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Raw w) := .input (b,.inr (k,j))

/-- Offset fields advance by the left width. The width field adds the two widths. -/
def sumBit (k : Fin 3) (j : Fin w) : Expr (Raw w) :=
  addWord (inputWord false k.succ) (inputWord (decide (k = 1)) 2) j

/-- Preserve each original pin beside the sums. -/
def loadBit : Mid w → Expr (Raw w)
  | .inl p => .input p
  | .inr (k,j) => sumBit k j

/-- Stage the address sums before comparing their binary values. -/
noncomputable def loaded (w : ℕ) : Frame (Raw w) (Mid w) := (Frame.initial id).step loadBit

/-- A live or source-presence flag on the comparison bus. -/
def flag (b t : Bool) : Expr (Mid w) := .input (.inl (b,.inl t))

/-- One original binary field on the comparison bus. -/
def rawWord (b : Bool) (k : Fin 4) (j : Fin w) : Expr (Mid w) := .input (.inl (b,.inr (k,j)))

/-- An address sum on the comparison bus. -/
def sumWord (k : Fin 3) (j : Fin w) : Expr (Mid w) := .input (.inr (k,j))

/-- Both intervals are clamps, or the right translation starts where the left one ends. -/
def sameSource : Expr (Mid w) :=
  .or (.and (.not (flag false true)) (.not (flag true true)))
    (.and (flag false true) (.and (flag true true) (eqWord (sumWord 2) (rawWord true 3))))

/-- Live adjacent intervals of a single site continuing the same partial translation. -/
def merge : Expr (Mid w) :=
  .and (flag false false) (.and (flag true false)
    (.and (eqWord (rawWord false 0) (rawWord true 0))
      (.and (eqWord (sumWord 0) (rawWord true 1)) sameSource)))

/-- The merged width goes into the left slot and the absorbed right slot is disabled. -/
def outputBit : Raw w → Expr (Mid w)
  | (true,.inl false) => .and (flag true false) (.not merge)
  | (false,.inr (k,j)) =>
    if k = 2 then mux merge (sumWord 1 j) (rawWord false k j) else rawWord false k j
  | p => .input (.inl p)

end PairGate

/-- One physical two-slot coalescing circuit. -/
noncomputable def pair (w : ℕ) : Frame (Bool × Column w) (Bool × Column w) :=
  (PairGate.loaded w).step PairGate.outputBit

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPairTest
section
/-! # Compatibility test for two physical exterior fragments

The adder may wrap on an inactive slot. Its result is tested as an address
only when the left slot is live and, for source addresses, actually sourced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.PairGate

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord_eval from OAI.Fused.B0289

variable {w : ℕ}

private theorem loaded_bit (x : Raw w → Bool) (i : Mid w) :
    (loaded w).eval x i = (loadBit i).eval x := by
  rw [loaded, Frame.step_eval]
  exact congrArg ((loadBit i).eval) (funext (Frame.initial_eval id x))

private theorem flag_value (x : Raw w → Bool) (b t : Bool) :
    (flag b t).eval ((loaded w).eval x) = x (b,.inl t) :=
  loaded_bit x (.inl (b,.inl t))

private theorem raw_value (x : Raw w → Bool) (b : Bool) (k : Fin 4) :
    wordValue ((loaded w).eval x) (rawWord b k) = word (fun j => x (b,j)) k := by
  apply congrArg value
  exact funext fun j => loaded_bit x (.inl (b,.inr (k,j)))

/-- A representable staged sum decodes to the full sum of its two original fields. -/
theorem sum_value (x : Raw w → Bool) (k : Fin 3)
    (h : word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 < 2^w) :
    wordValue ((loaded w).eval x) (sumWord k) =
      word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 := by
  calc
    _ = wordValue x (addWord (inputWord false k.succ) (inputWord (decide (k=1)) 2)) := by
      apply congrArg value
      exact funext fun j => loaded_bit x (.inr (k,j))
    _ = _ := addWord_value x _ _ h

private theorem sameSource_iff (x : Raw w → Bool)
    (fit : (parseRow (fun j => x (false,j))).Fits w) :
    sameSource.eval ((loaded w).eval x) = true ↔
      (parseRow (fun j => x (false,j))).run.source.map
        (· + (parseRow (fun j => x (false,j))).run.width) =
      (parseRow (fun j => x (true,j))).run.source := by
  simp only [sameSource, StatementCircuit.Expr.eval, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', flag_value, eqWord_eval, raw_value, parseRow]
  by_cases hl : x (false,.inl true) = true
  · by_cases hr : x (true,.inl true) = true
    · have hs := fit.2 (word (fun j => x (false,j)) 3) (by simp [parseRow,hl])
      simp [hl,hr,sum_value x 2 hs]
    · simp [hl,hr]
  · by_cases hr : x (true,.inl true) = true <;> simp [hl,hr,Bool.eq_false_iff]

/-- The physical Boolean test recognizes exactly two live compatible fragments. -/
theorem merge_iff (x : Raw w → Bool)
    (fits : ∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) :
    merge.eval ((loaded w).eval x) = true ↔
      x (false,.inl false) = true ∧ x (true,.inl false) = true ∧
      (parseRow (fun j => x (false,j))).compatible (parseRow (fun j => x (true,j))) := by
  simp only [merge, StatementCircuit.Expr.eval, Bool.and_eq_true, flag_value, eqWord_eval,
    raw_value]
  by_cases hl : x (false,.inl false) = true
  · have hf := fits false (parseRow (fun j => x (false,j))) (by simp [read,hl])
    rw [sum_value x 0 hf.1, sameSource_iff x hf]
    rfl
  · simp [hl]

end Packing.SewnField.Fragment.PairGate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
section
/-! # Size of a two-fragment coalescing frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord_size from OAI.Fused.B0289

namespace PairGate

private theorem load_size {w : ℕ} (p : Mid w) :
    (loadBit p).size ≤ 16*w+22 := by
  rcases p with p | ⟨k,j⟩
  · change 1 ≤ _; omega
  · exact sumWord_size_le false (inputWord false k.succ) (inputWord (decide (k = 1)) 2) 1
      (fun _ => le_rfl) (fun _ => le_rfl) j

private theorem merge_size (w : ℕ) : (merge (w := w)).size ≤ 90*w+25 := by
  have site := eqWord_size (rawWord (w := w) false 0) (rawWord true 0) (fun _ => le_rfl) (fun _ => le_rfl)
  have old := eqWord_size (sumWord (w := w) 0) (rawWord true 1) (fun _ => le_rfl) (fun _ => le_rfl)
  have source := eqWord_size (sumWord (w := w) 2) (rawWord true 3) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [merge,sameSource,flag,StatementCircuit.Expr.size]
  omega

private theorem output_size {w : ℕ} (p : Raw w) : (outputBit p).size ≤ 180*w+56 := by
  have hm := merge_size w
  rcases p with ⟨b,t | ⟨k,j⟩⟩
  · cases b <;> cases t <;> simp only [outputBit,flag,StatementCircuit.Expr.size] <;> omega
  · cases b
    · by_cases hk : k = 2 <;> simp [outputBit,hk,mux,rawWord,sumWord,StatementCircuit.Expr.size]
      omega
    · change 1 ≤ _; omega

end PairGate

/-- Gate count of both batches, including all the address adders and every output bit. -/
theorem pair_size_quadratic (w : ℕ) : (pair w).size ≤ 2000*(w+1)^2 := by
  open PairGate in
  have h := Frame.step_size_le (Frame.initial (id : Raw w → _)) loadBit _ load_size
  open PairGate in
  have hout := Frame.step_size_le (loaded w) outputBit _ output_size
  simp only [PairGate.Mid,PairGate.Raw,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Frame.initial_size,zero_add] at h hout
  change (PairGate.loaded w).size ≤ _ at h
  change (pair w).size ≤ _ at hout
  exact hout.trans ((Nat.add_le_add_right h _).trans (by nlinarith))

/-- The per-pair bound used for the sparse multi-row folding network. -/
theorem pair_size (w : ℕ) : (pair w).size ≤ 20000*(w+1)^3 := by
  exact (pair_size_quadratic w).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (Nat.succ_pos w) (by decide)))

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPair
section
/-! # Observable correctness of the two-fragment coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open PairGate

variable {w : ℕ}

private theorem saved (x : Raw w → Bool) (p : Raw w) : (loaded w).eval x (.inl p) = x p := by
  simp [loaded,loadBit,StatementCircuit.Expr.eval]

private theorem identity_of_false (x : Raw w → Bool) (hm : merge.eval ((loaded w).eval x) = false) :
    (pair w).eval x = x := by
  funext ⟨b,c⟩
  cases b <;> rcases c with f | ⟨k,j⟩
  · cases f <;> simp [pair,outputBit,StatementCircuit.Expr.eval,saved]
  · by_cases h : k = 2 <;> simp [pair,outputBit,h,mux_eval,hm,rawWord,StatementCircuit.Expr.eval,saved]
  · cases f <;> simp [pair,outputBit,flag,hm,StatementCircuit.Expr.eval,saved]
  · simp [pair,outputBit,StatementCircuit.Expr.eval,saved]

private theorem joined_width (x : Raw w → Bool) (hm : merge.eval ((loaded w).eval x) = true)
    (fits : word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 < 2^w) :
    word (fun j => (pair w).eval x (false,j)) 2 =
      word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 := by
  have hs := sum_value x (1 : Fin 3) (by simpa using fits)
  simp only [decide_true] at hs
  simp only [word,pair,Frame.step_eval,outputBit,ite_true,mux_eval,hm]
  exact hs

private theorem identity_absorb {l r : Column w → Bool}
    (h : ¬ (l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r))) :
    absorb (read l) (read r) = (read l,read r) := by
  cases hl : l (.inl false) <;> cases hr : r (.inl false) <;> simp_all [absorb,read]

/-- For every pair of in-bounds enabled descriptors, the circuit returns the exact
joined interval in its left slot and clears its right slot precisely when the two
partial translations continue. -/
theorem pair_spec (w : ℕ) : PairSpec (pair w) := by
  intro x fits
  let l : Column w → Bool := fun j => x (false,j)
  let r : Column w → Bool := fun j => x (true,j)
  let z := (pair w).eval x
  change (read (fun j => z (false,j)),read (fun j => z (true,j))) = absorb (read l) (read r)
  have test := merge_iff x fits
  change _ ↔ l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r) at test
  cases hm : merge.eval ((loaded w).eval x) with
  | false =>
    have neg := mt test.mpr (by simp [hm])
    have h := identity_of_false x hm
    change z = x at h
    rw [h]
    exact (identity_absorb neg).symm
  | true =>
    obtain ⟨hl,hr,hc⟩ := test.mp hm
    have hb := fits true (parseRow r) (by change parseRow r ∈ read r; simp [read,hr])
    have hw := (Parsed.join_fits hc hb).1
    change word l 1 + (word l 2 + word r 2) < 2^w at hw
    have width := joined_width x hm (by change word l 2 + word r 2 < _; omega)
    have field (k : Fin 4) (h : k ≠ 2) : word (fun j => z (false,j)) k = word l k := by
      simp [z,pair,word,outputBit,h,rawWord,StatementCircuit.Expr.eval,saved,l]
    have enabled (t : Bool) : z (false,.inl t) = l (.inl t) := by
      cases t <;> simp [z,pair,outputBit,StatementCircuit.Expr.eval,saved,l]
    have disabled : z (true,.inl false) = false := by
      simp [z,pair,outputBit,hm,StatementCircuit.Expr.eval]
    change word (fun j => z (false,j)) 2 = word l 2 + word r 2 at width
    simp only [read,enabled,disabled,hl,hr,ite_true,Bool.false_eq_true,ite_false,absorb,hc]
    simp only [parseRow,Parsed.join,enabled,field 0 (by decide),field 1 (by decide),field 3 (by decide),width]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentScan
section
/-! # Sparse right-to-left coalescing of adjacent physical intervals

Only the first two slots of a suffix are updated. The whole older suffix
passes through on its existing wires, so each new position charges one
two-fragment circuit regardless of the number of physical lanes it spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))
local notation3 "Joint" => Pin (n+2) w ⊕ Pin (n+1) w

private def pairInput (z : Bool × Column w) : Joint :=
  if z.1 then .inr (0,z.2) else .inl (0,z.2)

private def deliver (z : Pin (n+2) w) : Joint ⊕ (Bool × Column w) :=
  Fin.cases (.inr (false,z.2))
    (fun i => Fin.cases (.inr (true,z.2)) (fun k => .inl (.inr (k.succ,z.2))) i) z.1

/-- Add one raw fragment at the left of a previously coalesced physical suffix. -/
noncomputable def advance (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) :
    Frame (Pin (n+2) w) (Pin (n+2) w) :=
  let past := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  let edge := p.subst (Frame.initial (pairInput (n := n)))
  (edge.withInput.select deliver).subst past.withInput

/-- Each physical sparse position charges one pair of interval headers. -/
noncomputable def scan : (n : ℕ) → Frame (Pin n w) (Pin n w)
  | 0 => Frame.initial id
  | 1 => Frame.initial id
  | n+2 => advance p (scan (n+1))

/-- The coalescing pass uses at most one local pair circuit per reserved fragment. -/
theorem scan_size (n : ℕ) : (scan p n).size ≤ n*p.size := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    cases n with
    | zero => simp [scan]
    | succ n =>
      calc
        _ = (scan p (n+1)).size+p.size := by simp only [scan,advance,Frame.subst_size,Frame.initial_size,
          Frame.select_size,Frame.withInput_size,Nat.zero_add]
        _ ≤ (n+1)*p.size+p.size := Nat.add_le_add_right ih _
        _ = _ := (Nat.succ_mul (n+1) p.size).symm

/-- Remove the leftmost physical slot by fixed input wiring. -/
def tail (x : Pin (n+1) w → Bool) : Pin n w → Bool := fun z => x (z.1.succ,z.2)

/-- The decoded chronological input splits at the first reserved slot. -/
theorem list_cons (x : Pin (n+1) w → Bool) :
    list x = (read (fun j => x (0,j))).toList ++ list (tail x) := by
  simp only [list,List.finRange_succ,List.filterMap_cons,List.filterMap_map,Function.comp_def]
  cases h : x (0,.inl false) <;> simp [active,read,h,tail,parse] <;> rfl

private def input (x : Pin (n+2) w → Bool) (y : Pin (n+1) w → Bool) : Bool × Column w → Bool :=
  fun z => if z.1 then y (0,z.2) else x (0,z.2)

private theorem advance_bit (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) (x : Pin (n+2) w → Bool) :
    let y := prior.eval (tail x)
    let joined := p.eval (input x y)
    ∀ i : Fin (n+2), ∀ j, (advance p prior).eval x (i,j) =
      Fin.cases (joined (false,j)) (fun k => Fin.cases (joined (true,j)) (fun r => y (r.succ,j)) k) i := by
  intro y joined i j
  let f := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  have prev (r : Pin (n+1) w) : f.eval x r = y r := by
    have eqn : (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2))).eval x = tail x :=
      funext (Frame.initial_eval _ _)
    exact (Frame.subst_eval ..).trans (congrArg (fun a => prior.eval a r) eqn)
  have dat : (Frame.initial (pairInput (w := w) (n := n))).eval (f.withInput.eval x) = input x y := by
    funext z
    rcases z with ⟨b,j⟩
    cases b <;> simp [pairInput,input,Frame.initial_eval,prev]
  have bit (b : Bool) : (p.subst (Frame.initial (pairInput (n := n)))).eval (f.withInput.eval x) (b,j) =
      joined (b,j) := by rw [Frame.subst_eval,dat]
  rw [advance,Frame.subst_eval]
  change ((p.subst (Frame.initial (pairInput (n := n)))).withInput.select deliver).eval (f.withInput.eval x) (i,j) = _
  induction i using Fin.cases with
  | zero => simpa only [deliver,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit false
  | succ i =>
    induction i using Fin.cases with
    | zero => simpa only [deliver,Fin.cases_succ,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit true
    | succ r => simpa only [deliver,Fin.cases_succ,Frame.select_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr] using prev (r.succ,j)

/-- True sparse rows occupy a prefix of the sorted physical array. -/
def Compact {n w : ℕ} (x : Pin n w → Bool) : Prop :=
  ∀ i j : Fin n, i ≤ j → active x j = true → active x i = true

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end
