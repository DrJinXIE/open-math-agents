-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0275
import OAI.Fused.B0145
import OAI.Fused.B0180x1
import OAI.Fused.B0115
import OAI.Fused.B0276
import OAI.Fused.B0264
import OAI.Fused.B0273
import OAI.Fused.B0121
import OAI.Fused.B0274
import OAI.Fused.B0084x0

-- SOURCE OAI.Computability.BorderVNP.CrossingRankFrame
section
/-!
# A polynomial-size Boolean verifier for the occupation-state code

A layer for the next occupied mode updates the rank and validity at every residual
budget. The precomputed selectedValue-or-exclude counts are circuit constants. The circuit
returns the full binary rank as well as the validity bit needed when intermediate
states are guessed instead of decoded.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open Lemmata.FockCircuits (doubledEnergy)

/-- One input bit per available mode. -/
def occupancy {E : ℕ} (x : Fin E → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin E => x i)).map Fin.valEmbedding

private def inputBit {E : ℕ} (x : Fin E → Bool) (i : ℕ) : Bool :=
  if hi : i < E then x ⟨i,hi⟩ else false

private def prefixMask {E : ℕ} (x : Fin E → Bool) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun i => inputBit x i)

private theorem prefix_succ {E : ℕ} (x : Fin E → Bool) (t : ℕ) :
    prefixMask x (t+1) = if inputBit x t then insert t (prefixMask x t) else prefixMask x t := by
  simp [prefixMask, Finset.range_add_one, Finset.filter_insert]

private theorem pivot_not_mem {E : ℕ} (x : Fin E → Bool) (t : ℕ) : t ∉ prefixMask x t := by
  simp [prefixMask]

private theorem prefix_full {E : ℕ} (x : Fin E → Bool) : prefixMask x E = occupancy x := by
  ext j
  simp only [prefixMask, occupancy, Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hj, hx⟩
    exact ⟨⟨j,hj⟩, by simpa [inputBit, hj] using hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, by simpa [inputBit] using hi⟩

private abbrev Wires (E : ℕ) := Fin E ⊕ Fin (2*E+1) × Option (Fin (E+1))

private def initialExpr (E : ℕ) : Wires E → Expr (Fin E)
  | .inl i => .input i
  | .inr (_, none) => .const true
  | .inr (_, some _) => .const false

private def targetBudget {E : ℕ} (t : ℕ) (b : Fin (2*E+1)) : Fin (2*E+1) :=
  ⟨b.val - (2*t+1), (Nat.sub_le ..).trans_lt b.isLt⟩

private def readBit {E : ℕ} (b : Fin (2*E+1)) (j : ℕ) : Expr (Wires E) :=
  if hj : j < E+1 then .input (.inr (b,some ⟨j,hj⟩)) else .const false

private def layer (E t : ℕ) : Wires E → Expr (Wires E)
  | .inl i => .input (.inl i)
  | .inr (b,j) => if ht : t < E then
      let chosen := Expr.input (.inl ⟨t,ht⟩)
      let selectedValue := match j with
        | none => if 2*t+1 ≤ b.val then .input (.inr (targetBudget t b, none)) else .const false
        | some bit => addConstBit (readBit (targetBudget t b)) (count t b.val) bit.val
      Expr.mux chosen selectedValue (.input (.inr (b,j)))
    else .input (.inr (b,j))

private noncomputable def scan (E t : ℕ) : Frame (Fin E) (Wires E) :=
  ((Frame.initial id).step (initialExpr E)).steps (layer E) t

private theorem scan_eval {E : ℕ} (x : Fin E → Bool) (t : ℕ) (ht : t ≤ E) :
    (∀ i, (scan E t).eval x (.inl i) = x i) ∧
      (∀ b, (scan E t).eval x (.inr (b,none)) = decide (doubledEnergy (prefixMask x t) ≤ b.val)) ∧
      ∀ b j, (scan E t).eval x (.inr (b,some j)) = (rank t b.val (prefixMask x t)).testBit j.val := by
  induction t with
  | zero => simp [scan, initialExpr, prefixMask, doubledEnergy, rank, Expr.eval]
  | succ t ih =>
    have hlt : t < E := by omega
    obtain ⟨hinput, hvalid, hbits⟩ := ih hlt.le
    have hstep : scan E (t+1) = (scan E t).step (layer E t) := rfl
    refine ⟨fun i => by simp [hstep, layer, Expr.eval, hinput], ?_, ?_⟩
    · intro b
      rw [hstep, Frame.step_eval, layer, dite_eq_left hlt, Expr.eval_mux, Expr.eval, hinput, prefix_succ]
      have absent := pivot_not_mem x t
      cases hx : x ⟨t,hlt⟩
      · simpa [inputBit, hlt, hx, Expr.eval] using hvalid b
      · simp only [inputBit, hlt, dite_eq_left, hx, ↓reduceIte]
        rw [show doubledEnergy (insert t (prefixMask x t)) = 2*t+1 + doubledEnergy (prefixMask x t) by
          simp [doubledEnergy, Finset.sum_insert absent]]
        by_cases hb : 2*t+1 ≤ b.val
        · simp only [hb, ite_true, Expr.eval, hvalid, targetBudget]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        · simp [hb, Expr.eval]
          omega
    · intro b j
      rw [hstep, Frame.step_eval, layer, dite_eq_left hlt, Expr.eval_mux, Expr.eval, hinput, prefix_succ]
      have absent := pivot_not_mem x t
      cases hx : x ⟨t,hlt⟩
      · simpa [inputBit, hlt, hx, rank, absent, Expr.eval] using hbits b j
      · simp only [inputBit, hlt, dite_eq_left, hx, ↓reduceIte, rank, Finset.mem_insert_self,
          Finset.erase_insert absent]
        apply addConstBit_eval
        intro i hij
        have hi : i < E+1 := hij.trans_lt j.isLt
        simpa [readBit, hi, Expr.eval, targetBudget] using hbits (targetBudget t b) ⟨i,hi⟩

/-- The rank bits are little-endian. The additional high bit also tests as zero for every
admissible state since there are at most `2^E` possible masks. -/
noncomputable def rankFrame (E : ℕ) : Frame (Fin E) (Fin (E+1)) :=
  (scan E E).select (fun j => .inr (Fin.last (2*E), some j))

/-- The validity bit detects the energy constraint on guessed occupation masks. -/
noncomputable def validFrame (E : ℕ) : Frame (Fin E) Unit :=
  (scan E E).select (fun _ => .inr (Fin.last (2*E), none))

/-- Every binary rank bit agrees with the canonical indexing from the state table. -/
theorem rankFrame_eval (E : ℕ) (x : Fin E → Bool) (j : Fin (E+1)) :
    (rankFrame E).eval x j = (rank E (2*E) (occupancy x)).testBit j.val := by
  simpa [rankFrame, prefix_full] using (scan_eval x E le_rfl).2.2 (Fin.last (2*E)) j

/-- A guessed mask is accepted exactly when its doubled energy fits the cutoff. -/
theorem validFrame_eval (E : ℕ) (x : Fin E → Bool) :
    (validFrame E).eval x () = decide (doubledEnergy (occupancy x) ≤ 2*E) := by
  simpa [validFrame, prefix_full] using (scan_eval x E le_rfl).2.1 (Fin.last (2*E))

private theorem layer_size (E t : ℕ) (i : Wires E) : (layer E t i).size ≤ 4*E+17 := by
  rcases i with i | ⟨b, _ | j⟩
  · simp [layer, Expr.size]
  · by_cases ht : t < E <;> by_cases hb : 2*t+1 ≤ b.val <;> simp [layer, ht, hb, Expr.mux, Expr.size]
  · by_cases ht : t < E
    · have h := addConstBit_size (readBit (targetBudget t b)) (count t b.val) j.val
          (fun i => by by_cases hi : i < E+1 <;> simp [readBit, hi, Expr.size])
      simp [layer, ht, Expr.mux, Expr.size]
      omega
    · simp [layer, ht, Expr.size]

private theorem scan_size (E : ℕ) :
    (scan E E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) := by
  let L := Fintype.card (Wires E)
  have hL : L = E+(2*E+1)*(E+2) := by simp [L, Nat.add_assoc]
  have hi := Frame.step_size_le (Frame.initial (id : Fin E → Fin E)) (initialExpr E) 1
    (fun i => by rcases i with i | ⟨_, _ | _⟩ <;> simp [initialExpr, Expr.size])
  have h := Frame.steps_size_le ((Frame.initial id).step (initialExpr E)) (layer E) E (4*E+17)
    (fun t _ i => layer_size E t i)
  simp only [Frame.initial_size, zero_add, Nat.mul_one] at hi
  change (scan E E).size ≤ _ at h
  calc
    _ ≤ L + E * (L * (4*E+17)) := h.trans (Nat.add_le_add_right hi _)
    _ = _ := by rw [hL]; ring

/-- The rank circuit is polynomial in the largest mode. Its gate bound includes every
residual budget and all of the adder bits, without a table indexed by occupation masks. -/
theorem rankFrame_size (E : ℕ) :
    (rankFrame E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) :=
  scan_size E

/-- The validity circuit is a selection from the same bounded gate array. -/
theorem validFrame_size (E : ℕ) :
    (validFrame E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) :=
  scan_size E

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingRankMasks
section
/-!
# Unique Boolean encodings of admissible intermediate states

Guessing the occupation bits and checking the energy introduces exactly one witness
per state. The rank outputs of the same circuit use the numbering of the fused cut,
so checking the final rank fixes that state without an additional multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits Lemmata.FockCircuits.Families

/-- Membership in the selected subset is precisely the bit at the corresponding mode. -/
theorem mem_occupancy {E : ℕ} (x : Fin E → Bool) (i : Fin E) :
    i.val ∈ occupancy x ↔ x i = true := by
  simp [occupancy, Finset.mem_map, ← Fin.ext_iff]

private theorem occupancy_indicator {E : ℕ} (S : EnergyState E) :
    occupancy (fun i : Fin E => decide (i.val ∈ S.val)) = S.val := by
  ext j
  by_cases hj : j < E
  · simpa only [decide_eq_true_eq] using
      mem_occupancy (fun i : Fin E => decide (i.val ∈ S.val)) ⟨j,hj⟩
  · have hs := Finset.mem_powerset.mp
        (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property
    have hout : j ∉ S.val := fun hin => hj (Finset.mem_range.mp (hs hin))
    simp [occupancy, Finset.mem_map, hout]
    intro i _ hi
    exact hj (hi ▸ i.isLt)

/-- Masks surviving the Boolean verifier. -/
abbrev ValidMask (E : ℕ) := {x : Fin E → Bool // (validFrame E).eval x () = true}

/-- A checked occupation mask and an admissible state are interchangeable, including
at energy zero. No unused or noncanonical mask represents a second copy of a state. -/
noncomputable def validMaskEquiv (E : ℕ) : ValidMask E ≃ EnergyState E where
  toFun x := ⟨occupancy x.val, mem_fullCutoff.mpr
    (by simpa only [validFrame_eval, decide_eq_true_eq] using x.property)⟩
  invFun S := ⟨fun i => decide (i.val ∈ S.val), by
    rw [validFrame_eval, decide_eq_true_eq]
    rw [occupancy_indicator]; exact mem_fullCutoff.mp S.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [mem_occupancy]
  right_inv S := Subtype.ext (occupancy_indicator S)

/-- Rank bits of every surviving guess use the canonical occupation-state ordinal. -/
theorem rankFrame_validMask (E : ℕ) (x : ValidMask E) (j : Fin (E+1)) :
    (rankFrame E).eval x.val j = (energyStateEquiv E (validMaskEquiv E x)).val.testBit j.val :=
  rankFrame_eval E x.val j

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionPolynomial
section
/-!
# Expanding a fused side polynomial by its signed local paths

The terminal words, mode labels and intermediate occupation masks may all
be guessed. The monomial selects their terminal words and the bridge word
determined by the modes and the final rank. This form avoids guessing any
unconstrained auxiliary bits on the bridge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing MvPolynomial

variable {m d p : ℕ}

/-- The external tensor entries with terminal and bridge groups in a single index set. -/
noncomputable def binarySideTensor (R : Type*) [CommRing R] (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) (a : (Fin d ⊕ Fin p) → Fin (2^m)) : R :=
  (binarySide w addr left b (a ∘ Sum.inl) (a ∘ Sum.inr) : R)

/-- Each terminal or bridge word chooses one variable in its own group. -/
noncomputable def sideMonomial (R : Type*) [CommRing R] (x : Fin d → Fin (2^m))
    (u : Fin p → Fin (2^m)) : MvPolynomial ((Fin d ⊕ Fin p) × Fin (2^m)) R :=
  (∏ i, X (Sum.inl i,x i)) * ∏ i, X (Sum.inr i,u i)

private theorem sum_extend_coeff {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (e : I ↪ J) (a : I → ℤ) (g : J → R) :
    (∑ j, ((Function.extend e a (fun _ => 0) j : ℤ) : R) * g j) =
      ∑ i, (a i : R) * g (e i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
  · intro j _ hj
    have h : ¬ ∃ i, e i = j := by simpa using hj
    simp only [Function.extend_apply' _ _ _ h, Int.cast_zero, zero_mul]

/-- Product of signed local entries for one complete assignment of all the
state cuts, including the state whose rank is transmitted. -/
noncomputable def chainWeight (w : WireStates (leastEnergy m) (2^m)) (left : Bool)
    (b : Fin d → Bool) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (z : (i : Fin (d+1)) → Fin (stateCountAt (i.val * leastEnergy m))) : ℤ :=
  ∏ i : Fin d, sideFactor (numberedStep w rankedStates i.val) left
    (b i.rev) (x i.rev) (j i.rev) (z i.castSucc) (z i.succ)

/-- The fused side polynomial is exactly the sum of signed path weights times
the monomials emitted by those paths. Occupation states remain shared between
adjacent factors. The transmitted state is the last one. -/
theorem binarySide_polynomial (R : Type*) [CommRing R] (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) :
    sidePolynomial (binarySideTensor R w addr left b) =
    ∑ x : Fin d → Fin (2^m), ∑ j : Fin d → Fin (2*leastEnergy m),
      ∑ z : (i : Fin (d+1)) → Fin (stateCountAt (i.val * leastEnergy m)),
        (chainWeight w left b x j z : MvPolynomial _ R) *
          sideMonomial R x (binaryBridge addr (j,z (Fin.last d))) := by
  classical
  rw [sidePolynomial]
  let term (a : (Fin d ⊕ Fin p) → Fin (2^m)) : MvPolynomial _ R :=
    C (binarySideTensor R w addr left b a) * ∏ i, X (i, a i)
  let A := Fin d ⊕ Fin p → Fin (2^m)
  have allInputs : @Finset.univ A (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a=b))
      (instFintypeSum _ _) (fun _ => Fin.fintype _)) = (Finset.univ : Finset A) := by
    ext a
    simp
  rw [allInputs]
  change ∑ a, term a = _
  rw [← (Equiv.sumArrowEquivProdArrow (Fin d) (Fin p) (Fin (2^m))).symm.sum_comp term,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let e := Function.Embedding.mk _ (binaryBridge_injective addr)
  have hsum : (∑ u : Fin p → Fin (2^m),
      (binarySide w addr left b x u : MvPolynomial _ R) * sideMonomial R x u) =
      ∑ v, (fusedSide (numberedStep w rankedStates) left d b x v.1 v.2 : MvPolynomial _ R) *
        sideMonomial R x (binaryBridge addr v) :=
    sum_extend_coeff e _ _
  simp only [term, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, binarySideTensor,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type, map_intCast]
  rw [show (∑ u : Fin p → Fin (2^m), (binarySide w addr left b x u : MvPolynomial _ R) *
    ((∏ i, X (Sum.inl i, x i)) * ∏ i, X (Sum.inr i,u i))) = _ from hsum,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [← (Fin.snocEquiv (fun i : Fin (d+1) => Fin (stateCountAt (i.val * leastEnergy m)))).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [fusedSide_paths, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [chainWeight, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionWitnesses
section
/-!
# Product of the local signed crossing verifiers

A global witness contains one path for each crossing. Adjacent verifiers
read the same occupation mask. Their signed weights multiply, and the sum
over their private choices gives the product of the local table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.Crossing MvPolynomial

/-- Local verifier for each factor in the orientation and side in question. -/
abbrev Checkers {m d : ℕ} (w : WireStates (leastEnergy m) (2^m)) (left : Bool)
    (b : Fin d → Bool) := ∀ i : Fin d, Checker w (i.val * leastEnergy m) (!(b i.rev))
      (if b i.rev then left else !left)

/-- The ordinal of a checked occupancy mask under the include-or-exclude ranking. -/
noncomputable def maskIndex (E : ℕ) : StateIndex.ValidMask E ≃ Fin (stateCountAt E) :=
  (StateIndex.validMaskEquiv E).trans (StateIndex.energyStateEquiv E)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- One occupation mask at each energy boundary, including the last state on the cut. -/
abbrev States (d H : ℕ) := (i : Fin (d+1)) → StateIndex.ValidMask (i.val * H)

/-- All private local guesses, kept in separate bit blocks. -/
abbrev LocalGuesses (f : Checkers w left b) := (i : Fin d) → Fin (f i).guesses → Bool

/-- Query bits for a single stage of the chain. -/
noncomputable def stageQuery (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) : Query (2^m) (leastEnergy m) (i.val * leastEnergy m) → Bool :=
  queryBits (x i.rev) (j i.rev) (StateIndex.validMaskEquiv _ (v i.castSucc))
    (nextState rankedStates i.val (leastEnergy m) (maskIndex _ (v i.succ)))

/-- Signed Boolean outputs of one local path, with shared occupancy inputs. -/
noncomputable def stageFlags (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m))
    (a : LocalGuesses f) (i : Fin d) : Bool → Bool :=
  (f i).frame.eval (Sum.elim (stageQuery i x j v) (a i))

/-- The signed value of the whole witness is the product of the local signed values. -/
noncomputable def pathSign (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) (a : LocalGuesses f) : ℤ :=
  ∏ i, signValue (stageFlags f x j v a i)

private theorem sum_paths (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) :
    ∑ a : LocalGuesses f, pathSign f x j v a =
      chainWeight w left b x j (fun i => maskIndex _ (v i)) := by
  rw [chainWeight]
  simp only [pathSign, stageFlags]
  rw [← Fintype.prod_sum (fun (i : Fin d) (a : Fin (f i).guesses → Bool) =>
    signValue ((f i).frame.eval (Sum.elim (stageQuery i x j v) a)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [sideFactor_numbered]
  simp only [stageQuery, Checker.correct, rankedStates, maskIndex,
    Fin.val_castSucc, Fin.val_succ, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The fused side polynomial is the weighted sum of the explicitly indexed
terminal words, mode labels, admissible masks and local Boolean witnesses. -/
theorem polynomial_signed_paths (R : Type*) [CommRing R] (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    sidePolynomial (binarySideTensor R w addr left b) =
    ∑ x : Fin d → Fin (2^m), ∑ j : Fin d → Fin (2*leastEnergy m),
      ∑ v : States d (leastEnergy m), ∑ a : LocalGuesses f,
        (pathSign f x j v a : MvPolynomial _ R) *
          sideMonomial R x (binaryBridge addr (j,maskIndex _ (v (Fin.last d)))) := by
  rw [binarySide_polynomial]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  let e := Equiv.piCongrRight (fun i : Fin (d+1) => maskIndex (i.val * leastEnergy m))
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, ← Int.cast_sum, sum_paths]
  rfl

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionVerifierInput
section
/-!
# Bit blocks of the full side verifier

There is a block for each terminal word, padded mode code, occupation mask
and private path. The good assignments have a unique encoding. Rejecting
other mode codes or invalid occupation masks therefore preserves the
multiplicity of the full signed path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Coordinates of the bit assignment passed to all of the circuit blocks. -/
abbrev Raw (f : Checkers w left b) :=
  (Fin d × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 (2*leastEnergy m))) ⊕
    (Σ i : Fin (d+1), Fin (i.val * leastEnergy m)) ⊕ (Σ i : Fin d, Fin (f i).guesses)

/-- All typed inputs and witnesses of the signed path sum. -/
abbrev Data (f : Checkers w left b) := (Fin d → Fin (2^m)) ×
  (Fin d → Fin (2*leastEnergy m)) × States d (leastEnergy m) × LocalGuesses f

/-- Terminal words, padded mode words, occupation masks and private witnesses written into the shared input. -/
noncomputable def encode (f : Checkers w left b) (g : Data f) : Raw f → Bool :=
  Sum.elim (fun t => RAMSerialization.wordBits m (g.1 t.1) t.2)
    (Sum.elim (fun t => RAMSerialization.wordBits _ ((g.2.1 t.1).castLE (Nat.le_pow_clog Nat.one_lt_two _)) t.2)
      (Sum.elim (fun t => (g.2.2.1 t.1).val t.2) (fun t => g.2.2.2 t.1 t.2)))

/-- Read the terminal words from a supplied bit assignment. -/
noncomputable def readTerm (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) : Fin (2^m) :=
  (RAMSerialization.wordBits m).symm (fun k => r (.inl (i,k)))

/-- Read the padded mode code. The range test enforces the published mode bound. -/
noncomputable def readMode (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) :
    Fin (2 ^ Nat.clog 2 (2*leastEnergy m)) :=
  (RAMSerialization.wordBits _).symm (fun k => r (.inr (.inl (i,k))))

/-- The state mask at one boundary of the chain. -/
def readState (f : Checkers w left b) (r : Raw f → Bool) (i : Fin (d+1)) (k : Fin (i.val * leastEnergy m)) :
    Bool := r (.inr (.inr (.inl ⟨i,k⟩)))

/-- Private path bits of one stage. -/
def readPath (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) (k : Fin (f i).guesses) :
    Bool := r (.inr (.inr (.inr ⟨i,k⟩)))

@[simp] theorem readTerm_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readTerm f (encode f g) i = g.1 i := by simp [readTerm, encode]

@[simp] theorem readMode_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readMode f (encode f g) i = (g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _) := by
  simp [readMode, encode]

@[simp] theorem readState_encode (f : Checkers w left b) (g : Data f) (i : Fin (d+1)) :
    readState f (encode f g) i = (g.2.2.1 i).val := rfl

@[simp] theorem readPath_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readPath f (encode f g) i = g.2.2.2 i := rfl

/-- No two assignments of the typed tensor path give the same bit pattern. -/
theorem encode_injective (f : Checkers w left b) : Function.Injective (encode f) := by
  intro g g' h
  apply Prod.ext
  · funext i
    simpa using congrArg (fun r => readTerm f r i) h
  apply Prod.ext
  · funext i
    apply Fin.ext
    simpa using congrArg (fun r => (readMode f r i).val) h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    simpa using congrArg (fun r => readState f r i) h
  · funext i
    simpa using congrArg (fun r => readPath f r i) h

/-- Legal raw assignments use valid modes and satisfy every local energy cutoff. -/
def legal (f : Checkers w left b) (r : Raw f → Bool) : Prop :=
  (∀ i, (readMode f r i).val < 2*leastEnergy m) ∧
    ∀ i, (StateIndex.validFrame (i.val * leastEnergy m)).eval (readState f r i) () = true

/-- Testing mode ranges and energies gives precisely the image of the typed encoding. -/
theorem legal_iff (f : Checkers w left b) (r : Raw f → Bool) :
    legal f r ↔ r ∈ Set.range (encode f) := by
  constructor
  · rintro ⟨hm, hs⟩
    let g : Data f := ⟨readTerm f r, fun i => ⟨(readMode f r i).val, hm i⟩,
      fun i => ⟨readState f r i, hs i⟩, readPath f r⟩
    refine ⟨g, ?_⟩
    funext t
    rcases t with ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩
    · simp [g, encode, readTerm]
    · have e : ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) = readMode f r i := Fin.ext rfl
      simp [encode, e, readMode]
    · rfl
    · rfl
  · rintro ⟨g,rfl⟩
    exact ⟨fun i => by simp,
      fun i => by simpa using (g.2.2.1 i).property⟩

private theorem next_occupancy_cast {E E' : ℕ} (h : E = E') (v : StateIndex.ValidMask E) :
    (rankedStates E' (Fin.cast (congrArg stateCountAt h) (maskIndex E v))).val =
      StateIndex.occupancy v.val := by
  cases h
  simp [rankedStates, maskIndex, StateIndex.validMaskEquiv]

/-- Canonical input bits read by the mode verifier at its lower-energy boundary. -/
theorem stageQuery_old (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inl k))) = (v i.castSucc).val k := by
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy _ _)

/-- Canonical input bits read by the mode verifier at the shared upper-energy boundary. -/
theorem stageQuery_next (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m + leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inr k))) =
      (v i.succ).val (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm) := by
  change decide (k.val ∈ (rankedStates _ (Fin.cast _ (maskIndex _ (v i.succ)))).val) = _
  refine (congrArg (fun S : Finset ℕ => decide (k.val ∈ S))
    (next_occupancy_cast (Nat.succ_mul i.val (leastEnergy m)) (v i.succ))).trans ?_
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy (v i.succ).val
    (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm))

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionFlags
section
/-!
# Physical output flags for a fused crossing side

A shared dynamic-programming circuit ranks the final occupation mask. Fixed wires place
these bits and the mode fields into the bridge blocks, filling unused positions with
zero. A binary equality test for each label gives the actual one-hot output used by the
weighted coefficient verifier. The additional validity flag rejects unused mode codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionFlags

open VPVNP
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Terminal bit fields, raw mode fields, and the final occupation mask. -/
abbrev EncodedInput (d m a E : ℕ) := (Fin d × Fin m) ⊕ (Fin d × Fin a) ⊕ Fin E

/-- A one-hot indicator for each port value and one check on all mode fields. -/
abbrev Output (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Unit

variable {d p m M E : ℕ}
local notation "Raw" => EncodedInput d m (Nat.clog 2 M) E
local notation "Ranked" => Raw ⊕ Fin (E+1)
local notation "Bus" => ((Fin d ⊕ Fin p) × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 M))

/-- Physical bit representation of a legal terminal/mode tuple and final mask. -/
def encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M) (v : StateIndex.ValidMask E) : Raw → Bool :=
  Sum.elim (fun ib => (x ib.1).val.testBit ib.2.val)
    (Sum.elim (fun ib => (j ib.1).val.testBit ib.2.val) v.val)

private theorem rankWidth (E : ℕ) : Nat.clog 2 (stateCountAt E) ≤ E+1 := by
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  rw [stateCountAt, ← StateIndex.count_eq_cutoff]
  exact (StateIndex.count_bound _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

private noncomputable def rankWires : Frame Raw Ranked :=
  ((StateIndex.rankFrame E).subst (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw))).withInput

private def fieldExpr (b : CutBit d M (stateCountAt E)) : Expr Ranked :=
  match b with
  | .inl ib => .input (.inl (.inr (.inl ib)))
  | .inr i => .input (.inr (i.castLE (rankWidth E)))

variable (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)

private noncomputable def busExpr : Bus → Expr Ranked
  | .inl (.inl i, b) => .input (.inl (.inl (i,b)))
  | .inl (.inr i, b) => Function.extend addr fieldExpr (fun _ => .const false) (i,b)
  | .inr ib => .input (.inl (.inr (.inl ib)))

private noncomputable def busFrame : Frame Raw Bus := rankWires.step (busExpr addr)

private def outputExpr : Output d p m → Expr Bus
  | .inl (i,z) => OracleBinaryTarget.expr (fun b => .inl (i,b)) z.val
  | .inr _ => modeValidity (fun i b => .inr (i,b))

/-- The shared frame producing the physical labels for the output monomial. -/
noncomputable def frame : Frame Raw (Output d p m) := (busFrame addr).step outputExpr

private theorem field_eval (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (b : CutBit d M (stateCountAt E)) :
    (fieldExpr b).eval (rankWires.eval (encoded x j v)) =
      cutValueBit (j,FusionStage.maskIndex E v) b := by
  cases b with
  | inl ib => simp [fieldExpr, rankWires, Expr.eval, encoded, cutValueBit]
  | inr i =>
    have h : (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw)).eval (encoded x j v) =
        v.val := by funext k; simp [encoded]
    simp only [fieldExpr, rankWires, Expr.eval, Frame.withInput_eval_inr, Frame.subst_eval, h,
      StateIndex.rankFrame_validMask, FusionStage.maskIndex, cutValueBit, Equiv.trans_apply, Fin.val_castLE]

private theorem bus_port (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (b : Fin m) :
    (busFrame addr).eval (encoded x j v) (.inl (i,b)) =
      ((Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v))) i).val.testBit b.val := by
  cases i with
  | inl i => simp [busFrame, busExpr, rankWires, Expr.eval, encoded]
  | inr i =>
    simp only [busFrame, Frame.step_eval, busExpr, Sum.elim_inr]
    by_cases h : (i,b) ∈ Set.range addr
    · obtain ⟨c,hc⟩ := h
      have hw := binaryBridge_bit addr (j,FusionStage.maskIndex E v) c
      rw [hc] at hw
      rw [← hc, addr.injective.extend_apply, field_eval, hw]
    · rw [Function.extend_apply' _ _ _ h, binaryBridge_unused _ _ _ h]
      rfl

/-- Each legal encoding lights precisely the selected terminal or bridge label. -/
theorem frame_flag (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (z : Fin (2^m)) :
    (frame addr).eval (encoded x j v) (.inl (i,z)) =
      decide (Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i = z) := by
  rw [frame, Frame.step_eval, outputExpr]
  let u := Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i
  simpa only [Fin.ext_iff] using OracleBinaryTarget.expr_eval (fun b => Sum.inl (i,b)) z.val u.val
    u.isLt ((busFrame addr).eval (encoded x j v)) (bus_port addr x j v i)

/-- The validity output reads the original physical mode fields even on arbitrary masks. -/
theorem frame_modeValid (u : Raw → Bool) :
    (frame addr).eval u (.inr ()) = true ↔
      ∀ i : Fin d, (decoded (fun b => u (.inr (.inl (i,b))))).val < M := by
  rw [frame, Frame.step_eval, outputExpr, modeValidity_eval]
  simp [busFrame, busExpr, rankWires, Function.comp_def, Expr.eval]

/-- Every canonical mode tuple passes the validity output. -/
theorem frame_valid_encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) : (frame addr).eval (encoded x j v) (.inr ()) = true := by
  apply (frame_modeValid addr _).mpr
  intro i
  let y : Fin (2 ^ Nat.clog 2 M) := ⟨(j i).val, (j i).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two M)⟩
  have he : (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val) = RAMSerialization.wordBits _ y :=
    funext (fun b => LiveHeader.testBit_wordBits y b)
  change (decoded (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val)).val < M
  rw [he, decoded, Equiv.symm_apply_apply]
  exact (j i).isLt

/-- Explicit polynomial gate bound, including the shared state-ranking circuit, the physical
bit wiring, all one-hot equality tests, and the rejection of unused mode codes. -/
theorem frame_size :
    (frame addr).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) +
      ((d+p)*m + d*Nat.clog 2 M) +
      ((d+p)*2^m+1) * (m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2) := by
  have hwire (i : Bus) : (busExpr addr i).size ≤ 1 := by
    rcases i with ⟨i|i,b⟩ | ib
    · rfl
    · by_cases he : (i,b) ∈ Set.range addr
      · obtain ⟨c,hc⟩ := he
        simp only [busExpr, ← hc, addr.injective.extend_apply]
        cases c <;> rfl
      · simp only [busExpr, Function.extend_apply' _ _ _ he, Expr.size, le_rfl]
    · rfl
  have hbus := Frame.step_size_le rankWires (busExpr addr) 1 hwire
  have hr := StateIndex.rankFrame_size E
  have hsize (i : Output d p m) : (outputExpr (M := M) i).size ≤
      m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2 := by
    rcases i with ⟨i,z⟩ | ⟨⟩
    · exact (OracleBinaryTarget.expr_size_le _ _).trans (by omega)
    · exact (modeValidity_size _).trans (by omega)
  have hout := Frame.step_size_le (busFrame addr) outputExpr _ hsize
  simp only [rankWires, Frame.withInput_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_one] at hbus
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at hout
  exact hout.trans (Nat.add_le_add_right (hbus.trans (Nat.add_le_add_right hr _)) _)

end Crossing.FusionFlags

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCoefficientFrame
section
/-!
# Boolean circuits for the scalar part of the crossing modes

The mode, the two endpoint energies and the source grade have polynomially many possible
values. One lookup enforces the energy shift and supplies the integer mark coefficient
or the bare orientation sign. The exterior-state paths are supplied by the word circuits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.CoefficientFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_eval parallel_size)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Integer contributed by positive and negative Boolean outputs. -/
def value (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- Multiply signed Boolean outputs by combining the like and unlike sign pairs. -/
noncomputable def times {X : Type*} [Fintype X] (f g : Frame X Bool) : Frame X Bool :=
  (parallel f g).step fun neg => .or (.and (.input (.inl false)) (.input (.inr neg)))
    (.and (.input (.inl true)) (.input (.inr (!neg))))

/-- Product law even if both output flags are true. -/
theorem times_value {X : Type*} [Fintype X] (f g : Frame X Bool) (x : X → Bool) :
    value ((times f g).eval x) = value (f.eval x) * value (g.eval x) := by
  simp only [times, value, Frame.step_eval, Expr.eval, parallel_eval, Sum.elim_inl, Sum.elim_inr,
    Bool.not_false, Bool.not_true]
  cases f.eval x false <;> cases f.eval x true <;> cases g.eval x false <;> cases g.eval x true <;> decide

/-- Number of additional gates needed to multiply two signed output pairs. -/
theorem times_size {X : Type*} [Fintype X] (f g : Frame X Bool) :
    (times f g).size ≤ f.size + g.size + 14 := by
  apply (Frame.step_size_le (parallel f g) _ 7 (fun _ => le_rfl)).trans
  simp

/-- A quadratic upper bound for every doubled energy in an `L`-mode Fock space. -/
abbrev cap (L : ℕ) := L * (2*L+1)

/-- Inputs to the scalar circuit, in the order mode, source, output and input masks. -/
abbrev Query (L W : ℕ) := Fin W ⊕ Fin L ⊕ Fin L ⊕ Fin L

/-- The three unary grade/energy indices of a scalar lookup. -/
abbrev Grades (L : ℕ) := Fin (cap L+1) × Fin (cap L+1) × Fin (cap L+1)

/-- Bits required for the scalar multiplicity. -/
abbrev bits (L W : ℕ) := W + cap L + 1

private def sourceWeight (marked : Bool) (i : ℕ) : ℕ := if marked then 2*i+1 else 1

private def grade {L : ℕ} (marked : Bool) (A : Index L) : ℕ :=
  ∑ i ∈ A.val, sourceWeight marked i

private theorem grade_le {L : ℕ} (marked : Bool) (A : Index L) : grade marked A ≤ cap L := by
  calc
    grade marked A ≤ ∑ _ ∈ A.val, (2*L+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp (Finset.mem_powerset.mp A.property hi)
      cases marked
      · simp [sourceWeight]
      · simp [sourceWeight]; omega
    _ ≤ _ := by
      have h := Finset.card_le_card (Finset.mem_powerset.mp A.property)
      simpa [cap] using Nat.mul_le_mul_right (2*L+1) h

private def scalar {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) : ℤ :=
  if (k.2.2.1.val : ℤ) - k.2.2.2.val = (if marked then shift W k.1 else -(shift W k.1)) then
    if marked then markCoefficient W k.2.1.val k.1 else (-1) ^ (k.2.1.val * (k.2.1.val-1) / 2)
  else 0

private theorem scalar_bound {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) :
    (scalar marked k).natAbs ≤ 2 ^ bits L W := by
  cases marked with
  | false =>
    simp only [scalar, Bool.false_eq_true, ite_false]
    split_ifs
    · simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ bits L W)
    · simp
  | true =>
    simp only [scalar, ite_true]
    split_ifs
    · simp only [markCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) (by have := k.2.1.isLt; unfold bits; omega))
    · simp

private abbrev Graded (L W : ℕ) := Fin W ⊕ Fin (cap L+1) ⊕ Fin (cap L+1) ⊕ Fin (cap L+1)

private abbrev Bus (L W : ℕ) := Graded L W ⊕ Fin (bits L W)

private noncomputable def energies (L W : ℕ) (marked : Bool) : Frame (Query L W) (Graded L W) := by
  exact parallel (Frame.initial Sum.inl) (parallel
    ((MaskCounter.counters (cap L) (fun i : Fin L => sourceWeight marked i)).subst
      (Frame.initial (fun i => Sum.inr (Sum.inl i)))) (parallel
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inl i)))))
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inr i)))))))

private def chooseAddress {L W : ℕ} (i : (Fin W × Grades L) ⊕ Fin (bits L W)) : Expr (Bus L W) :=
  match i with
  | .inl (r,a,i,j) => .and (.and (.input (.inl (.inl r))) (.input (.inl (.inr (.inl a)))))
      (.and (.input (.inl (.inr (.inr (.inl i))))) (.input (.inl (.inr (.inr (.inr j))))))
  | .inr j => .input (.inr j)

private noncomputable def addresses (L W : ℕ) (marked : Bool) :
    Frame (Query L W ⊕ Fin (bits L W)) ((Fin W × Grades L) ⊕ Fin (bits L W)) :=
  (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)).step chooseAddress

/-- The actual signed Boolean program for the scalar multiplying an operator entry. -/
noncomputable def frame (L W : ℕ) (marked : Bool) : Frame (Query L W ⊕ Fin (bits L W)) Bool :=
  (Lookup.frame (scalar (L := L) (W := W) marked) (bits L W)).subst (addresses L W marked)

/-- Assignment describing the selected mode and three Fock-space basis states. -/
def query {L W : ℕ} (r : Fin W) (A I J : Index L) : Query L W → Bool :=
  Sum.elim (fun s => decide (r = s)) (Sum.elim (MaskCounter.mask A)
    (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J)))

private def key {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : Fin W × Grades L :=
  (r, ⟨grade marked A, Nat.lt_succ_of_le (grade_le marked A)⟩,
    ⟨doubledEnergy I.val, Nat.lt_succ_of_le (grade_le true I)⟩,
    ⟨doubledEnergy J.val, Nat.lt_succ_of_le (grade_le true J)⟩)

private theorem grade_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    (energies L W marked).eval (query r A I J) =
      Sum.elim (fun s => decide (r = s)) (Sum.elim (fun a => decide (grade marked A = a.val))
        (Sum.elim (fun i => decide (doubledEnergy I.val = i.val)) (fun j => decide (doubledEnergy J.val = j.val)))) := by
  funext u
  rcases u with s | a | i | j
  · simp [energies, query]
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inl k))).eval (query r A I J) =
        MaskCounter.mask A := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.counters_eval, MaskCounter.total_index]
    rfl
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inl k)))).eval (query r A I J) =
        MaskCounter.mask I := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]
  · simp only [energies, parallel_eval, Sum.elim_inr, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inr k)))).eval (query r A I J) =
        MaskCounter.mask J := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]

private theorem addresses_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L)
    (x : Fin (bits L W) → Bool) :
    (addresses L W marked).eval (Sum.elim (query r A I J) x) =
      Sum.elim (fun t => decide (key marked r A I J = t)) x := by
  have he : (Frame.initial (Sum.inl : Query L W → Query L W ⊕ Fin (bits L W))).eval
      (Sum.elim (query r A I J) x) = query r A I J := funext (fun j => Frame.initial_eval _ _ j)
  funext u
  rcases u with ⟨s,a,i,j⟩ | k
  · simp [addresses, chooseAddress, Expr.eval, he, grade_eval, key, Prod.ext_iff, Fin.ext_iff, Bool.and_assoc]
  · simp [addresses, chooseAddress, Expr.eval]

/-- The scalar in the two energy-filtered operator modes. -/
def multiplier {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : ℤ :=
  if (doubledEnergy I.val : ℤ) - doubledEnergy J.val = (if marked then shift W r else -shift W r) then
    if marked then markCoefficient W (doubledEnergy A.val) r else dualSign A.val
  else 0

/-- Summing the signed scalar witnesses enforces exactly the energy shift, binomial mark,
or bare-state orientation sign used in the coefficient tables. -/
theorem frame_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ x : Fin (bits L W) → Bool, value ((frame L W marked).eval (Sum.elim (query r A I J) x)) =
      multiplier marked r A I J := by
  simp only [frame, value, Frame.subst_eval, addresses_eval]
  rw [Lookup.frame_sum _ _ _ (scalar_bound marked _)]
  cases marked <;> simp [scalar, key, multiplier, grade, sourceWeight, doubledEnergy, dualSign]

/-- Polynomial scalar circuit bound in the three energies, the mode address count and the
binary multiplicity width. -/
theorem frame_size (L W : ℕ) (marked : Bool) :
    (frame L W marked).size ≤
      3*((L+cap L+1) + L*((L+cap L+1)*8)) +
      (W*(cap L+1)^3+bits L W)*7 + 2*(W*(cap L+1)^3*(1+3*bits L W+3)+1) := by
  let c := (L+cap L+1) + L*((L+cap L+1)*8)
  have hs : (energies L W marked).size ≤ 3*c := by
    simp only [energies, parallel_size, Frame.initial_size, Frame.subst_size, Nat.zero_add]
    have h1 := MaskCounter.counters_size (cap L) (fun i : Fin L => sourceWeight marked i)
    have h2 := MaskCounter.counters_size (cap L) (fun i : Fin L => 2*i.val+1)
    change _ + (_ + _) ≤ 3*c
    change (MaskCounter.energy L).size ≤ c at h2
    change (MaskCounter.counters _ _).size ≤ c at h1
    omega
  have hc : Fintype.card (Fin W × Grades L) = W*(cap L+1)^3 := by
    simp only [Grades, Fintype.card_prod, Fintype.card_fin]
    ring
  have ha := Frame.step_size_le
    (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr))
    chooseAddress 7 (fun i => by cases i with
      | inl p => exact le_rfl
      | inr j => change 1 ≤ 7; decide)
  simp only [parallel_size, Frame.subst_size, Frame.initial_size, Nat.zero_add, Nat.add_zero,
    Fintype.card_sum, Fintype.card_fin, hc] at ha
  have hl := Lookup.frame_size (scalar (L := L) (W := W) marked) (bits L W)
  rw [hc] at hl
  change (addresses L W marked).size ≤ _ at ha
  rw [frame, Frame.subst_size]
  omega

end Crossing.Signed.CoefficientFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFactorChecker
section
/-!
# Wiring a local Fock-space coefficient verifier to a fused crossing

Terminal selectors decode the chosen wire state from a polynomial-size read-only table.
An old occupation mask is zero-extended to the common Fock space, the orientation fixes
the row and column, and invalid padded mode numbers suppress both output flags. The
reverse marked cut exchanges the two flags when its integral orientation sign is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.KernelWrapper

open Signed Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {q H E g : ℕ} (w : WireStates H q)

private abbrev Input (q H E g : ℕ) := FusionStage.Query q H E ⊕ Fin g

private noncomputable def rom (E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  Expr.disjoin (Finset.univ.toList.map fun a : Fin q =>
    if i.val ∈ (w.labels E a).val then .input (.inl (.inl a)) else .const false)

private theorem rom_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (rom w E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (w.labels E x) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [rom, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    MaskCounter.mask, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨a,rfl⟩, he⟩
    split_ifs at he with ha
    · have hax : a = x := of_decide_eq_true he
      exact hax ▸ ha
    · contradiction
  · intro h
    refine ⟨_, ⟨x,rfl⟩, ?_⟩
    rw [ite_eq_left h]
    simp [Expr.eval, FusionStage.queryBits]

private def oldBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  if h : i.val < E then .input (.inl (.inr (.inr (.inl ⟨i,h⟩)))) else .const false

private def newBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  .input (.inl (.inr (.inr (.inr i))))

private theorem oldBit_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (oldBit q H E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (cutoffEmbedding (Nat.le_add_right E H) old) i := by
  change _ = decide (i.val ∈ old.val)
  by_cases h : i.val < E
  · simp [oldBit, h, Expr.eval, FusionStage.queryBits]
  · have hs := Finset.mem_powerset.mp (cutoffEmbedding (E := E) le_rfl old).property
    have hn : i.val ∉ old.val := fun hm => h (Finset.mem_range.mp (hs hm))
    simp [oldBit, h, Expr.eval, hn]

private def newIndex (next : EnergyState (E+H)) : Index (E+H) := cutoffEmbedding le_rfl next
private def oldIndex (old : EnergyState E) : Index (E+H) := cutoffEmbedding (Nat.le_add_right E H) old

private noncomputable def inputs (E g : ℕ) (oldFirst : Bool) :
    CoefficientFrame.Query (E+H) w.weight ⊕ Fin g → Expr (Input q H E g)
  | .inr k => .input (.inr k)
  | .inl (.inl r) => .input (.inl (.inr (.inl (Fin.castLE w.weight_le r))))
  | .inl (.inr (.inl i)) => rom w E g i
  | .inl (.inr (.inr (.inl i))) => if oldFirst then oldBit q H E g i else newBit q H E g i
  | .inl (.inr (.inr (.inr i))) => if oldFirst then newBit q H E g i else oldBit q H E g i

private noncomputable def wired (E g : ℕ) (oldFirst : Bool) :
    Frame (Input q H E g) (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :=
  (Frame.initial id).step (inputs w E g oldFirst)

private theorem wired_eval (oldFirst : Bool) (x : Fin q) (j : Fin (2*H)) (hj : j.val < w.weight)
    (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (wired w E g oldFirst).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      Sum.elim (CoefficientFrame.query ⟨j,hj⟩ (w.labels E x)
        (if oldFirst then oldIndex old else newIndex next)
        (if oldFirst then newIndex next else oldIndex old)) y := by
  funext v
  have he (z : Input q H E g → Bool) : (Frame.initial id).eval z = z :=
    funext (fun i => Frame.initial_eval id z i)
  simp only [wired, Frame.step_eval, he]
  rcases v with (r | i | i | i) | k
  · simp [inputs, Expr.eval, FusionStage.queryBits, CoefficientFrame.query, Fin.ext_iff, eq_comm]
  · exact rom_eval w x j old next y i
  · cases oldFirst
    · rfl
    · exact oldBit_eval x j old next y i
  · cases oldFirst
    · exact oldBit_eval x j old next y i
    · rfl
  · rfl

private noncomputable def goodMode (E g : ℕ) : Expr (Input q H E g ⊕ Bool) :=
  Expr.disjoin (Finset.univ.toList.map fun r : Fin w.weight =>
    .input (.inl (.inl (.inr (.inl (Fin.castLE w.weight_le r))))))

private theorem goodMode_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (flags : Bool → Bool) :
    (goodMode w E g).eval (Sum.elim (Sum.elim (FusionStage.queryBits x j old next) y) flags) =
      decide (j.val < w.weight) := by
  apply Bool.eq_iff_iff.mpr
  simp only [goodMode, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r,rfl⟩, he⟩
    have hr : Fin.castLE w.weight_le r = j := of_decide_eq_true he
    exact hr ▸ r.isLt
  · intro h
    refine ⟨_, ⟨⟨j,h⟩,rfl⟩, ?_⟩
    change decide (Fin.castLE w.weight_le (⟨j,h⟩ : Fin w.weight) = j) = true
    simp

private def orientationSign (W : ℕ) (reverse left : Bool) : ℤ :=
  if reverse && left then -sigma W else 1

private theorem unit_sign (W : ℕ) (reverse left : Bool) :
    orientationSign W reverse left = 1 ∨ orientationSign W reverse left = -1 := by
  have h := sigma_mul_self W
  have h' : sigma W = 1 ∨ sigma W = -1 := by
    have hp : (sigma W - 1) * (sigma W + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h | h <;> omega
  cases reverse <;> cases left <;> simp [orientationSign]
  omega

private theorem value_swap {z : ℤ} (hz : z = 1 ∨ z = -1) (o : Bool → Bool) :
    FusionStage.signValue (fun b => o (if z = -1 then !b else b)) = z * CoefficientFrame.value o := by
  rcases hz with rfl | rfl <;> simp [FusionStage.signValue, CoefficientFrame.value]

/-- Input decoding, orientation and padded-mode checks around a signed Fock verifier. -/
noncomputable def frame (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    Frame (Input q H E g) Bool :=
  ((f.subst (wired w E g (reverse == left))).withInput).step fun b =>
    .and (goodMode w E g) (.input (.inr (if orientationSign w.weight reverse left = -1 then !b else b)))

private theorem frame_flags (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (frame w reverse left f).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      fun b => decide (j.val < w.weight) &&
        (f.subst (wired w E g (reverse == left))).eval (Sum.elim (FusionStage.queryBits x j old next) y)
          (if orientationSign w.weight reverse left = -1 then !b else b) := by
  let z := Sum.elim (FusionStage.queryBits x j old next) y
  let F := f.subst (wired w E g (reverse == left))
  have h : F.withInput.eval z = Sum.elim z (F.eval z) := by
    funext a
    cases a <;> simp
  funext b
  change ((F.withInput.step _).eval z b) = _
  rw [Frame.step_eval, h]
  simp only [Expr.eval, goodMode_eval, Sum.elim_inr, z, F]

/-- The signed sum of the wired verifier is exactly the specified padded coefficient. -/
theorem frame_sum (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (hf : ∀ (r : Fin w.weight) (A I J : Index (E+H)),
      ∑ y : Fin g → Bool, CoefficientFrame.value (f.eval (Sum.elim (CoefficientFrame.query r A I J) y)) =
        if left then markedMode ℤ (E+H) w.weight r (dualState ℤ (E+H) A.val) I J
        else oppositeMode ℤ (E+H) w.weight r (dualSign A.val • Pi.single A 1) I J)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) :
    (∑ y : Fin g → Bool, FusionStage.signValue ((frame w reverse left f).eval
      (Sum.elim (FusionStage.queryBits x j old next) y))) =
      if hj : j.val < w.weight then w.factors E reverse left (⟨j,hj⟩,next) x old else 0 := by
  simp_rw [frame_flags]
  by_cases h : j.val < w.weight
  · simp only [h, decide_true, Bool.true_and, dite_true, Frame.subst_eval, wired_eval w _ _ _ h]
    simp_rw [value_swap (unit_sign ..), ← Finset.mul_sum, hf]
    cases reverse <;> cases left <;> simp [orientationSign, WireStates.factors, oldIndex, newIndex]
    all_goals first | rfl | exact Or.inl rfl
  · simp [h, FusionStage.signValue]

private theorem inputs_size (oldFirst : Bool) (i : CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :
    (inputs w E g oldFirst i).size ≤ 2*q+1 := by
  rcases i with (r | i | i | i) | k
  · simp [inputs, Expr.size]
  · have hb := Expr.size_disjoin_le (Finset.univ.toList.map fun a : Fin q =>
        if i.val ∈ (w.labels E a).val then Expr.input (.inl (.inl a) : Input q H E g) else .const false)
        1 (by intro e he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; split_ifs <;> rfl)
    simpa [inputs, rom, Nat.mul_comm] using hb
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · simp [inputs, Expr.size]

/-- The ROM and padded-mode check add polynomially many gates to the underlying kernel. -/
theorem frame_size (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    (frame w reverse left f).size ≤ f.size + (w.weight+3*(E+H)+g)*(2*q+1) + 2*(2*w.weight+3) := by
  have hi := Frame.step_size_le (Frame.initial (id : Input q H E g → _))
    (inputs w E g (reverse == left)) _ (inputs_size w _)
  have hw : (wired w E g (reverse == left)).size ≤ (w.weight+3*(E+H)+g)*(2*q+1) := by
    change (wired w E g (reverse == left)).size ≤ _ at hi
    simp only [Frame.initial_size, zero_add, CoefficientFrame.Query, Fintype.card_sum, Fintype.card_fin] at hi
    convert hi using 1
    ring
  have hv : (goodMode w E g).size ≤ 2*w.weight+1 := by
    apply (Expr.size_disjoin_le _ 1 (by intro e he; obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; rfl)).trans
    simp [Nat.mul_comm]
  have bound := Frame.step_size_le (f.subst (wired w E g (reverse == left))).withInput
    (fun b : Bool => .and (goodMode w E g) (.input (.inr
      (if orientationSign w.weight reverse left = -1 then !b else b)))) (2*w.weight+3)
      (fun _ => by simp only [Expr.size]; omega)
  change (frame w reverse left f).size ≤ _ at bound
  simp only [Frame.withInput_size, Frame.subst_size, Fintype.card_bool] at bound
  omega

end Crossing.KernelWrapper

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingKernelAssembly
section
/-!
# Combining the scalar and exterior word witnesses

A bare mode has one word witness and one scalar witness. A marked mode also guesses the
intermediate derivative subset and a second word witness for its dual coordinate. All the
witness banks are independent, so summing over them gives the product of the integer
entries and, for the marked mode, the required sum over derivative subsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr)
open CoefficientFrame (Query value query multiplier times times_value times_size)
open scoped BigOperators

/-- Occupancy masks of the word, the output state and the input state. -/
abbrev WordQuery (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L

/-- One deletion flag, mode code and multiplicity code per derivative order. -/
abbrev Packets (L : ℕ) := Fin L × (Unit ⊕ Fin (2*L+1) ⊕ Fin (2*L+1))

/-- Gates checking one normally ordered word. -/
abbrev WordCircuit (L : ℕ) := Frame (WordQuery L ⊕ Packets L) Bool

/-- The basis-state masks supplied to a word circuit. -/
def wordQuery {L : ℕ} (A I J : Index L) : WordQuery L → Bool :=
  Sum.elim (MaskCounter.mask A) (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J))

/-- The integer path sum computed by a word circuit in either of the two fields. -/
def wordEntry {L : ℕ} (dual : Bool) (A I J : Index L) : ℤ :=
  let word := if dual then dualWord A else derivativeWord A
  ∑ p : ModePath L word.length, modeWeight word p I.val J.val

/-- Specification of the reusable single-word checking block. -/
def ChecksWord {L : ℕ} (dual : Bool) (f : WordCircuit L) : Prop := ∀ A I J : Index L,
  ∑ y : Packets L → Bool, value (f.eval (Sum.elim (wordQuery A I J) y)) = wordEntry dual A I J

/-- Guessing one bit per mode enumerates the finite derivative subsets exactly once. -/
def maskEquiv (L : ℕ) : Index L ≃ (Fin L → Bool) where
  toFun := MaskCounter.mask
  invFun x := ⟨(Finset.univ.filter fun i : Fin L => x i).map Fin.valEmbedding,
    Finset.mem_powerset.mpr (by intro k hk; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk; exact Finset.mem_range.mpr i.isLt)⟩
  left_inv A := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      MaskCounter.mask, decide_eq_true_eq]
    constructor
    · rintro ⟨j,h,rfl⟩; exact h
    · intro hi; exact ⟨⟨i, Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hi)⟩, hi, rfl⟩
  right_inv x := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [MaskCounter.mask, Fin.val_inj]

private theorem sum_split {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : (A ⊕ B → Bool) → ℤ) :
    ∑ z, f z = ∑ a : A → Bool, ∑ b : B → Bool, f (Sum.elim a b) := by
  rw [← ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f), Fintype.sum_prod_type]
  rfl

/-- Separate witness banks for the bare and marked modes. -/
abbrev Hidden : Bool → ℕ → ℕ → Type
  | true, L, W => Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)
  | false, L, W => Packets L ⊕ Fin (CoefficientFrame.bits L W)

instance (marked : Bool) (L W : ℕ) : Fintype (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (Fintype (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (Fintype (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

instance (marked : Bool) (L W : ℕ) : DecidableEq (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (DecidableEq (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (DecidableEq (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

private abbrev BareInput (L W : ℕ) := Query L W ⊕ Hidden false L W
private abbrev MarkInput (L W : ℕ) := Query L W ⊕ Hidden true L W

private def bareWordWire {L W : ℕ} : WordQuery L ⊕ Packets L → BareInput L W :=
  Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)

private def bareScalarWire {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → BareInput L W :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

private noncomputable def bareFrame {L : ℕ} (W : ℕ) (deriv : WordCircuit L) : Frame (BareInput L W) Bool :=
  times (deriv.subst (Frame.initial bareWordWire))
    ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))

private def dualInputs {L W : ℕ} : WordQuery L ⊕ Packets L → Expr (MarkInput L W)
  | .inl (.inl i) => .input (.inl (.inr (.inl i)))
  | .inl (.inr (.inl i)) => .input (.inr (.inl i))
  | .inl (.inr (.inr _)) => .const false
  | .inr p => .input (.inr (.inr (.inl p)))

private def derivInputs {L W : ℕ} : WordQuery L ⊕ Packets L → MarkInput L W
  | .inl (.inl i) => .inr (.inl i)
  | .inl (.inr ij) => .inl (.inr (.inr ij))
  | .inr p => .inr (.inr (.inr (.inl p)))

private def markInputs {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → MarkInput L W
  | .inl (.inl r) => .inl (.inl r)
  | .inl (.inr (.inl i)) => .inr (.inl i)
  | .inl (.inr (.inr ij)) => .inl (.inr (.inr ij))
  | .inr x => .inr (.inr (.inr (.inr x)))

private noncomputable def markedFrame {L : ℕ} (W : ℕ) (dual deriv : WordCircuit L) : Frame (MarkInput L W) Bool :=
  times (dual.subst ((Frame.initial id).step dualInputs))
    (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))

private def vac (L : ℕ) : Index L := ⟨∅, by simp⟩

private theorem value_subst {X Y : Type*} [Fintype X] [Fintype Y] (f : Frame Y Bool)
    (g : Frame X Y) (x : X → Bool) : value ((f.subst g).eval x) = value (f.eval (g.eval x)) := by
  simp only [value, Frame.subst_eval]

private theorem word_deriv {L : ℕ} (A I J : Index L) :
    wordEntry false A I J = matrix ℤ L (Pi.single A 1) I J := by
  rw [matrix_single_paths, one_mul]
  rfl

private theorem word_dual_vac {L : ℕ} (A B : Index L) : wordEntry true A B (vac L) = dualState ℤ L A.val B :=
  (dualState_paths A B).symm

private theorem bare_sum {L W : ℕ} (f : WordCircuit L) (hf : ChecksWord false f)
    (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden false L W → Bool, value ((bareFrame W f).eval (Sum.elim (query r A I J) y)) =
      oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  rw [sum_split]
  simp only [bareFrame, times_value, value_subst]
  have h1 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareWordWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (wordQuery A I J) p := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  have h2 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareScalarWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (query r A I J) s := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  simp only [h1, h2, ← Finset.mul_sum, CoefficientFrame.frame_sum, ← Finset.sum_mul]
  rw [hf A I J, word_deriv]
  simp only [oppositeMode, diagonal, multiplier, Bool.false_eq_true, ite_false, matrix_smul,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem marked_sum {L W : ℕ} (dual deriv : WordCircuit L) (hdual : ChecksWord true dual)
    (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden true L W → Bool, value ((markedFrame W dual deriv).eval (Sum.elim (query r A I J) y)) =
      markedMode ℤ L W r (dualState ℤ L A.val) I J := by
  rw [sum_split, ← (maskEquiv L).sum_comp]
  simp_rw [sum_split (B := Packets L ⊕ Fin (CoefficientFrame.bits L W)),
    sum_split (B := Fin (CoefficientFrame.bits L W))]
  let inputs (B : Index L) (p d : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      MarkInput L W → Bool := Sum.elim (query r A I J) (Sum.elim (MaskCounter.mask B) (Sum.elim p (Sum.elim d s)))
  have h1 B p d s : ((Frame.initial id).step (dualInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery A B (vac L)) p := by
    funext k; rcases k with (i | j | k) | q <;> simp [dualInputs, Expr.eval, inputs, query, wordQuery, vac, MaskCounter.mask]
  have h2 B p d s : (Frame.initial (derivInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery B I J) d := by
    funext k; rcases k with (i | j | k) | q <;> exact Frame.initial_eval _ _ _
  have h3 B p d s : (Frame.initial (markInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (query r B I J) s := by
    funext k; rcases k with (i | j | k | t) | q <;> exact Frame.initial_eval _ _ _
  change ∑ B : Index L, ∑ p, ∑ d, ∑ s, value ((markedFrame W dual deriv).eval (inputs B p d s)) = _
  simp only [markedFrame, times_value, value_subst, h1, h2, h3, ← Finset.mul_sum,
    CoefficientFrame.frame_sum, ← Finset.sum_mul]
  simp only [multiplier, ite_true, markedMode, diagonal]
  split_ifs with h
  · rw [matrix_eq_sum_single]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mark_apply, Int.cast_id]
    apply Finset.sum_congr rfl
    intro B _
    rw [hdual A B (vac L), hderiv B I J, word_dual_vac, word_deriv]
    ring
  · simp

/-- Assemble the two word blocks with a binary signed scalar lookup. -/
noncomputable def assemble {L : ℕ} (marked : Bool) (W : ℕ) (dual deriv : WordCircuit L) :
    Frame (Query L W ⊕ Hidden marked L W) Bool :=
  match marked with
  | true => markedFrame W dual deriv
  | false => bareFrame W deriv

/-- A correctly implemented word checker yields the exact integer mode entry in both orientations. -/
theorem assemble_sum {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hdual : ChecksWord true dual) (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden marked L W → Bool, value ((assemble marked W dual deriv).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  cases marked
  · exact bare_sum deriv hderiv r A I J
  · exact marked_sum dual deriv hdual hderiv r A I J

/-- Number of guessed bits when the banks are flattened to a single Boolean witness word. -/
def width (marked : Bool) (L W : ℕ) := Fintype.card (Hidden marked L W)

private theorem width_numeric (n : ℕ) : n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
    (n + n*(2*n+1)+1) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- A uniform polynomial bound on all guessed bits. -/
theorem width_le (marked : Bool) (L W : ℕ) : width marked L W ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hb : width marked L W ≤ n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
      (n + n*(2*n+1)+1) := by
    cases marked
    · change Fintype.card (Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap]
      apply Nat.add_le_add
      · calc
          _ ≤ n*(1+(2*n+1)+(2*n+1)) := by simp only [Nat.add_assoc]; gcongr
          _ ≤ _ := Nat.le_add_left _ _
      · gcongr
    · change Fintype.card (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap, Nat.add_assoc]
      gcongr
  exact (hb.trans (width_numeric n)).trans (Nat.pow_le_pow_right (by omega) (by decide))

private def scalarCost (L W : ℕ) : ℕ :=
  let D := CoefficientFrame.cap L
  let b := CoefficientFrame.bits L W
  3*((L+D+1) + L*((L+D+1)*8)) + (W*(D+1)^3+b)*7 + 2*(W*(D+1)^3*(1+3*b+3)+1)

private theorem scalarCost_numeric (n : ℕ) : scalarCost n n ≤ (n+2)^30 := by
  unfold scalarCost CoefficientFrame.cap CoefficientFrame.bits
  dsimp only
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem assembly_overhead (n : ℕ) : 3*n + n*(1+(2*n+1)+(2*n+1)) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Polynomial size of the assembled checker from the two polynomial-size word circuits. -/
theorem assemble_size {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hd : dual.size ≤ (L+2)^20) (hv : deriv.size ≤ (L+2)^20) :
    (assemble marked W dual deriv).size ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hbase : 2 ≤ n+2 := by omega
  have mono (k t : ℕ) (h : k ≤ t) : (n+2)^k ≤ (n+2)^t := Nat.pow_le_pow_right (by omega) h
  have hc (m : Bool) : (CoefficientFrame.frame L W m).size ≤ (n+2)^30 := by
    apply (CoefficientFrame.frame_size _ _ _).trans
    change scalarCost L W ≤ _
    apply le_trans _ (scalarCost_numeric n)
    have hd : CoefficientFrame.cap L ≤ CoefficientFrame.cap n := by
      unfold CoefficientFrame.cap
      gcongr
    have hb : CoefficientFrame.bits L W ≤ CoefficientFrame.bits n n :=
      Nat.add_le_add_right (Nat.add_le_add hW hd) 1
    unfold scalarCost
    dsimp only
    repeat' first | assumption | exact le_rfl | apply Nat.add_le_add | apply Nat.mul_le_mul
  have hdu : dual.size ≤ (n+2)^30 := hd.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have hde : deriv.size ≤ (n+2)^30 := hv.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have h14 : 14 ≤ (n+2)^30 := (show 14 ≤ 2^4 by decide).trans ((Nat.pow_le_pow_left hbase 4).trans (mono _ _ (by decide)))
  apply le_trans _ (mono 33 100 (by decide))
  calc
    _ ≤ 8*(n+2)^30 := by
      cases marked
      · have ht := times_size (deriv.subst (Frame.initial (bareWordWire (L := L) (W := W))))
          ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at ht
        change (bareFrame W deriv).size ≤ _
        change (bareFrame W deriv).size ≤ _ at ht
        have := hc false
        omega
      · have hr := Frame.step_size_le (Frame.initial (id : MarkInput L W → _)) (dualInputs (L := L) (W := W)) 1
          (by rintro ((i|j|k)|p) <;> rfl)
        simp only [Frame.initial_size, WordQuery, Packets, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_unit, Fintype.card_fin, Nat.zero_add, Nat.mul_one] at hr
        have hrow : ((Frame.initial (id : MarkInput L W → _)).step dualInputs).size ≤ (n+2)^30 := by
          apply hr.trans
          apply le_trans _ ((assembly_overhead n).trans (mono _ _ (by decide)))
          rw [show 3*n = n+(n+n) by omega, Nat.add_assoc 1]
          gcongr
        have hs := times_size (deriv.subst (Frame.initial (derivInputs (L := L) (W := W))))
          ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs))
        have ht := times_size (dual.subst ((Frame.initial id).step dualInputs))
          (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at hs ht
        change (markedFrame W dual deriv).size ≤ _ at ht ⊢
        have := hc true
        omega
    _ ≤ (n+2)^3*(n+2)^30 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase 3)
    _ = _ := by rw [← pow_add]

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordPorts
section
/-! # Boolean input ports and erasure transitions for the signed field-word verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

/-- The source, output and input occupation-mask ports. -/
abbrev Masks (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L
/-- The deletion bit and two binary guesses for one derivative row. -/
abbrev Fields (L : ℕ) := Unit ⊕ Fin (Padded.width L) ⊕ Fin (Padded.width L)
/-- The complete fixed-width signed witness. -/
abbrev Witnesses (L : ℕ) := Fin L × Fields L
/-- All free wires of the field-word verifier. -/
abbrev Inputs (L : ℕ) := Masks L ⊕ Witnesses L

/-- All source, requested-output and initial-input occupation bits, followed by the packets. -/
def pack {L : ℕ} (A I J : Finset ℕ) (x : Witnesses L → Bool) : Inputs L → Bool :=
  Sum.elim (Sum.elim (fun i => decide (i.val ∈ A))
    (Sum.elim (fun i => decide (i.val ∈ I)) (fun i => decide (i.val ∈ J)))) x

/-- Address of the creation/deletion selector. -/
def delPort {L : ℕ} (m : Fin L) : Inputs L := .inr (m,.inl ())
/-- Address of a bit of the guessed mode. -/
def modePort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inl i))
/-- Address of a bit of the guessed multiplicity. -/
def weightPort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inr i))

/-- Decode the Boolean fields of a packet into finite binary numbers. -/
def packet {L : ℕ} (x : Witnesses L → Bool) (m : Fin L) : Padded.Packet L :=
  (x (m, .inl ()), Lookup.number _ (fun i => x (m,.inr (.inl i))),
    Lookup.number _ (fun i => x (m,.inr (.inr i))))

/-- Each bit assignment encodes one packet tuple and each packet tuple has one encoding. -/
def packetEquiv (L : ℕ) : (Witnesses L → Bool) ≃ (Fin L → Padded.Packet L) where
  toFun := packet
  invFun p a := a.2.elim (fun _ => (p a.1).1)
    (Sum.elim ((Lookup.number _).symm (p a.1).2.1) ((Lookup.number _).symm (p a.1).2.2))
  left_inv x := by
    funext ⟨m,f⟩
    rcases f with u | k | k
    · cases u; rfl
    · simp [packet]
    · simp [packet]
  right_inv p := by funext m; simp [packet]

/-- Boolean equality test for the mode code and a fixed natural value. -/
def isMode {L : ℕ} (m : Fin L) (k : ℕ) : Expr (Inputs L) :=
  .and (Lookup.less _ (modePort m) (k+1)) (.not (Lookup.less _ (modePort m) k))

theorem isMode_eval {L : ℕ} (m : Fin L) (k : ℕ) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (isMode m k).eval (pack A I J x) = decide ((packet x m).2.1.val = k) := by
  rw [isMode, Expr.eval, Expr.eval, Lookup.less_eval, Lookup.less_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  dsimp [packet, modePort, pack, Function.comp_def]
  omega

theorem isMode_size {L : ℕ} (m : Fin L) (k : ℕ) :
    (isMode m k).size ≤ 6 * Padded.width L + 4 := by
  simp only [isMode, Expr.size]
  have := Lookup.less_size _ (modePort m) (k+1)
  have := Lookup.less_size _ (modePort m) k
  omega

/-- Propagate all ports while erasing the chosen mode from the active endpoint. -/
def afterExpr {L : ℕ} (m : Fin L) : Inputs L → Expr (Inputs L)
  | .inl (.inr (.inl k)) =>
    .and (.input (.inl (.inr (.inl k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.not (.input (delPort m))) (isMode m k))))
  | .inl (.inr (.inr k)) =>
    .and (.input (.inl (.inr (.inr k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.input (delPort m)) (isMode m k))))
  | p => .input p

/-- Gate frame updating the live masks for the next derivative. -/
noncomputable def after {L : ℕ} (m : Fin L) : Frame (Inputs L) (Inputs L) :=
  (Frame.initial id).step (afterExpr m)

theorem after_eval {L : ℕ} (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (after m).eval (pack A I J x) =
      let ij := Padded.next (decide (m.val ∈ A)) (packet x m) I J
      pack A ij.1 ij.2 x := by
  funext p
  have h : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x := by ext; simp
  rw [after, Frame.step_eval, h]
  rcases p with (k | k | k) | w
  · rfl
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · rfl

theorem after_size {L : ℕ} (m : Fin L) :
    (after m).size ≤ Fintype.card (Inputs L) * (6 * Padded.width L + 14) := by
  apply (Frame.step_size_le (Frame.initial id) (afterExpr m) (6 * Padded.width L + 14) ?_).trans (by simp)
  intro p
  rcases p with (k | k | k) | w
  · change 1 ≤ _; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · change 1 ≤ _; omega

/-- Sign-selecting circuit outputs. The zero value sets both outputs to false. -/
def flag (z : ℤ) (neg : Bool) : Bool := if neg then decide (z < 0) else decide (0 < z)

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordPhase
section
/-! # Exterior and normal-order signs of a padded field packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_size parallel_eval)

private def belowExpr {L : ℕ} (m k : Fin L) : Expr (Inputs L) :=
  .and (.not (Lookup.less _ (modePort m) (k.val+1)))
    (Expr.mux (.input (delPort m)) (.input (.inl (.inr (.inr k)))) (.input (.inl (.inr (.inl k)))))

private noncomputable def below {L : ℕ} (m : Fin L) : Frame (Inputs L) (Fin L) :=
  (Frame.initial id).step (belowExpr m)

private def lowerState {L : ℕ} (g : Padded.Packet L) (I J : Index L) : Index L :=
  ⟨(if g.1 then J.val else I.val).filter (· < g.2.1.val), Finset.mem_powerset.mpr
    ((Finset.filter_subset ..).trans (by cases h : g.1 <;> simp [Finset.mem_powerset.mp]))⟩

private theorem below_eval {L : ℕ} (m : Fin L) (A I J : Index L) (x : Witnesses L → Bool) :
    (below m).eval (pack A.val I.val J.val x) = MaskCounter.mask (lowerState (packet x m) I J) := by
  have hx : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A.val I.val J.val x) =
      pack A.val I.val J.val x := by ext; simp
  funext k
  rw [below, Frame.step_eval, hx, belowExpr, Expr.eval, Expr.eval, Lookup.less_eval, Expr.eval_mux]
  apply Bool.eq_iff_iff.mpr
  cases hd : x (m,.inl ()) <;> simp [MaskCounter.mask, lowerState, Expr.eval, delPort, modePort, packet, pack,
    Function.comp_def, hd, and_comm]

private theorem below_size {L : ℕ} (m : Fin L) :
    (below m).size ≤ L * (3 * Padded.width L + 12) := by
  apply (Frame.step_size_le (Frame.initial id) (belowExpr m) (3*Padded.width L+12) ?_).trans
  · simp
  intro k
  have := Lookup.less_size _ (modePort m) (k.val+1)
  simp only [belowExpr, Expr.mux, Expr.size]
  omega

/-- The number of occupied derivative orders still to be processed. -/
def remaining (T A : Finset ℕ) : ℕ := (A.filter (· ∈ T)).card

private abbrev PhasePorts (L : ℕ) := Inputs L ⊕ (Unit ⊕ Unit)

private def phaseExpr {L : ℕ} (m : Fin L) (neg : Bool) : Expr (PhasePorts L) :=
  let lower : Expr (PhasePorts L) := .input (.inr (.inl ()))
  let normal : Expr (PhasePorts L) := .and (.input (.inl (delPort m))) (.input (.inr (.inr ())))
  let minus := Expr.and (.input (.inl (.inl (.inl m)))) (Expr.mux normal (.not lower) lower)
  if neg then minus else .not minus

/-- The pair of flags recording the product of the exterior and normal-ordering signs. -/
noncomputable def phase {L : ℕ} (m : Fin L) (T : Finset ℕ) : Frame (Inputs L) Bool :=
  let lower := (MaskCounter.parity (fun _ : Fin L => true)).subst (below m)
  let tail := (MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
    (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))
  (parallel lower tail).withInput.step (phaseExpr m)

/-- Mathematical sign computed by the parity counters. -/
def phaseValue {L : ℕ} (m : Fin L) (T A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    (if g.1 then (-1 : ℤ) ^ remaining T A else 1) *
      insertionSign g.2.1.val ((if g.1 then J else I).erase g.2.1.val)
  else 1

private theorem erase_lower (S : Finset ℕ) (k : ℕ) :
    (S.erase k).filter (· < k) = S.filter (· < k) := by ext; simp; omega

private theorem sign_flag (n : ℕ) (b : Bool) :
    flag ((-1 : ℤ)^n) b = if b then decide (n%2=1) else !(decide (n%2=1)) := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;> simp [h, flag]

theorem phase_eval {L : ℕ} (m : Fin L) (T : Finset ℕ) (A I J : Index L) (x : Witnesses L → Bool)
    (b : Bool) :
    (phase m T).eval (pack A.val I.val J.val x) b =
      flag (phaseValue m T A.val I.val J.val (packet x m)) b := by
  let g := packet x m
  let S := if g.1 then J.val else I.val
  let n := (S.filter (· < g.2.1.val)).card
  have h₁ : ((MaskCounter.parity (fun _ : Fin L => true)).subst (below m)).eval
      (pack A.val I.val J.val x) () = decide (n % 2 = 1) := by
    rw [Frame.subst_eval, below_eval]
    simpa [lowerState, n, S, g] using MaskCounter.parity_eval_index (fun _ => true) (lowerState g I J)
  have h₂ : ((MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
      (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))).eval (pack A.val I.val J.val x) () =
      decide (remaining T A.val % 2 = 1) := by
    rw [Frame.subst_eval]
    have hi : (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L))).eval
        (pack A.val I.val J.val x) = MaskCounter.mask A := by ext; simp [pack, MaskCounter.mask]
    rw [hi, MaskCounter.parity_eval_index (fun i => decide (i ∈ T))]
    have he : A.val.filter (fun i => decide (i ∈ T)) = A.val.filter (· ∈ T) := by ext; simp
    rw [he]
    rfl
  have hr : (phase m T).eval (pack A.val I.val J.val x) b =
      let minus := decide (m.val ∈ A.val) &&
        (if g.1 && decide (remaining T A.val % 2 = 1) then !(decide (n % 2 = 1)) else decide (n % 2 = 1))
      if b then minus else !minus := by
    cases b <;>
      simp only [phase, Frame.step_eval, phaseExpr, Bool.false_eq_true, ite_false, ite_true, Expr.eval,
        Expr.eval_mux, Frame.withInput_eval_inl, Frame.withInput_eval_inr, parallel_eval, Sum.elim_inl,
        Sum.elim_inr, h₁, h₂] <;> rfl
  rw [hr]
  have he : insertionSign g.2.1.val (S.erase g.2.1.val) = (-1)^n := by rw [insertionSign, erase_lower]
  by_cases hm : m.val ∈ A.val
  · simp only [phaseValue, hm, ite_true, decide_true, Bool.true_and]
    change _ = flag ((if g.1 then (-1:ℤ) ^ remaining T A.val else 1) * insertionSign g.2.1.val (S.erase g.2.1.val)) b
    rw [he]
    cases hd : g.1
    · simp [sign_flag]
    · simp only [ite_true, Bool.true_and, ← pow_add, sign_flag]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one (remaining T A.val) with ht | ht <;> cases b <;>
        simp [Nat.add_mod, hn, ht]
  · cases b <;> simp [phaseValue, hm, flag]

theorem phase_size {L : ℕ} (m : Fin L) (T : Finset ℕ) : (phase m T).size ≤ 120*(L+1)^2 := by
  unfold phase
  apply (Frame.step_size_le _ _ 20 (fun b => ?_)).trans
  · simp only [Frame.withInput_size, parallel_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_bool]
    have h₁ := MaskCounter.parity_size (fun _ : Fin L => true)
    have h₂ := MaskCounter.parity_size (fun i : Fin L => decide (i.val ∈ T))
    have h₃ := below_size m
    unfold Padded.width at h₃
    nlinarith
  · cases b <;> simp [phaseExpr, Expr.mux, Expr.size]

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVertexCodes
section
/-! # Short names for vertices and their truth-table rows in Lemma 2.3 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open ParseBatch ParseBatchCounts

/-- The volume bound of Lemma 2.3 permits a site and its at most three bits of
input to be addressed with only a fixed constant plus four logarithms. -/
theorem entry_address_capacity (m r : ℕ) :
    8 * (180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ≤
      2 ^ (38 + 4 * Nat.clog 2 (2*m*r)) := by
  let l := Nat.clog 2 (2*m*r)
  have hmr : m*r ≤ 2^l := (show m*r ≤ 2*m*r by nlinarith).trans (Nat.le_pow_clog (by decide) _)
  have hl : l + 3 ≤ 4 * 2^l := by have := l.lt_two_pow_self; have := Nat.two_pow_pos l; omega
  calc
    _ ≤ 8 * (180000000 * (2^l) * (4 * 2^l)^3) := by gcongr
    _ = (8*180000000*64) * (2^l)^4 := by ring
    _ ≤ (2^38) * (2^l)^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [pow_add, Nat.mul_comm 4 _, pow_mul]

/-- A truth-table row is a site with one Boolean value for each of its incident
endpoints. This includes external pins in the count. -/
abbrev Entry {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T) :=
  Σ v : L.Site, {e : L.Endpoint // L.incident e = v} → Bool

open scoped Classical in
/-- A physical table entry has an injective binary identifier of logarithmic
length, including the arguments at the site, in every batch network satisfying
the proved volume and degree bounds. -/
theorem entry_encoding {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)
    (m r : ℕ) (hvol : Fintype.card L.Site ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3)
    (hdeg : ∀ v : L.Site, (Finset.univ.filter fun e : L.Endpoint => L.incident e = v).card ≤ 3) :
    Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  classical
  let (v : L.Site) : Fintype {e : L.Endpoint // L.incident e = v} := Fintype.ofFinite _
  have hentry : Fintype.card (Entry L) ≤ 8 * Fintype.card L.Site := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _v : L.Site, 8 := by
        apply Finset.sum_le_sum
        intro v _
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hdeg v)).trans_eq (by decide)
      _ = 8 * Fintype.card L.Site := by simp [Nat.mul_comm]
  have bound := hentry.trans ((Nat.mul_le_mul_left _ hvol).trans (entry_address_capacity m r))
  exact ⟨(Fintype.equivFin (Entry L)).toEmbedding.trans
    ((Fin.castLEEmb bound).trans (numberWords _).symm.toEmbedding)⟩

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end
