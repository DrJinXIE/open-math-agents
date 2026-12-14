-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0106x1
import OAI.Computability.BorderVNP.ResidueEntryCircuitGadget
import OAI.Fused.B0275
import OAI.Computability.BorderVNP.DiagonalResidueRAMPins
import OAI.Fused.B0071x5a

-- SOURCE OAI.Computability.BorderVNP.ResidueEntryInput
section
/-! # Register inputs of the shared residue-entry verifier

The query supplies the three offset exponent vectors, the row and column basis indices,
and the gadget multiplicities. The guess supplies the interpolation grid and the final
threshold. All selections are from this same numbered tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueIndex ResidueFourier ResidueEntryField ResidueBox

/-- Query bits. The Boolean selector labels the row address by false and the column by true. -/
abbrev Query (σ : Type*) (idx D : ℕ) (J : Type*) (m : ℕ) :=
  Raw σ idx ⊕ ((Bool × Fin (Nat.clog 2 D)) ⊕ J × Fin m)

/-- Guess bits. Each coordinate gets one extension-field word, followed by a threshold word. -/
abbrev Guess (σ : Type*) (d w b : ℕ) := (Option σ × Fin (d*w)) ⊕ Fin b

/-- Named wires of the joint query and guess. -/
abbrev Input (σ : Type*) (idx D : ℕ) (J : Type*) (m d w b : ℕ) :=
  Query σ idx D J m ⊕ Guess σ d w b

variable {σ J K : Type*} {idx D m d w b p : ℕ}

/-- Encode an in-range row or column in the minimal little-endian address width. -/
def addressWord (i : Fin D) : Fin (Nat.clog 2 D) → Bool :=
  fun j => (BitVec.ofNat (Nat.clog 2 D) i.val).getLsbD j.val

/-- Decoding the address bits gives the original table index, including for a singleton table. -/
theorem addressWord_value (i : Fin D) : value (addressWord i) = i.val := by
  unfold value addressWord
  rw [bitsValue_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact i.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two D)

/-- Serialize all fixed query fields, with multiplicities in little-endian order. -/
def encodeQuery (idx H m : ℕ) (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ) :
    Query σ idx D J m → Bool :=
  Sum.elim (encode idx H e μ k) (Sum.elim
    (fun (side,j) => addressWord (if side then col else row) j)
    (fun (j,i) => (δ j).testBit i.val))

/-- Serialize the guessed grid and threshold words. -/
def encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    Guess σ d w b → Bool := Sum.elim (fun (i,j) => grid i j) y

/-- Row or column address on the joint tape. -/
def addressWire (side : Bool) (j : Fin (Nat.clog 2 D)) : Input σ idx D J m d w b := .inl (.inr (.inl (side,j)))

/-- A bit of one guessed grid coordinate. -/
def gridWire (i : Option σ) (j : Fin (d*w)) : Input σ idx D J m d w b := .inr (.inl (i,j))

/-- A bit of the final threshold. -/
def thresholdWire (j : Fin b) : Input σ idx D J m d w b := .inr (.inr j)

/-- Number a named assignment by the finite equivalence used by the Boolean interpreter. -/
noncomputable def number {S : Type*} [Fintype S] (a : S → Bool) : Fin (Fintype.card S) → Bool :=
  a ∘ (Fintype.equivFin S).symm

/-- Zero-cost selection of named wires from a numbered input. -/
noncomputable def route {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    BooleanNetwork (Fintype.card S) l := select (Fintype.equivFin S ∘ f)

/-- Reading selected named wires commutes with numbering. -/
theorem route_eval {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) (a : S → Bool) :
    (route f).eval (number a) = a ∘ f := by
  funext i
  simp [route,number]

/-- Named selections introduce no gates. -/
theorem route_count {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    (route f).net.count = 0 := rfl

variable [Fintype σ] [Fintype J]

local notation "Tape" => Input σ idx D J m d w b

private noncomputable def indexBit (q H width : ℕ) (pin : Out σ idx) :
    BooleanNetwork (Fintype.card Tape) 1 :=
  let raw (j : Fin (Fintype.card (Raw σ idx))) : Tape :=
    .inl (.inl ((Fintype.equivFin _).symm j))
  ((route raw).comp (ResidueEntryFrame.network (frame σ q H width idx))).rewire
    fun _ => Fintype.equivFin _ pin

private theorem indexBit_eval (q H width : ℕ) (pin : Out σ idx) (a : Tape → Bool) :
    (indexBit q H width pin).eval (number a) 0 =
      (frame σ q H width idx).eval (fun j => a (.inl (.inl j))) pin := by
  simp only [indexBit, eval_rewire, Function.comp_apply, eval_comp, route_eval]
  exact ResidueEntryFrame.network_eval (frame σ q H width idx) (fun j => a (.inl (.inl j))) pin

private theorem indexBit_count (q H width : ℕ) (pin : Out σ idx) :
    (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) q H width pin).net.count ≤
      4 * ResidueIndex.budget (Fintype.card (Option σ)) idx := by
  simp only [indexBit,count_rewire,count_comp,route_count,zero_add]
  exact (ResidueEntryFrame.network_count _).trans (Nat.mul_le_mul_left 4 (frame_size ..))

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

private noncomputable def liftBit {n : ℕ} (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) : BooleanNetwork n (d*w) :=
  wordMux v (fieldConst n w B 1) (fieldConst n w B 0)

private theorem liftBit_value {n : ℕ} (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) (x : Fin n → Bool) :
    Represents B ((liftBit w B v).eval x) (if v.eval x 0 then 1 else 0) := by
  rw [liftBit,wordMux_eval]
  split <;> exact fieldConst_value hp B _ x

private theorem liftBit_count {n : ℕ} (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) :
    (liftBit w B v).net.count ≤ v.net.count + 2*(d*w*w) + 7*(d*w) := by
  rw [liftBit,wordMux_count]
  have := fieldConst_count (n := n) (w := w) B (1 : K)
  have := fieldConst_count (n := n) (w := w) B (0 : K)
  omega

/-- Each input of the single arithmetic entry circuit is read as a field register. The
old scalar slot is one because the gadget multiplicities provide the scalar separately. -/
noncomputable def fieldNet (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) : GadgetInput σ idx J m → BooleanNetwork (Fintype.card Tape) (d*w)
  | .inl (.inl i) => route (gridWire i)
  | .inl (.inr (.inl (i,j))) => liftBit w B (indexBit q H width (.inr (i,j)))
  | .inl (.inr (.inr t)) => Fin.cases (liftBit w B (indexBit q H width (.inl ())))
      (Fin.cases (fieldConst _ w B 1) (fun _ =>
        (route (addressWire false)).comp (ResidueEntryBasis.basisLookup w B u))) t
  | .inr (j,i) => liftBit w B (route fun _ => (.inl (.inr (.inr (j,i))) : Tape))

/-- Every arithmetic input has its required formal assignment under a decoded grid guess. -/
theorem fieldNet_represents (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hx : ∀ i, Represents B (grid i) (x i : K)) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) := by
  let a : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  have hidx (j : Out σ idx) : (indexBit q H width j).eval (number a) 0 =
      (frame σ q H width idx).eval (encode idx H e μ k) j := indexBit_eval ..
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · change Represents B ((route (gridWire i)).eval (number a)) (x i : K)
    rw [route_eval]; exact hx i
  · change Represents B ((liftBit w B (indexBit q H width (.inr (i,j)))).eval (number a))
      (if (frame σ q H width idx).eval (encode idx H e μ k) (.inr (i,j)) then 1 else 0)
    rw [← hidx]
    exact liftBit_value hp B _ _
  · fin_cases t
    · change Represents B ((liftBit w B (indexBit q H width (.inl ()))).eval (number a))
        (if (frame σ q H width idx).eval (encode idx H e μ k) (.inl ()) then 1 else 0)
      rw [← hidx]
      exact liftBit_value hp B _ _
    · exact fieldConst_value hp B 1 (number a)
    · change Represents B (((route (addressWire false)).comp _).eval (number a)) (u row)
      rw [eval_comp,route_eval]
      exact ResidueEntryBasis.basisLookup_at hp B u _ row (addressWord_value row)
  · let v : BooleanNetwork (Fintype.card Tape) 1 :=
      route fun _ => (.inl (.inr (.inr (j,i))) : Tape)
    change Represents B ((liftBit w B v).eval (number a))
      (if (δ j).testBit i.val then 1 else 0)
    have he : v.eval (number a) 0 = (δ j).testBit i.val := by unfold v; rw [route_eval]; rfl
    rw [← he]
    exact liftBit_value hp B _ _

/-- Accepted grid words supply precisely the decoded field registers of the query. -/
theorem fieldNet_represents_valid (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hv : ∀ i, validLimbs p (limbWords d w (grid i)))
    (hx : ∀ i, (x i : K) = unpackScalar B (limbWords d w (grid i))) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) :=
  fieldNet_represents q H width hp B u e μ k row col δ grid y x
    (fun i => hx i ▸ represents_unpack B _ (hv i)) v

/-- Gate bound for any one input register, with no field-cardinality enumeration. -/
def budget (h idx D d w : ℕ) : ℕ :=
  4*ResidueIndex.budget h idx + 2*(d*w*w) + 7*(d*w) +
    ResidueEntryBasis.lookupBudget D (d*w) (Nat.clog 2 D) (d*w)

/-- Binary selection of a grid word, index bit, field-basis element or multiplicity bit
costs at most the common polynomial input-register budget. -/
theorem fieldNet_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) (v : GadgetInput σ idx J m) :
    (fieldNet (w := w) (b := b) q H width B u v).net.count ≤ budget (Fintype.card (Option σ)) idx D d w := by
  have hb (j : Out σ idx) := indexBit_count (D := D) (J := J) (m := m) (d := d) (w := w)
    (b := b) q H width j
  let h := Fintype.card (Option σ)
  have hbit (j : Out σ idx) :
      (liftBit w B (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b)
        q H width j)).net.count ≤ budget h idx D d w := by
    apply (liftBit_count B _).trans
    unfold budget; have := hb j; dsimp [h]; omega
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · exact Nat.zero_le _
  · exact hbit _
  · fin_cases t
    · exact hbit _
    · exact (fieldConst_count B 1).trans (by unfold budget; omega)
    · change ((route (addressWire false : _ → Tape)).comp _).net.count ≤ _
      rw [count_comp,route_count,zero_add]
      exact (ResidueEntryBasis.basisLookup_count B u).trans (by unfold budget; omega)
  · apply (liftBit_count B _).trans
    rw [route_count]; unfold budget; omega

/-- Polynomial dimensions and word widths give a polynomial input-register gate count. -/
theorem polynomiallyBounded_budget {h idx D d w : ℕ → ℕ} (hh : VPVNP.PolynomiallyBounded h)
    (hi : VPVNP.PolynomiallyBounded idx) (hD : VPVNP.PolynomiallyBounded D)
    (hd : VPVNP.PolynomiallyBounded d) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (idx n) (D n) (d n) (w n) := by
  let c := VPVNP.PolynomiallyBounded.const
  let dw := hd.mul hw
  let lookup := dw.mul ((hD.mul ((((c 97).mul hD.clog).add dw).add (c 26))).add (c 1))
  exact ((((c 4).mul (ResidueIndex.polynomiallyBounded_budget hh hi)).add
    ((c 2).mul (dw.mul hw))).add ((c 7).mul dw)).add lookup

end ResidueEntryInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryInputWidths
section
/-! # Widths and multiplicity of the residue query and guess tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ResidueFourier ResidueEntryField ExactQuantumFactoring

variable {σ J : Type*} {idx D m d w b : ℕ}

/-- The fixed input consists of three offset exponent vectors, two addresses and the
gadget multiplicity words. -/
theorem query_card [Fintype σ] [Fintype J] :
    Fintype.card (Query σ idx D J m) =
      3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m := by
  simp [Query,ResidueIndex.Raw,Nat.add_assoc]

/-- The guess uses exactly one binary field register per coordinate and one threshold. -/
theorem guess_card [Fintype σ] :
    Fintype.card (Guess σ d w b) = Fintype.card (Option σ)*(d*w)+b := by
  simp [Guess]

/-- Exact arity of the shared entry verifier. -/
theorem input_card [Fintype σ] [Fintype J] :
    Fintype.card (Input σ idx D J m d w b) =
      (3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m) +
      (Fintype.card (Option σ)*(d*w)+b) := by
  unfold Input
  rw [Fintype.card_sum, query_card, guess_card]

/-- The private named tape enumerates every tuple of candidate limb words and every
threshold word exactly once, including invalid candidates rejected by the grid guard. -/
def guessEquiv (σ : Type*) (d w b : ℕ) :
    (Guess σ d w b → Bool) ≃ ((Option σ → LimbWords d w) × Fin (2^b)) :=
  let grid := (Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr (limbWords d w))
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (grid.prodCongr ((bitsEquiv b).trans BitVec.equivFin.toEquiv))

/-- The guess equivalence on an encoded tuple performs ordinary little-endian decoding. -/
theorem guessEquiv_encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    guessEquiv σ d w b (encodeGuess grid y) =
      (fun i => limbWords d w (grid i), ⟨value y,(bitsValue y).isLt⟩) := rfl

/-- The inverse of the guess equivalence selects the binary representation of each limb
word and of the threshold. -/
theorem guessEquiv_symm (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
    (guessEquiv σ d w b).symm (z,y) =
      encodeGuess (fun i => (limbWords d w).symm (z i))
        (((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y) := rfl

end ResidueEntryInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryOutput
section
/-! # Output wiring of the variable residue-entry verifier

A common input tape carries the queried column, a multiplicative grid tuple and
the final threshold word. The output circuit reads the column's linear form
from its advised basis table, rejects noncanonical and zero grid coordinates,
and tests the threshold against the resulting prime-field representative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueEntryField ResidueEntryFieldGrid ResidueEntryInput ResidueFourier ResidueBox
open scoped Classical

variable {σ J K : Type*} [Fintype σ] [Fintype J] {idx D m d w b p : ℕ}
local notation "Tape" => Input σ idx D J m d w b

/-- A grid tuple is accepted only if all limb vectors encode nonzero field elements. -/
noncomputable def valid (p : ℕ) : BooleanNetwork (Fintype.card Tape) 1 :=
  gridGuard p fun i => route (gridWire ((Fintype.equivFin (Option σ)).symm i))

/-- Every grid coordinate, including the Laurent parameter, is checked. -/
theorem valid_eval (hp : p < 2^w) (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (valid p).eval (number (Sum.elim query (encodeGuess grid y))) 0 = true ↔
      ∀ i, validLimbs p (limbWords d w (grid i)) := by
  rw [valid,gridGuard_eval hp]
  simp only [route_eval]
  have read (i : Option σ) : Sum.elim query (encodeGuess grid y) ∘ gridWire i = grid i := rfl
  simp only [read]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (Fintype.equivFin _ i)
  · intro h i
    exact h _

/-- The grid guard checks a polynomial number of binary limbs. -/
theorem valid_count (p : ℕ) :
    (valid (σ := σ) (idx := idx) (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) p).net.count ≤
      Fintype.card (Option σ)*((d*(49*w+9)+d*(49*w+12)+3)+1)+1 := by
  exact (gridGuard_count (p := p) _ 0 (fun _ => le_rfl)).trans_eq (by simp)

/-- Final threshold word as supplied by the private guess. -/
noncomputable def yNet : BooleanNetwork (Fintype.card Tape) b := route thresholdWire

/-- Reading the threshold costs zero gates. -/
theorem yNet_count : (yNet (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b)).net.count = 0 := rfl

/-- The threshold reads all bits in their incoming little-endian order. -/
theorem yNet_eval (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    yNet.eval (number (Sum.elim query (encodeGuess grid y))) = y := by
  rw [yNet,route_eval]
  rfl

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Feed the raw column address followed by the terminal register to the
advised table of prime-field coordinate functionals. -/
noncomputable def project (width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (Fintype.card (Input σ idx D J m d width b)+d*width) width :=
  let T := Input σ idx D J m d width b
  let column := select fun j => ((Fintype.equivFin T) (addressWire true j)).castAdd (d*width)
  let register := select (Fin.natAdd (Fintype.card T))
  (column.pair register).comp (ResidueEntryBasis.projectionLookup _ width B π)

/-- The linear functional selected from the tape is exactly the queried column's
functional on the represented field register. -/
theorem project_eval (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (H : ℕ) (e μ k : Exponent σ)
    (row col : Fin D) (δ : J → ℕ) (grid : Option σ → Fin (d*w) → Bool)
    (y : Fin b → Bool) (z : Fin (d*w) → Bool) (a : K) (hz : Represents B z a) :
    value ((project (idx := idx) (m := m) w B π).eval (Fin.append
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) z)) =
        (π col a).val := by
  let tape : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  let f := Fin.append (number tape) z
  have left : f ∘ (fun j => ((Fintype.equivFin Tape) (addressWire true j)).castAdd (d*w)) =
      addressWord col := by
    funext j
    simp only [f,Function.comp_apply,Fin.append_left,number,Equiv.symm_apply_apply]
    rfl
  have right : f ∘ Fin.natAdd (Fintype.card Tape) = z := funext (fun _ => Fin.append_right ..)
  change value ((project w B π).eval f) = _
  rw [project,eval_comp,eval_pair,eval_select,eval_select,left,right]
  exact ResidueEntryBasis.projectionLookup_at (Nat.le_pow_clog Nat.one_lt_two _) hp B π
    _ col (addressWord_value col) z a hz

/-- The routing before the projection table adds no gates. -/
theorem project_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (project (σ := σ) (idx := idx) (J := J) (m := m) (b := b) w B π).net.count ≤
      ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w)) := by
  simpa only [project,count_comp,count_pair,count_select,zero_add] using
    ResidueEntryBasis.projectionLookup_count (r := Nat.clog 2 D) (w := w) B π

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMBoard
section
/-!
# Wiring external pins and unshifted team tallies to the residue verifier

The physical pin fields and tally words are little-endian. The Laurent
preprocessor expects three high-bit-first offset words. The only arithmetic
in this wiring adds the advised box radius to each parameter multiplicity
using a bit adder at the full index width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResiduePins ResidueBox VPVNP.RAMSerialization
open scoped Classical

/-- The row and column pin fields and the team's serialized parameter and gadget tallies. -/
abbrev Physical (h pin tally : ℕ) (J : Type*) :=
  (Bool × Fin ((h+2)*pin)) ⊕ ((Fin h ⊕ J) × Fin tally)

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

set_option maxHeartbeats 2000000

local notation "BoardTape" => Physical h pin tally J ⊕ G
local notation "Net" => BooleanNetwork (Fintype.card BoardTape)

/-- The actual public bits are packed pin fields and unsigned team tallies.
There is no tally for the distinguished time coordinate. -/
def physicalInput (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ) :
    Physical h pin tally J → Bool :=
  Sum.elim (fun (side,j) => (if side then col else row) j)
    (fun (t,j) => (Sum.elim μ δ t).testBit j.val)

/-- Pin field zero holds the basis address, field one the time exponent. -/
def exponentField : Option (Fin h) → Fin (h+2)
  | none => 1
  | some j => j.succ.succ

/-- A physical packed pin selected from the joint input. -/
noncomputable def pinBits (side : Bool) : Net ((h+2)*pin) :=
  route (fun j => (.inl (.inl (side,j)) : BoardTape))

/-- A physical tally word selected from the joint input. -/
noncomputable def tallyBits (tag : Fin h ⊕ J) : Net tally :=
  route (fun j => (.inl (.inr (tag,j)) : BoardTape))

/-- The shifted unsigned multiplier at index width. Its time-coordinate power is zero. -/
noncomputable def offsetNet (idx H : ℕ) (i : Option (Fin h)) : Net idx :=
  match i with
  | none => literal _ idx H
  | some j => ((((tallyBits (.inl j)).comp (resizeWord tally idx)).pair (literal _ idx H)).comp (add idx))

/-- Select one bit of an already computed shared word. -/
def pick {n k : ℕ} (A : BooleanNetwork n k) (i : Fin k) : BooleanNetwork n 1 :=
  A.rewire (fun _ => i)

/-- A complete joint verifier input bit, routed from the physical packet.
Taking a bit after resizing zero-extends small fields and reverses the
exponent words to the preprocessor's high-bit-first convention. -/
noncomputable def queryBit (H : ℕ) : (Query (Fin h) idx D J m ⊕ G) → Net 1
  | .inl (.inl (tag,i,j)) =>
    if tag = 1 then pick (offsetNet idx H i) j.rev
    else pick (((pinBits (tag != 0)).comp (Pins.field (exponentField i))).comp
      (resizeWord pin idx)) j.rev
  | .inl (.inr (.inl (side,j))) =>
    pick (((pinBits side).comp (Pins.field 0)).comp (resizeWord pin (Nat.clog 2 D))) j
  | .inl (.inr (.inr (l,j))) => pick ((tallyBits (.inr l)).comp (resizeWord tally m)) j
  | .inr g => bit (Fintype.equivFin BoardTape (.inr g))

private theorem resizeBit {n a k : ℕ} (A : BooleanNetwork n a) (x : Basis n) (j : Fin k) :
    ((A.comp (resizeWord a k)).eval x j) = (value (A.eval x)).testBit j.val := by
  rw [eval_comp, ← bitsValue_bit ((resizeWord a k).eval (A.eval x)) j,resizeWord_value,BitVec.getLsbD_setWidth]
  simp [value,BitVec.getLsbD,j.isLt]

private theorem offset_value (H : ℕ) (i : Option (Fin h)) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) (hm : ∀ j, μ j < 2^tally)
    (b : Fin idx) :
    (offsetNet idx H i).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) b =
      ((i.elim 0 μ) + H).testBit b.val := by
  cases i with
  | none =>
    rw [offsetNet,literal,← bitsValue_bit ((wordConstant _).eval _) b,wordConstant_eval]
    simp only [BitVec.getLsbD_ofNat, b.isLt, decide_true, Bool.true_and, Option.elim_none, zero_add]
  | some j =>
    let x := number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)
    have hv : value ((tallyBits (.inl j)).eval x) = μ j := by
      change value ((route _).eval (number _)) = _
      rw [route_eval]
      exact bitsValue_ofFn ⟨μ j,hm j⟩
    rw [offsetNet,eval_comp,eval_pair,add_correct,leftWord_append,rightWord_append,eval_comp,resizeWord_value,
      literal,wordConstant_eval,BitVec.getLsbD,BitVec.toNat_add,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change (((value ((tallyBits (.inl j)).eval x)) % 2^idx + H % 2^idx) % 2^idx).testBit b.val = _
    rw [hv, ← Nat.add_mod, Nat.testBit_mod_two_pow]
    simp

private theorem pin_field_val (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i : Index (Fin D) (Fin h) H) (f : Fin (h+2)) :
    value ((Pins.field f).eval ((boxPinCodec h hβ hH).encode i)) = (pinWords hβ hH i f).val := by
  rw [Pins.field_value]
  exact congrArg (fun z : Fin (h+2) → VPVNP.BurstRAM.Word pin => (z f).val)
    ((arrayBits (h+2) pin).symm_apply_apply _)

/-- On actual pin words and unsigned tally bits, each selected wire has the
exact value used in the residue coefficient formula. -/
theorem queryBit_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool)
    (t : Query (Fin h) idx D J m ⊕ G) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (queryBit H t).eval (number (Sum.elim raw guess)) 0 =
      Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess t := by
  intro raw
  rcases t with (⟨tag,l,b⟩ | (⟨side,b⟩ | ⟨k,b⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit, ite_eq_left one]
      change (offsetNet idx H l).eval (number (Sum.elim raw guess)) b.rev = _
      rw [offset_value H l _ _ _ _ guess hm b.rev]
      cases l <;> simp [ResidueIndex.encode,encodeQuery,one,parameterShift,Fin.rev,Nat.sub_sub,Nat.add_comm]
      congr 1; omega
    · rw [queryBit, ite_eq_right one]
      change ((_ : Net pin).comp (resizeWord pin idx)).eval _ b.rev = _
      rw [resizeBit,eval_comp,pinBits,route_eval]
      by_cases zero : tag = 0
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode i := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH i]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode j := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH j]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,one,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
  · change ((_ : Net pin).comp (resizeWord pin (Nat.clog 2 D))).eval _ b = _
    rw [resizeBit,eval_comp,pinBits,route_eval]
    cases side <;> simp [raw,physicalInput,Function.comp_def,pin_field_val hβ hH,encodeQuery,
      addressWord, pinWords, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  · change ((_ : Net tally).comp (resizeWord tally m)).eval _ b = _
    rw [resizeBit,tallyBits,route_eval]
    have hv := bitsValue_ofFn (⟨δ k,hd k⟩ : Fin (2^tally))
    rw [show value (Sum.elim raw guess ∘ fun z => Sum.inl (Sum.inr (Sum.inr k,z))) = δ k from hv]
    rfl
  · simp [queryBit,number]

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI
end
