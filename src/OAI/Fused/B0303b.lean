-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0303ab
import OAI.Fused.B0106x1
import OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
import OAI.Fused.B0016
import OAI.Fused.B0255x2

-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMBoardNetwork
section
/-!
# The complete padded-pin query preprocessor

One advised Boolean network takes the actual two pin fields and the unsigned
team subtotals. Invalid pins produce zero. Valid pins select the exact joint
input of the field verifier, including a multiword addition of the advised
box radius.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ResiduePins ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped Classical

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

local notation "Source" => Physical h pin tally J ⊕ G
local notation "Target" => Query (Fin h) idx D J m ⊕ G

/-- All joint input pins, numbered exactly as in the chart verifier. -/
noncomputable def inputNet (H : ℕ) : BooleanNetwork (Fintype.card Source) (Fintype.card Target) :=
  vector (fun i => queryBit H ((Fintype.equivFin Target).symm i))

/-- Reject each invalid padded pin, and otherwise run the field verifier on
the prepared input. -/
noncomputable def guarded (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    BooleanNetwork (Fintype.card Source) 1 :=
  (((pinBits false).comp (Pins.guard h pin D H)).band ((pinBits true).comp (Pins.guard h pin D H))).band
    ((inputNet H).comp N)

/-- All preprocessed input bits, including the private guesses, agree with the
joint verifier input on a valid pin pair. -/
theorem inputNet_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (inputNet (idx := idx) (m := m) H).eval (number (Sum.elim raw guess)) =
      number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess) := by
  intro raw
  funext t
  rw [inputNet,eval_vector]
  exact queryBit_value hβ hH i j μ δ hm hd guess _

private theorem sideBits (side : Bool) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) :
    (pinBits side).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) =
      if side then col else row := by
  rw [pinBits,route_eval]
  cases side <;> rfl

/-- Full semantics on every pair of raw external pins, including out-of-box
words. The offsets and basis addresses come from the actual decoded indices. -/
theorem guarded_eval (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (N : BooleanNetwork (Fintype.card Target) 1)
    (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let codec := boxPinCodec h hβ hH
    let raw := physicalInput (tally := tally) row col μ δ
    (guarded H N).eval (number (Sum.elim raw guess)) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess)) 0 := by
  intro codec raw
  simp only [guarded, eval_band, eval_comp]
  rw [show (pinBits false).eval (number (Sum.elim raw guess)) = row from sideBits false row col μ δ guess,
      show (pinBits true).eval (number (Sum.elim raw guess)) = col from sideBits true row col μ δ guess]
  have check (b : Fin ((h+2)*pin) → Bool) : (Pins.guard h pin D H).eval b 0 = (codec.decode b).isSome :=
    Bool.eq_iff_iff.mpr (Pins.guard_correct hβ hH b)
  rw [check,check]
  cases hr : codec.decode row with
  | none => rfl
  | some i =>
    cases hc : codec.decode col with
    | none => rfl
    | some j =>
      obtain rfl := (codec.decode_eq_some row i).mp hr
      obtain rfl := (codec.decode_eq_some col j).mp hc
      rw [inputNet_value hβ hH i j μ δ hm hd guess]
      rfl

/-- A single output pin needs at most one width-indexed addition and two width
conversions. Constant zero, source selection and endianness use no extra gates. -/
theorem queryBit_count (H : ℕ) (t : Target) :
    ((queryBit H t : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      100*(idx+m+Nat.clog 2 D+1) := by
  have off (i : Option (Fin h)) :
      ((offsetNet idx H i : BooleanNetwork (Fintype.card Source) idx).net.count) ≤ 88*idx+6 := by
    cases i with
    | none => simp [offsetNet,literal,wordConstant_count]; omega
    | some j =>
      have hw := resizeWord_count tally idx
      have hAdd := add_count idx
      simp only [offsetNet,count_comp,count_pair,tallyBits,route_count,literal,wordConstant_count]
      omega
  rcases t with (⟨tag,i,j⟩ | (⟨side,j⟩ | ⟨l,j⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit,ite_eq_left one]
      simp only [pick,count_rewire]
      exact (off i).trans (by omega)
    · rw [queryBit,ite_eq_right one]
      simp only [pick,count_rewire, count_comp, pinBits,route_count, Pins.field,count_select]
      have := resizeWord_count pin idx
      omega
  · simp only [queryBit,pick,count_rewire,count_comp,pinBits,route_count,Pins.field,count_select]
    have := resizeWord_count pin (Nat.clog 2 D)
    omega
  · simp only [queryBit,pick,count_rewire,count_comp,tallyBits,route_count]
    have := resizeWord_count tally m
    omega
  · simp [queryBit]

/-- The physical-board preprocessing and both range guards have an explicit
polynomial budget, with one occurrence of the shared chart verifier. -/
theorem guarded_count (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    ((guarded H N : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      N.net.count + Fintype.card Target*(100*(idx+m+Nat.clog 2 D+1)) +
        2*((h+3)*(100*pin+25)) + 2 := by
  have hin := count_vector_le
    (fun t => (queryBit H ((Fintype.equivFin Target).symm t) : BooleanNetwork (Fintype.card Source) 1))
    (fun t => queryBit_count H ((Fintype.equivFin Target).symm t))
  have hguard := Pins.guard_count h pin D H
  simp only [guarded,inputNet,count_band,count_comp,pinBits,route_count]
  omega

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryBudget
section
/-! # Polynomial resource bounds for the shared §10.2 matrix-entry checker

Count the fixed input wires, the Boolean expansion of the field DAG, grid range checks
and the selected basis functional. The advice is the gate description consumed by the
fixed word-RAM interpreter. Its word width suffices for the entire description and the
valuation array at the same time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryField ResidueEntryInput

/-- Query bit count for the three exponents, two basis addresses and gadget multiplicities. -/
def queryWidth (h idx D labels m : ℕ) := 3*(h*idx) + 2*Nat.clog 2 D + labels*m

/-- Private grid and threshold guess width. -/
def guessWidth (h d w b : ℕ) := h*(d*w)+b

/-- Number of field inputs to the joint gadget DAG. -/
def fieldArity (h idx labels m : ℕ) := h + (h*idx+3) + labels*m

/-- Arity counts the exact number of live field input registers. -/
theorem gadget_card (σ J : Type*) [Fintype σ] [Fintype J] (idx m : ℕ) :
    Fintype.card (GadgetInput σ idx J m) = fieldArity (Fintype.card (Option σ)) idx (Fintype.card J) m := by
  simp only [GadgetInput,EntryInput,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,fieldArity]

/-- Number of gates in the shared field DAG including its input-controlled gadget product. -/
def gadgetBudget (charts h s qBits fieldBits idx labels m : ℕ) :=
  entryGateBudget charts h s qBits fieldBits idx + labels*(5*m+1)+1

/-- Boolean cost of verifying that each interpolation coordinate is nonzero and canonical. -/
def guardBudget (h d w : ℕ) := h*((d*(49*w+9)+d*(49*w+12)+3)+1)+1

/-- Boolean cost of selecting the addressed prime-field projection. -/
def projectBudget (D d w : ℕ) :=
  ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w))

/-- Gate budget of the complete joint checker, with the Fourier/gadget arithmetic DAG
supplied at gate count `dag`. The result measures AND/NOT transcript gates. -/
def jointBudget (h idx D d w labels m dag : ℕ) :=
  fieldArity h idx labels m * (d*w) * ResidueEntryInput.budget h idx D d w +
    dag*stepCost d w + d*w*w + guardBudget h d w + projectBudget D d w + 49*w + 9

/-- A valid upper bound for the field DAG may replace its actual gate count. -/
theorem jointBudget_mono_dag (h idx D d w labels m : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    jointBudget h idx D d w labels m k ≤ jointBudget h idx D d w labels m k' := by
  unfold jointBudget
  gcongr

/-- A sufficient width for two disjoint banks starting at zero, including
all six header words and the two Boolean constants. -/
def ramWidth (u v g : ℕ) := Nat.clog 2 (u+v+4*g+16)

/-- The complete binary advice length for three addressed gate fields and six header words. -/
def adviceBits (u v g : ℕ) := DiagonalResidueRAM.adviceWords g * ramWidth u v g

/-- Placing the valuation bank immediately after the advice bank leaves all query,
guess and gate addresses representable in the chosen width. -/
theorem addresses_fit (u v g : ℕ) :
    DiagonalResidueRAM.adviceWords g + 2 + u + v + g < 2^ramWidth u v g := by
  apply lt_of_lt_of_le _ (Nat.le_pow_clog Nat.one_lt_two _)
  unfold DiagonalResidueRAM.adviceWords
  omega

/-- Neither address in any serialized gate record is truncated by the chosen RAM width. -/
theorem rows_fit {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) (i : Fin g) :
    let row := DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program i
    row.left < 2^ramWidth u v g ∧ row.right < 2^ramWidth u v g := by
  have ha := DiagonalResidueRAM.rows_addresses (DiagonalResidueRAM.adviceWords g) c.program i
  exact ⟨ha.1.trans (addresses_fit u v g),ha.2.trans (addresses_fit u v g)⟩

/-- The serialized gate records of any instantiated checker, including its header,
have precisely the charged binary length. -/
theorem advice_length {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) :
    ((DiagonalResidueRAM.adviceData (w := ramWidth u v g)
      (List.ofFn (DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program))).length + 6) *
        ramWidth u v g = adviceBits u v g := by
  rw [DiagonalResidueRAM.adviceData_length,List.length_ofFn]
  rfl

/-- Polynomial counts of coordinates, bits and labels give polynomial public input width. -/
theorem polynomiallyBounded_queryWidth {h idx D labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n) :=
  (((PolynomiallyBounded.const 3).mul (hh.mul hi)).add ((PolynomiallyBounded.const 2).mul hD.clog)).add (hL.mul hm)

/-- The full tuple of guesses has polynomial bit length. -/
theorem polynomiallyBounded_guessWidth {h d w b : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w)
    (hb : PolynomiallyBounded b) :
    PolynomiallyBounded fun n => guessWidth (h n) (d n) (w n) (b n) :=
  (hh.mul (hd.mul hw)).add hb

/-- The arithmetic gate bound is polynomial in the chart gate count, dimensions and
binary widths of the extraction power, interpolation field and input multiplicities. -/
theorem polynomiallyBounded_gadgetBudget {charts h s qBits fieldBits idx labels m : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hh : PolynomiallyBounded h) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded qBits) (hf : PolynomiallyBounded fieldBits) (hi : PolynomiallyBounded idx)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => gadgetBudget (charts n) (h n) (s n) (qBits n) (fieldBits n)
      (idx n) (labels n) (m n) :=
  ((polynomiallyBounded_entryGateBudget hc hh hs hq hf hi).add
    (hL.mul (((PolynomiallyBounded.const 5).mul hm).add (PolynomiallyBounded.const 1)))).add
    (PolynomiallyBounded.const 1)

/-- Polynomial Boolean cost of an extension-field step, including the multiplication table. -/
theorem polynomiallyBounded_stepCost {d w : ℕ → ℕ}
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => stepCost (d n) (w n) := by
  refine ((PolynomiallyBounded.const 20000).mul (((hd.add hw).add (.const 2)).pow 6)).of_le ?_
  intro n
  exact stepCost_le (Nat.le_add_right _ _) (by omega : w n ≤ d n + w n + 1)

/-- Polynomiality of the complete checker gate budget. -/
theorem polynomiallyBounded_jointBudget {h idx D d w labels m dag : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) (hL : PolynomiallyBounded labels)
    (hm : PolynomiallyBounded m) (hg : PolynomiallyBounded dag) :
    PolynomiallyBounded fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n) := by
  let c := PolynomiallyBounded.const
  let ar := (hh.add ((hh.mul hi).add (c 3))).add (hL.mul hm)
  let dw := hd.mul hw
  let limb := (c 2000).mul ((hw.add (c 1)).pow 2)
  let sw := (c 49).mul hw
  let guard := (hh.mul ((((hd.mul (sw.add (c 9))).add (hd.mul (sw.add (c 12)))).add (c 3)).add (c 1))).add (c 1)
  let proj := ResidueEntryBasis.polynomiallyBounded_lookupBudget hD hw hD.clog
    (hw.add (hd.mul ((hw.add limb).add limb)))
  let ins := ResidueEntryInput.polynomiallyBounded_budget hh hi hD hd hw
  exact (((((((ar.mul dw).mul ins).add (hg.mul (polynomiallyBounded_stepCost hd hw))).add
    (dw.mul hw)).add guard).add proj).add sw).add (c 9)

/-- The full fixed description has polynomial bit length whenever the number of
public bits, private bits and shared gates is polynomially bounded. -/
theorem polynomiallyBounded_adviceBits {u v g : ℕ → ℕ}
    (hu : PolynomiallyBounded u) (hv : PolynomiallyBounded v) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded fun n => adviceBits (u n) (v n) (g n) :=
  let c := PolynomiallyBounded.const
  (((c 3).mul hg).add (c 6)).mul ((((hu.add hv).add ((c 4).mul hg)).add (c 16)).clog)

/-- Monotonicity of the advice-bit charge in the number of gates. -/
theorem adviceBits_mono (u v : ℕ) {g g' : ℕ} (h : g ≤ g') :
    adviceBits u v g ≤ adviceBits u v g' := by
  unfold adviceBits DiagonalResidueRAM.adviceWords ramWidth
  apply Nat.mul_le_mul
  · omega
  · exact Nat.clog_mono_right _ (by omega)

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryBudgetJoint
section
/-! # The complete Boolean entry verifier satisfies the polynomial budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryInput ResidueEntryOutput ResidueEntryVerifierCore
open ExactQuantumFactoring BooleanNetwork ResidueEntryField

variable {σ J K : Type*} [Fintype σ] [Fintype J] [Field K]
  {idx D d w m b p dag : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- Bound the actual numbered tape verifier using its gate-free grid, threshold and
column address routing, the index preprocessor, and the shared arithmetic DAG. -/
theorem joint_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count ≤
      jointBudget (Fintype.card (Option σ)) idx D d w (Fintype.card J) m dag := by
  let h := Fintype.card (Option σ)
  have hb := build_count B hp C (fieldNet (b := b) q H width B u)
    (valid p) yNet (project w B π) (ResidueEntryInput.budget h idx D d w) (fieldNet_count q H width B u)
  have hv := valid_count (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b) p
  have hπ := project_count (σ := σ) (idx := idx) (J := J) (m := m) (b := b) (w := w) B π
  simp only [yNet_count,Nat.add_zero,gadget_card] at hb
  apply hb.trans
  dsimp only [jointBudget,guardBudget,projectBudget,h]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left hv _) hπ) _) _

/-- A DAG gate upper bound controls both the instantiated Boolean circuit and its
complete serialized advice on the exact query and guess types. -/
theorem joint_resources (q H width k : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (hk : dag ≤ k) :
    let g := (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count
    let h := Fintype.card (Option σ)
    let L := Fintype.card J
    let T := jointBudget h idx D d w L m k
    g ≤ T ∧ adviceBits (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) g ≤
      adviceBits (queryWidth h idx D L m) (guessWidth h d w b) T := by
  dsimp only
  have h := (joint_count (b := b) q H width B hp C u π).trans (jointBudget_mono_dag _ _ _ _ _ _ _ hk)
  refine ⟨h,?_⟩
  rw [ResidueEntryInput.query_card,ResidueEntryInput.guess_card]
  exact adviceBits_mono _ _ h

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryOutputEvaluation
section
/-! # Acceptance of the binary residue-entry verifier on every raw guess -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open ResidueEntryInput ResidueEntryField ResidueEntryVerifierCore ResidueFourier ResidueBox
open scoped Classical

variable {σ J ι E K : Type*} [Fintype σ] [Fintype J] [Fintype ι]
  [Field E] [Field K] [Fintype K] {idx D m d w b p gates : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

/-- For fixed query data and arbitrary binary guesses, the common verifier
accepts exactly when the final word is below the projected interpolation
summand. Out-of-range limbs and zero grid points give value zero. -/
theorem build_eval_scalar (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g a (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g a (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val := by
  let query := encodeQuery idx H m e μ k row col δ
  let raw := number (Sum.elim query (encodeGuess grid y))
  let inputs := fieldNet (σ := σ) (idx := idx) (J := J) (m := m) (w := w) (b := b) q H width B (φ ∘ basis)
  let C' := build B hp C inputs (valid p) yNet (project w B π)
  let f (x : Option σ → Kˣ) : GadgetInput σ idx J m → K := Sum.elim
    (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
    (fun (j,i) => if (δ j).testBit i.val then (1 : K) else 0)
  let R (x : Option σ → Kˣ) := pathSummand φ q g a (basis row) e μ k x
  let limbs (i : Option σ) := limbWords d w (grid i)
  have guard := valid_eval hp query grid y
  have hg (hv : ∀ i, validLimbs p (limbs i)) (x : Option σ → Kˣ)
      (hx : ∀ i, (x i : K) = unpackScalar B (limbs i)) :
      C'.eval raw = true ↔ value y < (π col (R x)).val := by
    have hh := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw (f x) (π col (R x))
      (fun _ => fieldNet_represents_valid q H width hp B (φ ∘ basis) e μ k row col δ grid y x hv hx)
      (fun _ z hz => (project_eval hp B π H e μ k row col δ grid y z _ hz).trans
        (congrArg (fun a => (π col a).val) (hc x)))
    rw [yNet_eval query grid y] at hh
    exact hh.trans (and_iff_right (guard.mpr hv))
  change C'.eval raw = true ↔ value y < (packedValue B (fun x => π col (R x)) limbs).val
  rw [packedValue]
  split
  next hv => exact hg hv _ (fun _ => rfl)
  next hv =>
    have h := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw
      (fun _ => 0) 0 (fun ok => (hv (guard.mp ok)).elim) (fun ok => (hv (guard.mp ok)).elim)
    exact h.trans (by simp)

/-- Specialization to the product of gadget values specified by their multiplicity words. -/
theorem build_eval_packed (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (gadgets : J → E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val :=
  build_eval_scalar hp hb B φ basis π C q H width g (∏ j, gadgets j^δ j) e μ k row col δ hc grid y

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryVerifier
section
/-! # The single advised matrix-entry circuit

At one scale, the shared binary verifier is selected before the substituted row, live
column, gadget multiplicities and parameter exponents. Summing its Boolean outputs over
all private guesses gives the actual prime-field matrix entry of §10.2. The gate budget
only charges binary lengths and the dimensions of the chart, field bases, and gadget list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Count the accepted tapes of any field DAG giving the true summand at a fixed query. -/
theorem counted_scalar (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (hπ : ∀ j, (π j).comp φ.toLinearMap = BE.coord j)
    (hp : p < 2^w) (q H width : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) (a : E)
    {gates : ℕ} (C : Circuit K (GadgetInput σ idx J m) gates) (i j : Index (Fin D) σ H)
    (μ : Exponent σ) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id (Sum.elim
      (queryAssignment q H width idx x (ResidueIndex.encode idx H i.2.val μ j.2.val) 1 (φ (BE i.1)))
      (fun (l,b) => if (δ l).testBit b.val then 1 else 0)) =
        pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x) :
    let b := Nat.clog 2 p
    let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
    let F := build BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
    (∑ guess : Guess σ d w b → Bool, if F.eval (number (Sum.elim query guess)) then
      (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j := by
  intro b query F
  let R (x : Option σ → Kˣ) := π j.1 (pathSummand φ q g a (BE i.1) i.2.val μ j.2.val x)
  let S (z : Option σ → LimbWords d w) (y : Fin (2^b)) : ZMod p :=
    if y.val < (packedValue BK R z).val then 1 else 0
  let e := guessEquiv σ d w b
  have hb : b ≤ w := Nat.clog_le_of_le_pow hp.le
  have hbit (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
      (if F.eval (number (Sum.elim query (e.symm (z,y)))) then (1 : ZMod p) else 0) = S z y := by
    let grid := fun s => (limbWords d w).symm (z s)
    let bits := ((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y
    have hv := build_eval_scalar hp hb BK φ.toRingHom BE π C q H width g a i.2.val μ j.2.val
      i.1 j.1 δ hc grid bits
    have hval : value bits = y.val := congrArg Fin.val
      (((bitsEquiv b).trans BitVec.equivFin.toEquiv).apply_symm_apply y)
    have he : F.eval (number (Sum.elim query (e.symm (z,y)))) = true ↔
        y.val < (packedValue BK R z).val := by
      rw [show e.symm (z,y) = encodeGuess grid bits from rfl]
      dsimp only [F, query, R]
      simp only [hval, grid, Equiv.apply_symm_apply] at hv
      exact hv
    exact if_congr he rfl rfl
  calc
    _ = ∑ zy : (Option σ → LimbWords d w) × Fin (2^b), S zy.1 zy.2 := by
      rw [← e.symm.sum_comp (fun guess =>
        if F.eval (number (Sum.elim query guess)) then (1 : ZMod p) else 0)]
      exact Finset.sum_congr rfl fun zy _ => hbit zy.1 zy.2
    _ = ∑ z, ∑ y, S z y := Fintype.sum_prod_type _
    _ = _ := (packed_entry_count BK hp.le φ (BE.coord j.1) (π j.1) (hπ j.1) q hq g
      a (BE i.1) i.2.val μ j.2.val hwidth).symm

/-- A single shared binary network for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader_network (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ N : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
      N.net.count ≤ jointBudget h idx D d w (Fintype.card J) m dag ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if N.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hC⟩ := exists_gadgetEntryCircuit φ.toRingHom q H width idx s m hq hidx g hdeg hg gadgets
  let N := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  refine ⟨N, (joint_count (b := b) q H width BK hp C (φ ∘ BE) π).trans
    (jointBudget_mono_dag h idx D d w (Fintype.card J) m hk), ?_⟩
  intro i j μ hm δ hδ
  have hs := counted_scalar BE BK φ π hπ hp q H width hq g (hdeg ▸ hfield) (∏ l, gadgets l ^ δ l) C i j μ δ
    (fun x => hC (BE i.1) i.2.val μ j.2.val (fits_of_inBox i.2.property) hm
      (fits_of_inBox j.2.property) x δ hδ)
  simpa only [build, Transcript.circuit_eval] using hs

/-- A single binary circuit for all pins, exponents and gadget products. Its accepting
path count, reduced in the prime field, is the specified entry of the matrix in (10.1). -/
theorem exists_reader (BE : Module.Basis (Fin D) (ZMod p) E) (BK : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →ₐ[ZMod p] K) (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size
      idx (Fintype.card J) m
    ∃ gates ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ c : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) gates,
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if c.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨N, hN, hcount⟩ := exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s hq hidx
    g hdeg hfield hg gadgets
  refine ⟨N.net.count, hN, Transcript.circuit N 0, ?_⟩
  intro i j μ hm δ hδ
  simpa only [Transcript.circuit_eval] using hcount i j μ hm δ hδ

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
section
/-! # Singly exponential coefficient and exponent bounds suffice for short matrix entries

The available hypotheses are on binary sizes of the field cardinality, extraction power,
chart radius and interval. They yield polynomial query and guess lengths, gate count and
serialized advice length simultaneously in the manuscript's size parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueEntryField

/-- If the coefficient field embeds in the interpolation field, both basis dimensions
and the modulus fit the one interpolation-field bit bound. -/
theorem field_dimensions {p D d : ℕ} [Fact p.Prime] {E K : Type*} [Field E] [Field K]
    [Fintype E] [Fintype K] [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →+* K)
    (B₀ : Module.Basis (Fin D) (ZMod p) E) (B : Module.Basis (Fin d) (ZMod p) K) :
    D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  have hk := Nat.le_pow_clog Nat.one_lt_two (Fintype.card K)
  have he := (Fintype.card_le_of_injective φ φ.injective).trans hk
  exact ⟨(dimensions_le B₀ he).1,(dimensions_le B hk).1,by
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective⟩

private theorem size_pred_le_clog (n : ℕ) : (n-1).size ≤ Nat.clog 2 n := by
  apply Nat.size_le.mpr
  have := Nat.le_pow_clog Nat.one_lt_two n
  have : 0 < 2^Nat.clog 2 n := by positivity
  omega

/-- Under the paper's dimension and logarithmic cardinality/radius bounds all four
entry resources are polynomially bounded in the original index. Here `card` is the
interpolation field's cardinality, so `(card-1-1).size` is the width of the Fermat
exponent used by the circuit for the inverse of a nonzero grid element. -/
theorem polynomiallyBounded_paperResources {h charts s q H width card D d p labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hc : PolynomiallyBounded charts) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hwidth : PolynomiallyBounded fun n => Nat.clog 2 (width n))
    (hf : PolynomiallyBounded fun n => Nat.clog 2 (card n))
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m)
    (hfield : ∀ n, D n ≤ Nat.clog 2 (card n) ∧ d n ≤ Nat.clog 2 (card n) ∧ p n ≤ card n) :
    let idx := fun n => ResidueIndex.workWidth (q n) (H n) (width n)
    let b := fun n => Nat.clog 2 (p n)
    let w := fun n => b n + 1
    let dag := fun n => gadgetBudget (charts n) (h n) (s n) (q n - 1).size (card n - 1 - 1).size
      (idx n) (labels n) (m n)
    let gates := fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n)
    let u := fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n)
    let v := fun n => guessWidth (h n) (d n) (w n) (b n)
    PolynomiallyBounded u ∧ PolynomiallyBounded v ∧ PolynomiallyBounded gates ∧
      PolynomiallyBounded fun n => adviceBits (u n) (v n) (gates n) := by
  have hi := ResidueIndex.polynomiallyBounded_workWidth hq hH hwidth
  have hb := hf.of_le (fun n => Nat.clog_mono_right 2 (hfield n).2.2)
  have hw := hb.add (.const 1)
  have hD := hf.of_le fun n => (hfield n).1
  have hd := hf.of_le fun n => (hfield n).2.1
  have hqbits := hq.of_le fun n => size_pred_le_clog (q n)
  have hfbits := hf.of_le fun n => (Nat.size_le_size (show card n-1-1 ≤ card n-1 by omega)).trans
    (size_pred_le_clog (card n))
  have hdag := polynomiallyBounded_gadgetBudget hc hh hs hqbits hfbits hi hL hm
  have hgate := polynomiallyBounded_jointBudget hh hi hD hd hw hL hm hdag
  have hu := polynomiallyBounded_queryWidth hh hi hD hL hm
  have hv := polynomiallyBounded_guessWidth hh hd hw hb
  exact ⟨hu,hv,hgate,polynomiallyBounded_adviceBits hu hv hgate⟩

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryReaderExtension
section
/-! # Choosing a small interpolation field for the common binary entry reader

The circuit uses one field extension for the whole matrix family. Its order is at most
the ground-field order times one more than the width of the interpolation interval.
Only the bit length of this order enters the Boolean circuit and advice bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ExactQuantumFactoring Module ResidueFourier ResidueBox ResiduePins
open ResidueEntryInput ResidueEntryBudget ResidueIndex VPVNP
open scoped BigOperators Classical

universe u

private theorem gridField (E : Type u) [Field E] [Fintype E] (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : E →+* K),
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hw, hcard⟩ := exists_interpolation_field E width
  let _ : Fintype K := Fintype.ofFinite K
  exact ⟨↥K, inferInstance, inferInstance, algebraMap E K, hw, hcard⟩

private noncomputable def gridBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod p) K] : Basis (Fin (Module.finrank (ZMod p) K)) (ZMod p) K :=
  Module.finBasis _ _

/-- A bounded interpolation field with a numbered prime-field basis. This same field
can serve either the arbitrary scalar encoding or the gadget-product encoding. -/
theorem exists_bounded_grid_basis {E : Type u} [Field E] [Fintype E] (p : ℕ) [Fact p.Prime]
    [CharP E p] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K),
      ∃ (_ : E →ₐ[ZMod p] K) (d : ℕ) (_ : Basis (Fin d) (ZMod p) K),
      width < Fintype.card Kˣ ∧ Fintype.card K ≤ Fintype.card E * (width+1) ∧
      D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  obtain ⟨K, hK, hfinite, ιK, hwidth', hcard⟩ := gridField E width
  rw [Nat.card_eq_fintype_card] at hwidth' hcard
  let _ : CharP K p := charP_of_injective_ringHom ιK.injective p
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let φ : E →ₐ[ZMod p] K := { ιK with
    commutes' := DFunLike.congr_fun (RingHom.ext_zmod (ιK.comp (algebraMap _ _)) _) }
  let BK := gridBasis p K
  exact ⟨K, hK, hfinite, inferInstance, φ, _, BK, hwidth', hcard, field_dimensions φ.toRingHom BE BK⟩

/-- A common polynomially bounded binary reader for the multiplicative gadget query
at one scale, with explicit interpolation-field and bit-width bounds. -/
def GadgetEntryReader {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (m : ℕ) (gadgets : J → E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx (Fintype.card J) m) ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j

/-- Choose the actual interpolation extension, the limb basis and the common reader
before all basis and box indices. The resulting AND/NOT network has a resource bound
depending only on ground-field, degree, width and circuit-size parameters. -/
theorem exists_reader_over_base {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J]
    [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]
    {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (q H s m : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    GadgetEntryReader BE q hq H s g m gadgets := by
  unfold GadgetEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfinite, hAlgebra, φ, d, BK, hwidth', hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨c, hc, hcount⟩ := exists_reader_network (m := m) BE BK φ hp q H width s hq
    (workWidth_fit q H width) g rfl hwidth' hg gadgets
  refine ⟨N, hcard, hsize ▸ hwidth', _, hD, hd, hpN, c, ?_, hcount⟩
  rw [← hsize]; exact hc

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMEntry
section
/-! # The actual finite-opcode processor for the §10.2 residue matrix entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget
open scoped BigOperators Classical

variable {σ ι J E K : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Field K] [Fintype K]
variable {p idx D d w m : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

set_option maxHeartbeats 2000000 in
/-- Once per chart, choose the Boolean advice for the finite opcode table.
For every queried pair of pins and every vector of parameter and gadget
multiplicities, the prime-field reduction of the actual number of native
accepting traces equals the specified residue matrix entry. -/
theorem exists_native_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2 ^ w) (q H width s : ℕ) (hq : 0 < q)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let dag := gadgetBudget (Fintype.card ι) h s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    ∃ k ≤ jointBudget h idx D d w (Fintype.card J) m dag,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (Input σ idx D J m d w b))) k,
        ∀ (wordWidth : ℕ) (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8)
          (base advice : ℕ) (state : Bank wordWidth) (mem : Memory wordWidth),
        gateBase base (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) + k ≤ advice →
        advice + 3*k < 2^wordWidth →
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          let query := encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ
          (Nat.card (typedPaths (G := Guess σ d w b) pub mac base advice C query state mem) : ZMod p) =
            weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j := by
  intro h b dag
  obtain ⟨k,hk,C,count⟩ := ResidueEntryVerifier.exists_reader (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  refine ⟨k,hk,C,?_⟩
  intro W pub mac base advice state mem hspace hlimit i j μ hm δ hδ query
  have hh := typed_count (Q := Query σ idx D J m) (G := Guess σ d w b)
    pub mac base advice C query state mem ⟨hspace,hlimit⟩
  have cast := congrArg (fun z : ℤ => (z : ZMod p)) hh
  push_cast at cast
  refine cast.trans (Eq.trans ?_ (count i j μ hm δ hδ))
  apply Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end
