-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0303b
import OAI.Computability.BorderVNP.ResidueAdviceCircuit
import OAI.Fused.B0192x0
import OAI.Fused.B0305x0
import OAI.Fused.B0305x1
import OAI.Fused.B0275
import OAI.Fused.B0244
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Fused.B0259

-- SOURCE OAI.Computability.BorderVNP.ResidueEntryScalar
section
/-!
# Canonical binary encoding of an arbitrary matrix scalar

Lemma 10.1 allows any element of the finite coefficient field in a matrix query.
The input supplies its prime-field basis coordinates in binary. A linear-size
arithmetic circuit reconstructs the scalar, so one reader handles the entire
coefficient field without storing a table of its elements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring MvPolynomial
open scoped BigOperators Classical

/-- Little-endian base-two reconstruction using ring-valued bits. -/
def binaryValue {R : Type*} [Ring R] : (m : ℕ) → (Fin m → R) → R
  | 0, _ => 0
  | m+1, b => 2 * binaryValue m (b ∘ Fin.succ) + b 0

/-- Reconstruct the natural numeral inside the ring, in any characteristic. -/
theorem binaryValue_bits {R : Type*} [CommRing R] (m n : ℕ) (h : n < 2^m) :
    binaryValue m (fun i => if n.testBit i.val then (1 : R) else 0) = n := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [binaryValue, hn]
  | succ m ih =>
    let k := n >>> 1
    have hk : k < 2 ^ m := by rw [pow_succ] at h; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have hbits : (fun i : Fin (m+1) => if n.testBit i.val then (1:R) else 0) ∘ Fin.succ =
        (fun i => if k.testBit i.val then 1 else 0) := by
      funext i; simp [k, Nat.testBit_shiftRight, Nat.add_comm]
    have ht := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) k = n at ht
    rw [binaryValue, hbits, ih _ hk]
    cases hbit : n.testBit 0 <;> simp [hbit, Nat.bit] at ht ⊢ <;> rw [← ht] <;> push_cast <;> ring

/-- Formal evaluation commutes with binary reconstruction. -/
theorem map_binaryValue {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ) (b : Fin m → R) :
    φ (binaryValue m b) = binaryValue m (φ ∘ b) := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih => simp [binaryValue, ih, Function.comp_assoc, map_ofNat]

private theorem size_binaryValue {R σ : Type*} [CommRing R] (m : ℕ) (x : Fin m → σ) :
    circuitSize (binaryValue m (fun i => X (x i) : Fin m → MvPolynomial σ R)) ≤ 2*m := by
  induction m with
  | zero => simpa only [binaryValue, Nat.mul_zero, map_zero] using (circuitSize_C (σ := σ) (0:R)).le
  | succ m ih =>
    rw [binaryValue]
    let V := binaryValue m (fun i => (X (x i.succ) : MvPolynomial σ R))
    have hv : circuitSize V ≤ 2*m := ih (x ∘ Fin.succ)
    have hm := circuitSize_binOp_le .mul (C (2:R)) V
    have ha := circuitSize_binOp_le .add (C (2:R) * V) (X (x 0))
    simp only [BinOp.apply, circuitSize_C, circuitSize_X, Nat.zero_add, Nat.add_zero] at hm ha
    change circuitSize ((2 : MvPolynomial σ R) * V + X (x 0)) ≤ 2*(m+1)
    have bound : circuitSize (C (2:R) * V + X (x 0)) ≤ 2*(m+1) := by omega
    simpa only [map_ofNat] using bound

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]
variable {p idx D d w : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- The input coordinate words, interpreted through the field basis and embedding. -/
noncomputable def scalarPolynomial (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : MvPolynomial (GadgetInput σ idx (Fin D) m) K :=
  ∑ j, C (φ (BE j)) * binaryValue m (fun i => X (.inr (j,i)))

omit [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_size (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : circuitSize (scalarPolynomial σ idx m BE φ) ≤ D*(2*m+2) := by
  let term := fun j : Fin D => C (φ (BE j)) * binaryValue m
    (fun i => (X (.inr (j,i)) : MvPolynomial (GadgetInput σ idx (Fin D) m) K))
  have size_term (j : Fin D) : circuitSize (term j) ≤ 2*m+1 := by
    apply (circuitSize_binOp_le .mul ..).trans
    rw [circuitSize_C, Nat.zero_add]
    exact Nat.add_le_add_right (size_binaryValue m _) 1
  have size_sum (s : Finset (Fin D)) : circuitSize (∑ j ∈ s, term j) ≤ s.card*(2*m+2) := by
    induction s using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ idx (Fin D) m) (0:K)).le
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := size_term j
      exact (circuitSize_binOp_le .add ..).trans (by omega)
  simpa only [scalarPolynomial, term, Finset.card_univ, Fintype.card_fin] using size_sum Finset.univ

omit [Fintype σ] [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_eval (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (a : E) (hm : p ≤ 2^m) (z : GadgetInput σ idx (Fin D) m → K)
    (hz : ∀ j i, z (.inr (j,i)) = if (BE.coord j a).val.testBit i.val then 1 else 0) :
    eval z (scalarPolynomial σ idx m BE φ) = φ a := by
  rw [scalarPolynomial, map_sum]
  conv_rhs => rw [← BE.sum_repr a, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, eval_C, map_binaryValue]
  have e : eval z ∘ (fun i : Fin m => X (.inr (j,i))) =
      (fun i => if (BE.coord j a).val.testBit i.val then 1 else 0) := by
    funext i; rw [Function.comp_apply, eval_X, hz]
  rw [e, binaryValue_bits m _ ((ZMod.val_lt _).trans_le hm)]
  change φ (BE j) * ((BE.coord j a).val : K) = φ (BE.coord j a • BE j)
  have hs : BE.coord j a • BE j = ((BE.coord j a).val : E) * BE j := by
    rw [Algebra.smul_def, ← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_zmod_val]
  rw [hs, map_mul, map_natCast, mul_comm]

omit [Algebra (ZMod p) K] in
/-- One shared field circuit works for all additive-coordinate encodings of a coefficient,
all basis rows and all exponents. -/
theorem exists_scalar_dag (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (q H width idx s m : ℕ) (hq : 0 < q) (hm : p ≤ 2^m)
    (hw : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size
        (Fintype.card Kˣ-1).size idx + D*(2*m+2)+1,
      ∃ c : Circuit K (GadgetInput σ idx (Fin D) m) n, ∀ a b : E, ∀ e μ k : Exponent σ,
        Fits H e → Fits H μ → Fits H k → ∀ x : Option σ → Kˣ,
        c.eval id (Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (φ b))
          (fun (j,i) => if (BE.coord j a).val.testBit i.val then 1 else 0)) =
          pathSummand φ q g a b e μ k x := by
  let A := GadgetInput σ idx (Fin D) m
  let S := scalarPolynomial σ idx m BE φ
  obtain ⟨n, hn, c, hc⟩ := exists_rawEntryCircuit φ q H width idx s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨r, hr⟩ := circuitSize_spec S
  refine ⟨n+circuitSize S+1, Nat.add_le_add_right (Nat.add_le_add hn (scalar_size σ idx m BE φ)) _,
    c'.combine .mul r, ?_⟩
  intro a b e μ k he hμ hk x
  let y := queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)
  let z := Sum.elim y (fun j : Fin D × Fin m => if (BE.coord j.1 a).val.testBit j.2.val then (1:K) else 0)
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hμ hk x
  have hscalar : r.eval id z = φ a := by
    trans eval z r.polynomial
    · rw [Circuit.polynomial, Circuit.eval_hom]
      congr 1 <;> funext i <;> simp
    · rw [hr]
      exact scalar_eval idx m BE φ a hm z (fun _ _ => rfl)
  change (c'.combine .mul r).eval id z = _
  rw [Circuit.eval_combine, hbase, hscalar]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueEntryScalarReader
section
/-! # A single polynomial-size entry reader for all field coefficients

The word-bank interpretation here is the additive prime-field basis encoding, with one
word per coefficient. The sum ranges over actual binary guesses. It therefore supplies
the arbitrary-scalar computation in Lemma 10.1 independently of the multiplicative
gadget encoding needed later for §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open VPVNP ExactQuantumFactoring Module ResidueEntryBudget ResidueEntryInput
open ResidueFourier ResiduePins ResidueBox ResidueIndex ResidueEntryOutput
open ResidueEntryVerifierCore ResidueEntryField
open scoped BigOperators Classical

/-- A single shared bounded Boolean circuit for all arbitrary scalar queries at the
given scale, with canonical additive basis coordinates and an exact prime-field count. -/
def ScalarEntryReader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D (Fin D) b d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w D b
          (entryGateBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx + D*(2*b+2)+1) ∧
        ∀ (a : E) (μ : Exponent σ), Fits H μ → ∀ i j : Index (Fin D) σ H,
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H b i.2.val μ j.2.val i.1 j.1 (fun l => (BE.coord l a).val)) guess)) 0
            then (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j

/-- The concrete arbitrary-scalar reader on the bounded interpolation extension.
Both the field and the Boolean network are fixed before the coefficient, monomial
and two pin indices are supplied. -/
theorem exists_scalar_reader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D : ℕ}
    (BE : Basis (Fin D) (ZMod p) E) (q H s : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ScalarEntryReader BE q hq H s g := by
  unfold ScalarEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfin, hAlgebra, φ, d, BK, hfield, hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hc⟩ := exists_scalar_dag BE φ.toRingHom q H width idx s b hq
    (Nat.le_pow_clog Nat.one_lt_two p) (workWidth_fit q H width) g rfl hg
  let F := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  have budget := joint_count (b := b) q H width BK hp C (φ ∘ BE) π
  rw [Fintype.card_fin] at budget
  rw [hsize] at hk
  refine ⟨N, hcard, hsize ▸ hfield, d, hD, hd, hpN, F, budget.trans (jointBudget_mono_dag h idx D d w D b hk), ?_⟩
  intro a μ hm i j
  have h := counted_scalar BE BK φ π hπ hp q H width hq g hfield a C i j μ
    (fun l => (BE.coord l a).val) (fun x => hc a (BE i.1) i.2.val μ j.2.val
      (fits_of_inBox i.2.property) hm (fits_of_inBox j.2.property) x)
  simpa only [build, Transcript.circuit_eval] using h

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueGeometricReader
section
/-!
# The branch pin and entry reader for the signed universal table

The selected Frobenius power, common vector, distinguished index and both
shared readers precede the choice of the diagonal layout. The row circuit
bound is obtained directly from the chart advice that produced the place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResiduePins ResidueEntryVerifier Module IsLocalRing MvPolynomial
open scoped BigOperators Classical

universe u

variable {Pin Wire Proc E : Type*} [Fintype Wire] [Fintype Proc]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The literal equations used for the arithmetic branch of the signed paired family. -/
noncomputable abbrev signedAdviceEquations (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s)) :=
  advice.equations (numberedTable E (2*(k+1)) k s)
    (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
    (pairedDegreeExponent (k+1)) ((k+2)^(2*(k+1)))

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader_fixed (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro g h S H I size
  obtain ⟨r,hr,hbound,hfix,Ω,star,hstar,hcol⟩ :=
    geometric_branch_excludes_unit_evaluator (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  have hg (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := advice.equations_circuitSize ..
  refine ⟨r,hr,hbound,hfix,Ω,star,hstar,?_,?_,?_⟩
  · exact exists_scalar_reader p B (p^r) H size (pow_pos (Fact.out : p.Prime).pos r) g hg
  · intro J _ m gadgets
    exact exists_reader_over_base p B (p^r) H size m (pow_pos (Fact.out : p.Prime).pos r) g hg gadgets

  · intro layout encode Path _ μ a hex
    obtain ⟨j,hj⟩ := hcol layout encode Path μ a hex
    refine ⟨j, ?_⟩
    by_cases he : j = star
    · simpa only [ite_eq_left he] using hj
    · simpa only [ite_eq_right he] using hj

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  obtain ⟨r,hr,hb,_,Ω,star,hstar,reader,gadget,hex⟩ :=
    geometric_signed_reader_fixed (Pin := Pin) (Wire := Wire) p k s e advice branch B L hL
  exact ⟨r,hr,hb,Ω,star,hstar,reader,gadget,hex⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNestedCost
section
/-! # Uniform cost of the actual nested epoch DAG, including both boundary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

variable {k b T : ℕ} {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1)))

/-- The same outer tree consumes genuine subdivisions, all inner count fields,
and the returned rounded site bank at each successive epoch. -/
noncomputable def nestedSteps : Steps (k^b) T O (fun t => Slot k (G t) b) :=
  fun t ht => wrappedEpoch (pre t ht) (inner t ht) (post t ht)

/-- The fixed inner depth and fixed fan-in multiply the per-node cap by this
constant; the surrounding subdivision and rounding are each charged once. -/
def epochFactor (k b : ℕ) : ℕ := 2 + (k^b)*(1+b) + 2*(k^b)+4

theorem nestedSteps_size (hk : 0<k) (M : ℕ) (hM : 1≤M) (t : ℕ) (ht : t<T)
    (start : (pre t ht).size ≤ M) (finish : (post t ht).size ≤ M)
    (nodes : ∀ j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) :
    (nestedSteps inner pre post t ht).size + (2*(k^b)+4) ≤ epochFactor k b*M := by
  have htree := (flatEpoch_size (inner t ht) M nodes).trans (historyTreeCost_le hk 1 M b)
  have hinner : (flatEpoch (inner t ht)).size ≤ (k^b)*((1+b)*M) :=
    htree.trans (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; omega))
  have overhead : 2*(k^b)+4 ≤ (2*(k^b)+4)*M := Nat.le_mul_of_pos_right _ hM
  change (wrappedEpoch (pre t ht) (inner t ht) (post t ht)).size + _ ≤ _
  rw [wrappedEpoch_size]
  calc
    _ ≤ M + (k^b)*((1+b)*M) + M + (2*(k^b)+4)*M :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start hinner) finish) overhead
    _ = _ := by unfold epochFactor; ring

/-- The outer node's true guess type is the disjoint union of its inner guesses,
with no rank, motion ordinal, padding or duplicate witnesses added by nesting. -/
theorem nestedSlots_size (k b M : ℕ) (hk : 0<k) (G : ℕ → Type) [∀ j, Fintype (G j)]
    (fields : ∀ j<b, Fintype.card (G j) ≤ M) : Fintype.card (Slot k G b) ≤ epochFactor k b*M := by
  have h := (slot_card_le k G b M fields).trans (historyTreeCost_le hk 0 M b)
  refine h.trans ?_
  unfold epochFactor
  ring_nf
  omega

private theorem repeated_size {σ U : Type} [Fintype σ] [Fintype U] (k : ℕ) (f : Frame σ U) (n : ℕ) :
    everyLeaf (fun g : Frame σ U => g.size ≤ f.size) n (repeatLeaf k f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun _ => ih

set_option maxHeartbeats 1200000 in
/-- Both kinds of public work on the actual epoch circuit fit the strict 0.92
exponent. The bound is uniform over the physical circuits for every absolute
level and over the number of processors in the specified range. -/
theorem eventually_nested_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ < α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1≤growth) (hgrowth : τ*Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r*(n:ℝ)^(9/10:ℝ)) * (growth^T*width n α) * (logWidth r n:ℝ)^D
      ∀ (M : ℕ), (M:ℝ)≤cap →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        f.size+1 ≤ M → (∀ t (ht : t<T), (pre t ht).size ≤ M ∧ (post t ht).size ≤ M) →
        (∀ t (ht : t<T) j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) →
        (∀ t<T, ∀ j<b, Fintype.card (G t j) ≤ M) →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  have hteam : τ*Real.logb 2 ((k^b)^1 : ℕ) ≤ α := by simpa using hteams
  have hβ : 2*α+9/10+1/100+τ/2000 < (183:ℝ)/200 := by linarith
  obtain ⟨ω,hω,hwork⟩ := eventually_historyTreeCost_below 1 D hα hτ hτ' (pow_pos hk b) hteam hg hgrowth _ hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  let factor := epochFactor k b
  filter_upwards [hwork (factor*A) (by positivity),
    eventually_rpow_gap (show (183:ℝ)/200 < 92/100 by norm_num) (Q+1)] with n hb gap
  intro r hr hr' T cap M hM σ _ O W G _ _ _ f inner pre post hf hio hn hw
  have bound := hb r hr hr'
  dsimp only at bound
  simp only [Nat.one_mul] at bound
  have hcap : ((factor*M:ℕ):ℝ) ≤ (factor*A)*(r*(n:ℝ)^(9/10:ℝ))*(growth^T*width n α)*(logWidth r n:ℝ)^D := by
    push_cast
    calc
      _ ≤ factor*cap := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ = _ := by dsimp [cap]; ring
  have hfac : 0<factor := by dsimp [factor,epochFactor]; omega
  have hleaf : ((f.size+1:ℕ):ℝ) ≤ (factor*M:ℕ) := by exact_mod_cast hf.trans (Nat.le_mul_of_pos_left M hfac)
  let steps := nestedSteps inner pre post
  let fs := repeatLeaf (k^b) f T
  have hg := compile_size steps T le_rfl fs f.size (factor*M) (repeated_size _ _ _)
    (fun t ht => nestedSteps_size inner pre post hk M (by omega) t ht (hio t ht).1 (hio t ht).2 (hn t ht))
  have hs := slot_card_le (k^b) (fun t => Slot k (G t) b) T (factor*M)
    (fun t ht => nestedSlots_size k b M hk (G t) (hw t ht))
  have gate : ((compile steps T le_rfl fs).size : ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hg : ((compile steps T le_rfl fs).size : ℝ) ≤ historyTreeCost (k^b) (f.size+1) (factor*M) T).trans_lt
      (bound (f.size+1) (factor*M) (hleaf.trans hcap) hcap)
  have slots : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hs : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) ≤
        historyTreeCost (k^b) 0 (factor*M) T).trans_lt
      (bound 0 (factor*M) (by simpa using (Nat.cast_nonneg (factor*M)).trans hcap) hcap)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^(183/200:ℝ)) + r*(n:ℝ)^(183/200:ℝ) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left gate.le (Nat.cast_nonneg _)) slots
    _ = r*((Q+1)*(n:ℝ)^(183/200:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryWrappedProjection
section
/-! # Passing an all-word projection through a full prepared and returned epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork

variable {k b : ℕ} {V W G : ℕ → Type} [∀ j,Fintype (V j)] [∀ j,Fintype (W j)] [∀ j,Fintype (G j)]
variable {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

/-- The physical input preparation and final placement may use all child arrays.
When their geometric fields commute on arbitrary valuations and the true inner
kernels do as well, the whole epoch projects on every word and every flag. -/
theorem StepsProject.wrappedEpoch (project : StepsProject pick aug plain) (before : Y → X) (after : U → Z)
    (a : Frame X (Fin (k^b) × W 0)) (v : Frame Y (Fin (k^b) × V 0))
    (endA : Frame (X ⊕ W b) Z) (endV : Frame (Y ⊕ V b) U)
    (prep : ∀ x i j, a.eval x (i,pick 0 j) = v.eval (x ∘ before) (i,j))
    (post : ∀ x y j,endA.eval (Sum.elim x y) (after j) = endV.eval (Sum.elim (x ∘ before) (y ∘ pick b)) j)
    (xg : X ⊕ Slot k G b → Bool) (result : Result U) :
    (PackedHistoryCircuit.wrappedEpoch a aug endA).eval xg (Sum.map after id result) =
      (PackedHistoryCircuit.wrappedEpoch v plain endV).eval (xg ∘ Sum.map before id) result := by
  let x := xg ∘ Sum.inl
  let g := xg ∘ Sum.inr
  have left : xg = Sum.elim x g := by funext z; cases z <;> rfl
  have right : xg ∘ Sum.map before id = Sum.elim (x ∘ before) g := by funext z; cases z <;> rfl
  have mid : Sum.elim (a.eval x) g ∘ Sum.map (Prod.map id (pick 0)) id = Sum.elim (v.eval (x ∘ before)) g := by
    funext z; cases z with
    | inl z => exact prep x z.1 z.2
    | inr z => rfl
  have inside (r : Result (V b)) := (project.flatEpoch (Sum.elim (a.eval x) g) r).trans
    (congrArg (fun y => (PackedHistoryCircuit.flatEpoch plain).eval y r) mid)
  rw [right,left]
  cases result with
  | inr z =>
    cases z
    exact (wrappedEpoch_flag a aug endA x g).trans ((inside (.inr ())).trans (wrappedEpoch_flag v plain endV _ g).symm)
  | inl z =>
    let wa := fun j => (PackedHistoryCircuit.flatEpoch aug).eval (Sum.elim (a.eval x) g) (.inl j)
    let wv := fun j => (PackedHistoryCircuit.flatEpoch plain).eval (Sum.elim (v.eval (x ∘ before)) g) (.inl j)
    have root : wa ∘ pick b = wv := funext fun j => inside (.inl j)
    have terminal := post x wa z
    rw [root] at terminal
    exact (congrFun (wrappedEpoch_state a aug endA x g) (after z)).trans
      (terminal.trans (congrFun (wrappedEpoch_state v plain endV _ g) z).symm)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryTable
section
/-! # Shared geometry output words for a physically addressed profile reservation

The public row emitter can read all original pins, the physical profile bank, and the final
history state. Its reference to the history's validity flag is kept separate from the words.
Only profile bits are runtime queries to the installed gate table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork GeometryFrameEncoding Crossing

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b : ℕ}

/-- All fixed public inputs are encoded in the advised gate descriptions. The varying
queries are exactly the bits copied from the physical profile reservation. -/
def profilePins (x : σ → Bool) : σ ⊕ Fin reserve → (Fin reserve ⊕ Fin 0) ⊕ Bool :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ Sum.inl)

omit [Fintype σ] in
/-- Semantic interpretation of this literal pin table. -/
theorem profilePins_eval (x : σ → Bool) (word : Fin reserve → Bool) :
    (fun i => (profilePins x i).elim (Sum.elim word Fin.elim0) id) = Sum.elim x word := by
  funext i; cases i <;> rfl

/-- Retain the exact profile validity wire while sharing its entire history evaluation among
all public sparse output rows. The emitter may refer back to an earlier raw profile field. -/
noncomputable def exportRows (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) : Frame (σ ⊕ Fin reserve) (Outputs o b) :=
  let take : (σ ⊕ Fin reserve) ⊕ V → (σ ⊕ Fin reserve) ⊕ (V ⊕ Unit) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let h := paddedFrame history order fit
  (parallelFrame (emit.subst (Frame.initial take)) (Frame.initial (Sum.inr ∘ Sum.inr))).subst h.withInput

/-- Reading an emitted bit uses the true public pins and represented terminal state. -/
theorem exportRows_bit (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) (p : Fin o × Fin b) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inl p) =
      emit.eval (Sum.elim (Sum.elim x word) (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) p := by
  simp only [exportRows,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [paddedFrame_state]

/-- The complete row emitter preserves the canonical profile test. -/
theorem exportRows_valid (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word := by
  simp [exportRows,paddedFrame_valid]

/-- The final compiled geometry advice uses the history and emitter gates exactly once, plus
three gates per padding bit and a constant guard cost. -/
theorem exportRows_size (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :
    (GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)).size ≤
      4*(history.size+emit.size+3*(reserve-active)+3) := by
  apply (GeometryFrameEncoding.size_le ..).trans
  have h := paddedFrame_size history order fit
  simp only [exportRows,Frame.subst_size,parallelFrame_size,Frame.initial_size,Frame.withInput_size]
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSiteFrame
section
/-!
# Computing a moved terminal site's tile from its stored row

The input is a relative catalog index and the product deck coordinates. Deep
levels use modular quaternion arithmetic. The finitely many shallow levels
use finite residue tables with the same geometric semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Shortening.Catalog Shortening.PublicRelative Epoch
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {I : Type} [Fintype I] {q a : ℕ} (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))

/-- Stored relative catalog tag and tile coordinates at a lifted site. -/
noncomputable def liftRow (l : ℕ) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun t => decide (t=(⟨normalize x,hx⟩ : ↥S))) (tileWord enum l x)

/-- Geometric interpretation of the modular output on all attained rows. -/
def MovesSite {g : I → Cover.Frame.SL} (l : ℕ)
    (f : Frame (↥S ⊕ ProductSlots q (l+2*a)) (ProductSlots q l)) : Prop :=
  ∀ x (hx : normalize x ∈ S), f.eval (liftRow enum S (l+2*a) x hx) =
    tileWord enum l (motion (Equiv.refl I) g x)

private theorem deep_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MovesSite (a := a) enum S (g := g) (d+2*a) f ∧
      f.size ≤ C*(d+1)^k := by
  let rel (t : ↥S) (i : Fin q) := (t.val (enum i)).toSL2R
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := Empty) (fun i : Fin q => hg (enum i))
  refine ⟨C+90*q*(6*a+2)+S.card, max 1 k,?_⟩
  intro d hd
  let l := d+2*a
  let X := ↥S ⊕ ProductSlots q (l+2*a)
  obtain ⟨f,hsize,he⟩ := h d hd (Equiv.refl _) rel (fun _ _ j => j.elim)
  let pins : ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q (l+2*a)) → Expr X := Sum.elim
    (fun t => .input (.inl t)) (Sum.elim (fun s => .const (productWires l (fun _ : Fin q => 1) s))
      (fun s => .input (.inr s)))
  let read := (Frame.initial id).step pins
  refine ⟨(f.select Sum.inl).subst read,?_,?_⟩
  · intro x hx
    let t : ↥S := ⟨normalize x,hx⟩
    let one (i : Fin q) : gamma 1 := 1
    let old i := carry x (enum i)
    have hr : read.eval (liftRow enum S _ x hx) =
        rowInput t (fun i => (one i : Deck l)) (fun i => (old i : Deck (l+2*a))) := by
      funext j
      rcases j with u | s | s <;> simp [read,pins,liftRow,rowInput,Expr.eval,one,old,t,tileWord]
    funext j
    rw [Frame.subst_eval,hr,Frame.select_eval,he t one old]
    change deckWires l (Cover.Frame.frameCarry (gammaSL 1 1 * (g (enum j.1) *
      (gammaSL 1 (carry x (enum j.1)) * (normalize x (enum j.1)).toSL2R))) : Deck l) j.2 = _
    rw [map_one,one_mul]
    unfold Cover.Frame.frameCarry
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
    rfl
  · have hr := Frame.step_size_le (Frame.initial (id : X → X)) pins 1 (by
        rintro (t | s | s) <;> rfl)
    have hout : read.size ≤ S.card + 90*q*(l+1)+90*q*(l+2*a+1) := by
      simpa [read,ProductSlots,StackFrame.Slots,width,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,
        Nat.mul_assoc,Nat.add_assoc] using hr
    have hu : (d+1)^k ≤ (d+1)^max 1 k := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hlin : d+1 ≤ (d+1)^max 1 k := (pow_one (d+1)).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [Frame.subst_size,Frame.select_size]
    -- Wiring the fixed unit shift uses one gate per field.
    have h1 : S.card ≤ S.card*(d+1)^max 1 k := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hl : (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1)^max 1 k :=
      (show (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1) by dsimp [l]; nlinarith).trans
        (Nat.mul_le_mul_left _ hlin)
    have h₂ := Nat.mul_le_mul_left (90*q) hl
    have h₃ := Nat.mul_le_mul_left C hu
    rw [Nat.mul_add] at h₂
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega

/-- The quotient point represented by a tile and a relative position. -/
private noncomputable def pointFromTile (l : ℕ) (z : UpperHalfPlane) : Deck l → Surface l :=
  Quotient.lift (fun b : gamma 1 => projectPoint l (gammaSL 1 b • z)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have hc : b.val * a.val⁻¹ ∈ gamma l := (gammaNormal _).mem_comm h'
    let c : gamma l := ⟨_,hc⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • z) = _
    simp [mul_smul])

private theorem small_frame {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (d : ℕ) :
    ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f := by
  let l := d+2
  let z := l+2*a
  let A := ↥S × (Fin q → Deck z)
  let enc (v : A) : ↥S ⊕ ProductSlots q z → Bool :=
    Sum.elim (fun t => decide (t=v.1)) (productWires z v.2)
  let point (v : A) : SurfaceHost I z :=
    WithLp.toLp 2 fun i => pointFromTile z (v.1.val i) (v.2 (enum.symm i))
  let table (v : A) := productWires l fun i => productAddress (d+1)
    (productMotion l (Equiv.refl _) hg (point v)) (enum i)
  have inj : Function.Injective enc := by
    intro x y eqn
    apply Prod.ext
    · have hh := congrFun eqn (.inl x.1)
      simpa [enc] using hh
    · funext i
      apply deckWires_injective z
      exact funext fun j => congrFun eqn (.inr (i,j))
  obtain ⟨f,_,hf⟩ := lookupFrame enc inj table
  refine ⟨f,?_⟩
  intro x hx
  let key : A := (⟨normalize x,hx⟩,fun i => (carry x (enum i) : Deck z))
  have hp : point key = productProjection z x := by
    ext1 i
    change pointFromTile z (normalize x i) (carry x (enum (enum.symm i)) : Deck z) = _
    rw [Equiv.apply_symm_apply]
    change projectPoint z (gammaSL 1 (carry x i) • normalize x i) = _
    rw [carry_smul_normalize]; rfl
  have he : liftRow enum S z x hx = enc key := rfl
  rw [he,hf]
  change productWires l (fun i => productAddress (d+1) (productMotion l (Equiv.refl _) hg (point key)) (enum i)) = _
  rw [hp]; rfl

/-- For every output level at least two the actual rounded site address is
read by a polynomial-size shared circuit. The constants depend only on the
fixed motion and catalog. -/
theorem site_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d, ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f ∧ f.size ≤ C*(d+3)^k := by
  obtain ⟨C,k,hdeep⟩ := deep_frames enum S hg
  choose f hf using fun i : Fin (2*a) => small_frame enum S hg i.val
  let M := Finset.univ.sup (fun i => (f i).size)
  refine ⟨C+M,k,?_⟩
  intro d
  by_cases hd : d+1 < 2*a
  · let i : Fin (2*a) := ⟨d,by omega⟩
    refine ⟨f i,hf i,(Finset.le_sup (f := fun i => (f i).size) (Finset.mem_univ i)).trans ?_⟩
    exact (Nat.le_add_left M C).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*a ≤ d+1 by omega)
    have hz : d+2 = (u+1)+2*a := by omega
    obtain ⟨y,hy,hs⟩ := hdeep (u+1) (by omega)
    rw [hz]
    refine ⟨y,hy,hs.trans ?_⟩
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) _)

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI
end
