-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0099x5
import OAI.Computability.VPVNP.CircuitGrammar
import OAI.Fused.B0098x0
import Mathlib.Data.Nat.Log
import OAI.Fused.B0022
import OAI.Fused.B0115
import OAI.Fused.B0084x2
import OAI.Fused.B0071x5a

-- SOURCE OAI.Computability.BorderVNP.ParseTable
section
/-! # The integral coefficient map of Lemma 2.2

The same table describes every degree-`k + 1` coefficient, including monomials with
repeated variables. The number of states accommodates every shared circuit of size at
most the gate bound. Each coordinate is a sum of the parameter monomials of its parses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- A full output coordinate of a universal integral grammar. -/
noncomputable def coordinate {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    MvPolynomial (GrammarLabel V H n) ℤ :=
  ((universalGrammar V H n).eval d h).coeff e

/-- Every coefficient polynomial has degree at most the number of nodes in its parses. -/
theorem coordinate_degree {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (coordinate d h e).totalDegree ≤ 2 * d.val + 1 :=
  (universalGrammar_coeff_isHomogeneous d h e).totalDegree_le

/-- Every parse with the requested leaf exponents contributes exactly its label monomial. -/
theorem coordinate_eq_sum {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    coordinate d h e =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves.map (fun i => Finsupp.single i 1)).sum = e then
          monomial (histogram d h p) (1 : ℤ) else 0 := by
  classical
  rw [coordinate, eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul, list_prod_X_eq_monomial, coeff_monomial, universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all

/-- The coefficients count parses, so their absolute values sum to at most the number of
labelled parse trees. This gives the logarithmic coefficient norm bound in Lemma 2.2. -/
theorem coordinate_norm_le {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| ≤
      ((4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card V ^ (d.val + 1) : ℕ) : ℤ) := by
  classical
  have hpos (a) : 0 ≤ (coordinate d h e).coeff a := by
    rw [coordinate_eq_sum, coeff_sum]
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> simp [coeff_monomial, apply_ite]
  have hval : (eval (fun _ => (1 : ℤ))) (coordinate d h e) =
      ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| := by
    simp [eval_eq, abs_of_nonneg (hpos _)]
  rw [← hval, coordinate_eq_sum, map_sum]
  calc
    _ ≤ ∑ _ : OrderedParse V H d.val, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> simp [eval_monomial]
    _ ≤ _ := by simpa using (Int.ofNat_le.mpr (card_orderedParse_le V H d.val))

/-- Number of states for a table accepting circuits with at most `s` gates. -/
abbrev State (V : Type*) [Fintype V] (s : ℕ) := Fin (Fintype.card V + s + 1)

/-- The simultaneous polynomial map to all degree-`k + 1` coefficients. -/
noncomputable def table (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    MvPolynomial (GrammarLabel V (State V s) (k + 1)) ℤ :=
  coordinate (Fin.last k) (0 : State V s) e.val

/-- The table uses polynomially many parameters in the arity, size and output degree. -/
theorem parameter_count_le (V : Type*) [Fintype V] (k s : ℕ) :
    Fintype.card (GrammarLabel V (State V s) (k + 1)) ≤
      (Fintype.card V + s + 1) * Fintype.card V +
        (k + 1) ^ 2 * (Fintype.card V + s + 1) ^ 3 := by
  simpa only [State, Fintype.card_fin] using card_grammarLabel_le V (State V s) (k + 1)

/-- Every degree-component vector attainable with at most `s` gates has one simultaneous
parameter assignment to the universal table. This includes circuits with arbitrary constants. -/
theorem circuitImage_subset {K : Type*} [Field K] (V : Type*) [Fintype V] (k s : ℕ) :
    circuitImage K V (k + 1) s ⊆
      Set.range (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e)) := by
  rintro y ⟨m, hm, c, rfl⟩
  obtain ⟨g, hg⟩ := c.exists_parseGrammar_fin (k + 1) (Fintype.card V + s + 1) (by omega)
  refine ⟨g.labelValue, funext fun e => ?_⟩
  change g.specializeLabels (((universalGrammar V (State V s) (k+1)).eval (Fin.last k) 0).coeff e.val)
    = c.polynomial.coeff e.val
  rw [g.specialize_coefficient]
  have h : g.eval (Fin.last k) 0 = homogeneousComponent (k + 1) c.polynomial :=
    hg (Fin.last k)
  exact (congrArg (fun p : MvPolynomial V K => p.coeff e.val) h).trans
    (congrFun (coeffVector_homogeneousComponent (k + 1) c.polynomial) e)

/-- A border-size bound places the whole coefficient vector in the table's image closure. -/
theorem geometricApprox_mem_tableClosure {K : Type*} [Field K] (V : Type*) [Fintype V]
    {k s : ℕ} {p : MvPolynomial V K} (hp : geometricApprox (k + 1) s p) :
    coeffVector (k + 1) p ∈ imageClosure (Set.range
      (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e))) :=
  imageClosure_mono (circuitImage_subset V k s) hp

end ParseTable

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWeights
section
/-! # Binary parameter factors for a batch of coefficient queries

In Lemma 2.3 each parameter has one unary factor per count bit for the entire
batch. Sorting and checking the records must preserve the multiplicities in the
sum below. No parameter value is copied once per occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- The contribution of the low `w` bits of a natural number to its binary value. -/
private theorem low_sum (a w : ℕ) :
    (∑ j ∈ Finset.range w, if a.testBit j then 2 ^ j else 0) = a % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have expand := Nat.mod_add_div (a % (2^w * 2)) (2^w)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at expand
    have bound := Nat.mod_lt (a / 2^w) (by decide : 0 < 2)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : a / 2^w % 2 = 1
    · simpa [he] using expand
    · have hz : a / 2^w % 2 = 0 := by omega
      simpa [hz] using expand

/-- The product of unary weights for a fixed parameter reads exactly its count. -/
theorem prod_unary {R : Type*} [CommMonoid R] (z : R) {w a : ℕ} (ha : a < 2 ^ w) :
    (∏ j : Fin w, if a.testBit j.val then z ^ (2 ^ j.val) else 1) = z ^ a := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if a.testBit j then z ^ (2^j) else 1)]
  convert (Finset.prod_pow_eq_pow_sum (Finset.range w)
    (fun j => if a.testBit j then 2^j else 0) z) using 1
  · apply Finset.prod_congr rfl
    intro j _
    split <;> simp
  · rw [low_sum, Nat.mod_eq_of_lt ha]

variable {H : Type*} [Fintype H] {m n r : ℕ}

/-- Histogram of the parameter uses in the whole ordered batch. -/
noncomputable def counts (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) : GrammarLabel (Fin m × Bool) H n →₀ ℕ :=
  ∑ i, histogram d h (p i).1

/-- No count exceeds the total number of parse nodes in the batch. -/
theorem count_le (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) (j : GrammarLabel (Fin m × Bool) H n) :
    counts d h x p j ≤ r * (2*d.val + 1) := by
  classical
  rw [counts, Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin r, (2*d.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← histogram_sum d h (p i).1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = _ := by simp

/-- Multiplying full-batch query polynomials and expanding gives one monomial for each
ordered tuple of valid parses, with its original multiplicity. -/
theorem product_eq_sum (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), monomial (counts d h x p) (1 : ℤ) := by
  classical
  simp only [labelQuery_eq_sum_histogram, Fintype.prod_sum, counts, monomial_sum_one]

/-- Lemma 2.3's parameter weights: each pair of a parameter and count bit appears at a
single fixed position, irrespective of how many occurrences chose that parameter. -/
theorem product_eq_binary_weights (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    let w := Nat.clog 2 (r * (2*d.val + 1) + 1)
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), ∏ j : GrammarLabel (Fin m × Bool) H n, ∏ b : Fin w,
        if (counts d h x p j).testBit b.val then
          (X j : MvPolynomial _ ℤ) ^ (2 ^ b.val) else 1 := by
  classical
  dsimp only
  rw [product_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun j _ => (prod_unary _ ?_).symm
  exact (Nat.lt_succ_of_le (count_le d h x p j)).trans_le (Nat.le_pow_clog (by decide) _)

end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSubstitution
section
/-!
# Substitution in the signed contraction

The two physical contractions in (11.1) have the same topology. A link has a
single summation index, a literal has its prescribed value, and a pin bit is
read at its prescribed processor position. The full degree-component table
is kept until the substitution into the query polynomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

/-- A physical bit position holds a literal, a bit from the extra pin field,
or a link shared with another processor. -/
inductive InputSlot (Pin Wire : Type*) where
  | literal (bit : Bool)
  | pin (index : Pin)
  | link (index : Wire)

/-- Read one physical input position for a fixed pin and link assignment. -/
def InputSlot.read {Pin Wire : Type*} (pins : Pin → Bool) (links : Wire → Bool) :
    InputSlot Pin Wire → Bool
  | .literal bit => bit
  | .pin i => pins i
  | .link i => links i

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] {n : ℕ}

/-- A link assignment and pin value address one coefficient of the full
degree-`n` table at each processor. -/
noncomputable def pairedQuery (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) (links : Wire → Bool) (proc : Proc) :
    DegreeMonomial (Fin n × Bool) n :=
  ⟨VPVNP.pairedExponent (fun j => (layout proc j).read pins links),
    by simp [VPVNP.pairedExponent, Finsupp.degree_single]⟩

/-- The integer live value `Z` includes the signs and the actual clock in
each processor's universal machine. -/
noncomputable def signedContraction (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) : ℤ :=
  ∑ links, ∏ proc, signedCount (fun j => (layout proc j).read pins links)

/-- Expanding each processor into its canonical choices recovers the signed
sum over the physical links and independent local machine paths. -/
theorem signedContraction_eq_paths (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) :
    signedContraction layout pins =
      ∑ links, ∑ w : Proc → Fin (n ^ 100) → Bool,
        ∏ proc, signedWitness (fun j => (layout proc j).read pins links) (w proc) := by
  simp only [signedContraction, signedCount_eq_sum_witnesses, Fintype.prod_sum]

/-- The live contraction is the evaluation of exactly the polynomial used
for substitution, at the coefficients of the signed universal family. -/
theorem live_eq_eval {K : Type*} [CommRing K]
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (Pstar n)))
        (queryPolynomial K (pairedQuery layout pins)) := by
  rw [eval_queryPolynomial]
  simp [signedContraction, coeffVector, pairedQuery, coeff_map]

/-- For each pin, compose its query polynomial with the universal integral
parse table and then take coefficients in the chosen characteristic. -/
noncomputable def substituted (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    MvPolynomial
      (VPVNP.GrammarLabel (Fin (k + 1) × Bool) (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1)) K :=
  ∑ links, ∏ proc,
    map (Int.castRingHom K) (ParseTable.table _ k s (pairedQuery layout pins links proc))

/-- Each processor contributes one coordinate of degree at most `2n−1`,
where `n=k+1`, before the links are summed. -/
theorem substituted_degree_le (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤ Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _proc : Proc, (2*k+1) := by
      apply Finset.sum_le_sum
      intro proc _
      let f := ParseTable.table _ k s (pairedQuery layout pins links proc)
      have hmap : (map (Int.castRingHom K) f).totalDegree ≤ f.totalDegree :=
        Finset.sup_mono (support_map_subset _ _)
      exact hmap.trans (ParseTable.coordinate_degree ..)
    _ = _ := by simp

/-- The bound `L = R h (2^b−1)` chosen in Section 11 covers each full row
polynomial using the prescribed exponent width. -/
theorem substituted_degree_budget (K : Type*) [CommRing K] (k s r R h : ℕ) (hh : 1 ≤ h)
    (layout : (Fin R × Fin r) → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤
      R * h * (2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1) := by
  apply (substituted_degree_le ..).trans
  have hclog := Nat.le_pow_clog (by decide : 1 < 2) (r * (2*k+1) + 1)
  have hw : r * (2*k+1) ≤ 2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1 := by omega
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  exact (Nat.mul_le_mul_left _ hw).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Evaluating a substituted contraction at one assignment of the table
parameters gives the evaluation of its query polynomial on the table output. -/
theorem eval_substituted {K : Type*} [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (v : VPVNP.GrammarLabel (Fin (k + 1) × Bool)
      (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1) → K) :
    eval v (substituted K k s layout pins) =
      eval (fun e => eval₂ (Int.castRingHom K) v (ParseTable.table _ k s e))
        (queryPolynomial K (pairedQuery layout pins)) := by
  simp only [substituted, map_sum, map_prod, eval_map, eval_queryPolynomial]

/-- If the signed polynomial is in the border image, all live pin values
belong *jointly* to the closure of the substituted contractions. One common
parameter assignment supplies every coordinate of that image. -/
theorem live_mem_substitutedClosure {K : Type*} [Field K] {k s : ℕ}
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire)
    (h : geometricApprox (k + 1) s (map (Int.castRingHom K) (Pstar (k + 1)))) :
    (fun pins => (signedContraction layout pins : K)) ∈
      imageClosure (Set.range (fun v pins => eval v (substituted K k s layout pins))) := by
  have htable := ParseTable.geometricApprox_mem_tableClosure _ h
  have hjoint := imageClosure_polynomial htable
    (fun pins => queryPolynomial K (pairedQuery layout pins))
  simp_rw [← live_eq_eval] at hjoint
  apply imageClosure_mono _ hjoint
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨v, funext (eval_substituted k s layout · v)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueDiagonalRow
section
/-!
# The row equation of the boundary diagonal

Each substituted signed contraction is a polynomial in the *regular outputs*
of the chart. Applying the branch pin to its monomials produces the row
equation with the actual signed live value. The residue is taken only after
the complete contraction has been formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype β] [Fintype ι]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]

/-- A matrix equality from the residue construction gives the scalar equation
on any substituted row, in terms of the entry evaluator on that row. -/
theorem pinRow_of_action (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (Ω : Index β σ H → ZMod p)
    (A : MvPolynomial σ E) (z : ZMod p) (i : Index β σ H)
    (ha : (∑ μ ∈ A.support, weights B H q hq g (.id E)
      (Residue.mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h A * Ω h = z * Ω i := by
  have he := congrFun ha i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  have hμ : parameterShift = (fun μ : σ →₀ ℕ => Residue.mixedIndex (polynomialIndex μ)) := by
    funext μ i
    cases i <;> rfl
  simpa only [pinEntry_eq_support_sum, entryWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    hμ] using he

/-- Parameters of the full parse table for the paired signed family. -/
abbrev PairedParameters (k s : ℕ) :=
  VPVNP.GrammarLabel (Fin (k+1) × Bool) (ParseTable.State (Fin (k+1) × Bool) s) (k+1)

/-- Applying Lemma 10.1 to the actual polynomial of (11.1) gives the row tested
against the signed live contraction. The same chart and pin may be used for every
choice of layout and literal/pin bits. -/
theorem signed_pinRow {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] (k s : ℕ)
    (φ : E →+* LaurentSeries κ) (v : PairedParameters k s → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (PairedParameters k s)) E)
    (Ω : Index β (PairedParameters k s) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (PairedParameters k s) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : (substituted E k s layout pins).totalDegree ≤ L)
    (hy : ∀ e, 0 ≤ (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).order)
    (hc : ∀ e, (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1))) e))
    (i : Index β (PairedParameters k s) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (substituted E k s layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let Y (e : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :=
    map (Int.castRingHom E) (ParseTable.table _ k s e)
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1)))
  let Q := queryPolynomial (ZMod p) (pairedQuery layout pins)
  have hY (e) : eval₂Hom φ v (Y e) = eval₂ (Int.castRingHom (LaurentSeries κ)) v
      (ParseTable.table _ k s e) := by
    change eval₂ φ v (map _ _) = _
    rw [eval₂_map, Subsingleton.elim (φ.comp (Int.castRingHom E)) (Int.castRingHom (LaurentSeries κ))]
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v Y c (fun e => (hY e).symm ▸ hy e) (fun e => (hY e).symm ▸ hc e) Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) Y Q = substituted E k s layout pins :=
    substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from (live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _ hL _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI
end
