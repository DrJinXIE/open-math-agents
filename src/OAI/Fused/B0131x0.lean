-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0110x2
import OAI.Fused.B0070x4
import Mathlib.RingTheory.Localization.Away.Basic
import OAI.Fused.B0099x9
import Mathlib.Algebra.Polynomial.AlgebraMap

-- SOURCE OAI.Computability.BorderVNP.TransferIntegerGraph
section
/-!
# Uniform projections from an integer weighted CNF

The graph sizes in §12 depend only on the clauses. We construct the Hamiltonian
projection over the integers and the permanent projection over the localization
of the integers at two. Changing the coefficient ring then preserves the same
source sizes and the same choices of variable labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S] {k : ℕ}

/-- Keep the variable labels of a projection and apply a ring homomorphism to its scalars. -/
def castProjection (f : R →+* S) (w : Projection R σ τ) : Projection S σ τ :=
  fun i => (w i).map id f

private theorem map_label (f : R →+* S) (w : Projection R σ τ) (i : σ) :
    map f ((w i).elim X C) = (castProjection f w i).elim X C := by
  cases h : w i <;> simp [castProjection, h]

/-- Changing coefficients commutes with a literal variable-or-scalar substitution. -/
theorem map_projection_hom (f : R →+* S) (w : Projection R σ τ) (p : MvPolynomial σ R) :
    map f (w.hom p) = (castProjection f w).hom (map f p) := by
  have e : (map f).comp w.hom = (castProjection f w).hom.comp (map f) := by
    apply ringHom_ext
    · intro a
      simp [Projection.hom]
    · intro i
      simpa only [RingHom.comp_apply, Projection.hom, eval₂Hom_X', map_X] using map_label f w i
  exact DFunLike.congr_fun e p

/-- The integer identity for a weighted formula specializes at each scalar assignment. -/
theorem map_weightedCNF (f : R →+* S) (φ : CNF k) (w : Projection R (Fin k) τ) :
    map f (weightedCNF φ (fun i => (w i).elim X C)) =
      weightedCNF φ (fun i => (castProjection f w i).elim X C) := by
  classical
  simp only [weightedCNF, map_sum, apply_ite, map_zero, map_prod, map_one, map_label]

/-- The only coefficient inversion used by the permanent graph is that of two. -/
abbrev DyadicIntegers := Localization.Away (2 : ℤ)

private theorem dyadic_projection (φ : CNF k) (w : Projection DyadicIntegers (Fin k) τ) :
    let m := literalCount φ
    let r := 3 * m + k * (m + 2) + φ.length
    ∃ ψ : Projection DyadicIntegers (Fin r × Fin r) τ,
      ψ.hom (permanentPolynomial DyadicIntegers r) = ExactOne.weightedExactOne φ
        (fun i => (w i).elim X C) := by
  let b : DyadicIntegers := -IsLocalization.Away.invSelf (2 : ℤ)
  have hb : -2 * b = 1 := by
    calc
      -2 * b = algebraMap ℤ DyadicIntegers 2 * IsLocalization.Away.invSelf (2 : ℤ) := by
        simp only [map_ofNat, b]
        ring
      _ = 1 := IsLocalization.Away.mul_invSelf _
  have hbc : -2 * C (σ := τ) b = 1 := by
    simpa only [map_neg, map_ofNat, map_mul, map_one] using congrArg (C (σ := τ)) hb
  obtain ⟨ψ, hψ⟩ := PermanentReduction.weightedLabelsProjection (ExactOne.occurrences φ) w b
  exact ⟨ψ, hψ.trans (PermanentReduction.permanent_graph_eq_weighted φ _ _ hbc)⟩

/-- A family of integer-labelled CNFs has polynomial-size projections from the two
generic graph polynomials over their universal coefficient rings. The sizes are at
least two, as required by the Hamiltonian-cycle padding construction. -/
theorem integral_graph_projections {V : ℕ → Type*} {K : ℕ → ℕ}
    (φ : ∀ n, CNF (K n)) (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n)) :
    ∃ rH rP : ℕ → ℕ, PolynomiallyBounded rH ∧ PolynomiallyBounded rP ∧
      ∀ n, 2 ≤ rH n ∧ 2 ≤ rP n ∧
        (∃ ψ : Projection ℤ (Fin (rH n) × Fin (rH n)) (V n),
          ψ.hom (hamiltonianCyclePolynomial ℤ (rH n)) =
            weightedCNF (φ n) (fun i => (w n i).elim X C)) ∧
        ∃ ψ : Projection DyadicIntegers (Fin (rP n) × Fin (rP n)) (V n),
          ψ.hom (permanentPolynomial DyadicIntegers (rP n)) =
            map (Int.castRingHom DyadicIntegers) (weightedCNF (φ n) (fun i => (w n i).elim X C)) := by
  let ρ (n : ℕ) : CNF (K n) := normalizeClauses (φ n)
  let κ (n : ℕ) : ℕ := ExactOne.width (ρ n) + 1
  let δ (n : ℕ) : CNF (κ n) := ExactOne.pad (ExactOne.augment (ρ n))
  let m (n : ℕ) : ℕ := literalCount (δ n)
  let c (n : ℕ) : ℕ := (δ n).length
  have he {A : Type} [CommRing A] (n : ℕ) (v : Projection A (Fin (K n)) (V n)) :
      ExactOne.weightedExactOne (δ n) (fun i =>
        (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) v) i).elim X C) =
        weightedCNF (φ n) (fun i => (v i).elim X C) := by
    dsimp only [δ, κ]
    rw [ExactOne.weightedExactOne_padProjection]
    simp_rw [ExactOne.augmentProjection_eval, ExactOne.weightedExactOne_augment, ρ,
      weightedCNF_normalizeClauses]
  obtain ⟨hL, hlen⟩ := normalizeClauses_polynomial_bounds φ hl
  obtain ⟨hwidth, hocc⟩ := ExactOne.polynomial_bounds ρ hk hL
  have hκ : PolynomiallyBounded κ := hwidth.add (.const 1)
  have hm : PolynomiallyBounded m := by
    simpa only [m, δ, ExactOne.literalCount_pad] using hocc.add (.const 1)
  have hc : PolynomiallyBounded c := by
    have hrows := (hlen.add (hL.pow 2)).of_le (fun n => ExactOne.length_augment_le (ρ n))
    simpa only [c, δ, ExactOne.length_pad] using hrows.add (.const 1)
  refine ⟨fun n => κ n * (3 * m n + 4) + c n, fun n => 3 * m n + κ n * (m n + 2) + c n,
    (hκ.mul (((PolynomiallyBounded.const 3).mul hm).add (.const 4))).add hc,
    (((PolynomiallyBounded.const 3).mul hm).add (hκ.mul (hm.add (.const 2)))).add hc, ?_⟩
  intro n
  have hκ₀ : 0 < κ n := Nat.succ_pos _
  have hH : 2 ≤ κ n * (3 * m n + 4) := by
    exact (show 2 ≤ 1 * (3 * m n + 4) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  have hP : 2 ≤ κ n * (m n + 2) := by
    exact (show 2 ≤ 1 * (m n + 2) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := HCGadget.weighted_projection (δ n) hκ₀
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (w n)))
    refine ⟨ψ, ?_⟩
    rw [← he (A := ℤ) n (w n)]
    exact hψ
  · let f := Int.castRingHom DyadicIntegers
    obtain ⟨ψ, hψ⟩ := dyadic_projection (δ n)
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (castProjection f (w n))))
    refine ⟨ψ, ?_⟩
    rw [map_weightedCNF f, ← he (A := DyadicIntegers) n (castProjection f (w n))]
    exact hψ

/-- Specialization of the dyadic scalar labels to any field whose characteristic differs
from two, including characteristic zero. -/
noncomputable def dyadicToField (F : Type*) [Field F] (q : ℕ) [CharP F q] (hq : q ≠ 2) :
    DyadicIntegers →+* F :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom F)
    (by simpa using (Ring.two_ne_zero (by simpa [ringChar.eq F q] using hq) : (2 : F) ≠ 0).isUnit)

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransferIntegerUniform
section
/-!
# Common source matrix orders in every characteristic

The two identities over the integers and the dyadic integers from §12
specialize in a commutative diagram of polynomial substitutions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

universe u

/-- For an integer weighted CNF family, the orders of the Hamiltonian-cycle and
permanent source matrices can both be fixed before specifying the field. -/
theorem uniform_matrix_projections_of_weightedCNF {V : ℕ → Type*}
    (p : ∀ n, MvPolynomial (V n) ℤ) {K : ℕ → ℕ} (φ : ∀ n, CNF (K n))
    (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n))
    (he : ∀ n, weightedCNF (φ n) (fun i => (w n i).elim X C) = p n) :
    ∃ jHC jPer : ℕ → ℕ, PolynomiallyBounded jHC ∧ PolynomiallyBounded jPer ∧
      (∀ n, 2 ≤ jHC n ∧ 2 ≤ jPer n) ∧
      (∀ n (F : Type u) [Field F], ∃ ρ : Projection F (Fin (jHC n) × Fin (jHC n)) (V n),
        ρ.hom (hamiltonianCyclePolynomial F (jHC n)) = map (Int.castRingHom F) (p n)) ∧
      (∀ n (F : Type u) [Field F] (q : ℕ) [CharP F q], q ≠ 2 →
        ∃ ρ : Projection F (Fin (jPer n) × Fin (jPer n)) (V n),
          ρ.hom (permanentPolynomial F (jPer n)) = map (Int.castRingHom F) (p n)) := by
  obtain ⟨r, t, hr, ht, hg⟩ := integral_graph_projections φ w hk hl
  refine ⟨r, t, hr, ht, fun n => ⟨(hg n).1, (hg n).2.1⟩, ?_, ?_⟩
  · intro n F _
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.1
    let f := Int.castRingHom F
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_hamiltonianCyclePolynomial] using
        congrArg (map f) (hψ.trans (he n))⟩
  · intro n F _ q _ hq
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.2
    let f := dyadicToField F q hq
    have h : f.comp (Int.castRingHom DyadicIntegers) = Int.castRingHom F := Subsingleton.elim ..
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_permanentPolynomial, he, map_map, h] using
        congrArg (map f) hψ⟩

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.OrderedMatrixComponents
section
/-!
# Marking the source word length in a substitution

Multiplying each substituted letter by a central formal indeterminate lets one recover
the homogeneous part *before* the substitution, even when the substituted letters have
nonzero constant terms or take values in a matrix algebra.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Coefficient of a central marker recording the number of source letters. -/
noncomputable def markedComponent (d : ℕ) (v : σ → A) (p : WordPoly K σ) : A :=
  (substitute (fun x => Polynomial.C (v x) * Polynomial.X) p).coeff d

private theorem lift_marked (v : σ → A) (w : FreeMonoid σ) :
    FreeMonoid.lift (fun x => Polynomial.C (v x) * Polynomial.X) w =
      Polynomial.monomial w.toList.length (FreeMonoid.lift v w) := by
  induction w using FreeMonoid.recOn with
  | one => simp
  | of_mul x w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ih]
    rw [Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_mul_monomial]
    simp [Nat.add_comm]

/-- Word indices enumerate each word of the specified length exactly once. -/
theorem word_injective {d : ℕ} : Function.Injective (word (σ := σ) (d := d)) :=
  FreeMonoid.ofList.injective.comp List.ofFn_injective

/-- On basis words, the marker retains precisely the prescribed source length. -/
theorem markedComponent_single (d : ℕ) (v : σ → A) (w : FreeMonoid σ) (r : K) :
    markedComponent d v (MonoidAlgebra.single w r) =
      if w.toList.length = d then r • FreeMonoid.lift v w else 0 := by
  by_cases h : w.toList.length = d <;> simp [markedComponent, substitute,
    MonoidAlgebra.lift_single, lift_marked, Polynomial.coeff_monomial, h]

/-- After marking, only the length-`d` coefficients of the input polynomial are read. -/
theorem markedComponent_eq_sum [Fintype σ] (d : ℕ) (v : σ → A) (p : WordPoly K σ) :
    markedComponent d v p =
      ∑ a : Fin d → σ, coefficients d p a • FreeMonoid.lift v (word a) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp [markedComponent, coefficients]
  | add x y hx hy =>
    simp only [markedComponent, map_add, Polynomial.coeff_add] at hx hy ⊢
    rw [hx, hy, ← Finset.sum_add_distrib]
    simp [coefficients, MonoidAlgebra.coeff_add, add_smul]
  | single w r =>
    rw [markedComponent_single]
    by_cases h : w.toList.length = d
    · subst d
      let a := w.toList.get
      have ha : word a = w := by simp [a, word, List.ofFn_get]
      simp only [ite_true]
      symm
      rw [Finset.sum_eq_single a]
      · simp [coefficients, ha]
      · intro b _ hb
        have hne : word b ≠ w := fun e => hb (word_injective (e.trans ha.symm))
        simp [coefficients, hne.symm]
      · simp
    · simp only [h, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hne : w ≠ word b := by
        rintro rfl
        exact h (by simp [word])
      simp [coefficients, hne]

/-- For a polynomial supported in a single source degree, extracting that degree
before substitution has the same value as the unmarked substitution. -/
theorem markedComponent_eq_substitute (d : ℕ) (v : σ → A) (p : WordPoly K σ)
    (hp : ∀ w ∈ p.coeff.support, (FreeMonoid.toList w).length = d) :
    markedComponent d v p = substitute v p := by
  conv_lhs => rw [← p.sum_coeff_single]
  conv_rhs => rw [← p.sum_coeff_single]
  change (substitute (fun x => Polynomial.C (v x) * Polynomial.X) (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))).coeff d =
    substitute v (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))
  rw [map_sum, Polynomial.finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  change markedComponent d v (MonoidAlgebra.single w (p.coeff w)) = _
  rw [markedComponent_single]
  simp [hp w hw, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.OrderedIntervalMap
section
/-!
# Degree-coordinate maps for specialization to words

Reading a fixed target word after marking the source degree is a linear function
of the source coefficients. This supplies the map on affine spaces used in the
closure step of Lemma 13.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K E σ τ : Type*} [Field K] [Field E]

/-- The coordinate polynomial of one target word after source-degree marking. -/
noncomputable def wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (w : Fin e → τ) : MvPolynomial (Fin d → σ) K :=
  ∑ a : Fin d → σ, MvPolynomial.X a * MvPolynomial.C ((FreeMonoid.lift v (word a)).coeff (word w))

/-- The affine coordinate map agrees with marking the input and reading its output words. -/
theorem eval_wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (p : WordPoly K σ) :
    (fun w => MvPolynomial.eval (coefficients d p) (wordCoordinate d e v w)) =
      coefficients e (markedComponent d v p) := by
  classical
  funext w
  rw [markedComponent_eq_sum]
  simp [wordCoordinate, coefficients, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply]

/-- Scalar extension of the row-ordered permanent or determinant is the same family
with coefficients in the extended field. -/
theorem map_rowPolynomial (f : K →+* E) (n : ℕ) (signed : Bool) :
    MonoidAlgebra.mapRingHom (FreeMonoid (Fin n × Fin n)) f (rowPolynomial K n signed) =
      rowPolynomial E n signed := by
  simp [rowPolynomial, map_sum, apply_ite f]

/-- The row-ordered permutation sums have only words of length `n` in their support. -/
theorem rowPolynomial_word_length (n : ℕ) (signed : Bool) (w : FreeMonoid (Fin n × Fin n))
    (hw : w ∈ (rowPolynomial K n signed).coeff.support) : w.toList.length = n := by
  classical
  by_contra hn
  apply Finsupp.mem_support_iff.mp hw
  change (∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : K) else 1)).coeff w = 0
  have hz (π : Equiv.Perm (Fin n)) : word (fun i => (i,π i)) ≠ w :=
    fun h => hn (by rw [← h]; simp [word])
  simp [hz, Finsupp.finsetSum_apply]

/-- Marked substitution of the output is evaluation of the same shared program
in the marker polynomial algebra. -/
theorem marked_word_output {s : ℕ} (c : VPVNP.Circuit K σ s)
    (v : σ → WordPoly K τ) (d : ℕ) :
    markedComponent d v (output c) =
      (c.eval (algebraMap K (Polynomial (WordPoly K τ)))
        (fun x => Polynomial.C (v x) * Polynomial.X)).coeff d := by
  let y := fun x => Polynomial.C (v x) * Polynomial.X
  unfold markedComponent output
  change ((substitute y).toRingHom (c.eval _ _)).coeff d = _
  rw [c.eval_hom]
  apply congrArg (fun g : Polynomial _ => g.coeff d)
  congr 1
  · funext r
    simp [y, substitute, MonoidAlgebra.lift_single, Algebra.smul_def]
  · funext x
    simp [y, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI
end
