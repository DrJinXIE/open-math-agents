-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.BranchJacobianDegree
import OAI.Fused.B0032
import OAI.Fused.B0016
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import OAI.Computability.BorderVNP.BranchCurveLaurentOrder
import Mathlib.LinearAlgebra.Dimension.Finite
import OAI.Fused.B0017
import OAI.Fused.B0026
import OAI.Fused.B0021
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import OAI.Fused.B0018

-- SOURCE OAI.Computability.BorderVNP.BranchCurveBoxRatio
section
/-!
# Polynomial presentation of a box differential

For a signed time exponent `j`, put `t^max(j,0)` in the numerator and
`t^max(-j,0)` in the denominator. The other denominator factor is the
polynomial Jacobian of the given equations. Its total degree and the bound
on all box exponents bound both polynomial degrees before elimination.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E σ : Type*} [Field E] [Fintype σ] [DecidableEq σ]

/-- The polynomial Jacobian in all the coordinates, with partial derivatives
only in the `some` coordinates. -/
noncomputable def boxJacobian (g : σ → MvPolynomial (Option σ) E) : MvPolynomial (Option σ) E :=
  (Matrix.of fun i j => pderiv (some j) (g i)).det

/-- Numerator obtained by clearing the negative time exponent. -/
noncomputable def boxNumerator (e : Exponent σ) : MvPolynomial (Option σ) E :=
  X none ^ (e none).toNat * ∏ i, X (some i) ^ (e (some i)).toNat

/-- Denominator obtained by clearing the negative time exponent. -/
noncomputable def boxDenominator (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    MvPolynomial (Option σ) E := X none ^ (-e none).toNat * boxJacobian g

/-- The polynomial determinant specializes to the Jacobian evaluated on the chart. -/
theorem eval_boxJacobian {L : Type*} [Field L] (φ : E →+* L) (z : Option σ → L)
    (g : σ → MvPolynomial (Option σ) E) : eval₂Hom φ z (boxJacobian g) = (chartJacobian φ z g).det := by
  rw [boxJacobian, RingHom.map_det]
  rfl

/-- The Jacobian determinant's total degree is bounded by the sum of the equation degrees. -/
theorem boxJacobian_degree (g : σ → MvPolynomial (Option σ) E) :
    (boxJacobian g).totalDegree ≤ ∑ i, (g i).totalDegree := by
  rw [boxJacobian, Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ i, (g (π i)).totalDegree := Finset.sum_le_sum fun i _ => pderiv_degree _ _
    _ = _ := Equiv.sum_comp π (fun i => (g i).totalDegree)

omit [DecidableEq σ] in
/-- The cleared numerator has at most `H` degrees in each coordinate including time. -/
theorem boxNumerator_degree {H : ℕ} (e : Exponent σ) (he : InBox H e) :
    (boxNumerator (E := E) e).totalDegree ≤ H + Fintype.card σ * H := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · rw [totalDegree_X_pow]
    exact Int.toNat_le.mpr he.1.2
  · apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ : σ, H := Finset.sum_le_sum fun i _ =>
        (totalDegree_X_pow (some i) ((e (some i)).toNat)).le.trans (Int.toNat_le.mpr (he.2 i).2)
      _ = _ := by simp

/-- The time factor adds at most the radius to the Jacobian degree. -/
theorem boxDenominator_degree {H : ℕ} (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ)
    (he : InBox H e) : (boxDenominator g e).totalDegree ≤ H + ∑ i, (g i).totalDegree := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ (boxJacobian_degree g))
  rw [totalDegree_X_pow]
  exact Int.toNat_le.mpr (neg_le.mp he.1.1)

/-- The cleared quotient has exactly the box monomial divided by the Jacobian as its value. -/
theorem eval_boxRatio {L : Type*} [Field L] (φ : E →+* L) (t : L) (x : σ → L)
    (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    let v := eval₂Hom φ (fun o => o.elim t x)
    v (boxNumerator e) / v (boxDenominator g e) =
      t ^ (e none) * (∏ i, x i ^ (e (some i)).toNat) / (chartJacobian φ (fun o => o.elim t x) g).det := by
  dsimp only
  simp only [boxNumerator, boxDenominator, map_mul, map_pow, map_prod, eval₂Hom_X',
    Option.elim_none, Option.elim_some, eval_boxJacobian]
  cases e none with
  | ofNat j => simp
  | negSucc j => simp [div_eq_mul_inv]; ac_rfl

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueChartMap
section
/-! # Polynomial and mixed Laurent evaluation in a shifted chart

Chart equations are ordinary polynomials in all coordinates. Test expressions
may also use negative powers of the time parameter. These embeddings and
substitutions identify the same evaluations in both representations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox MvPolynomial
open scoped Classical

variable {σ E B : Type*} [CommRing E] [CommRing B]

private def polynomialMixedIndex : ((Option σ) →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun m := (fun i => m (some i), m none)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Embed chart polynomials in the algebra with signed exponents at time. -/
noncomputable def polynomialMixed : MvPolynomial (Option σ) E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex

/-- Embedding again in the full Laurent algebra agrees with the direct polynomial embedding. -/
theorem mixedToLaurent_polynomialMixed (g : MvPolynomial (Option σ) E) :
    mixedToLaurent (polynomialMixed g) = toLaurent g := by
  have h : mixedIndex.comp (polynomialMixedIndex (σ := σ)) = polynomialExponents (Option σ) := by
    ext m i
    cases i <;> rfl
  change (AddMonoidAlgebra.mapDomainRingHom E mixedIndex).comp
    (AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex) g = _
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp, h]
  rfl

variable [Fintype σ]

/-- Evaluation of embedded chart equations at their parameter and unit time values. -/
theorem mixedEval_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    mixedEval φ x t (polynomialMixed g) = eval₂Hom φ (fun i => i.elim (t : B) x) g := by
  have h : (mixedEval φ x t).comp polynomialMixed = eval₂Hom φ (fun i => i.elim (t : B) x) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [polynomialMixedIndex]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      cases j with
      | none => simp [polynomialMixedIndex]
      | some j =>
        simp only [polynomialMixedIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
          Finsupp.single_apply, eval₂Hom_X', Option.elim_some]
        simp [apply_ite]
  exact DFunLike.congr_fun h g

/-- Shift ordinary chart coordinates by nilpotent variables while keeping signed time powers
in the coefficient ring, via the unit C(t). -/
noncomputable def shiftMixed (φ : E →+* B) (x : σ → B) (t : Bˣ) :
    Mixed σ E →+* MvPolynomial σ B :=
  mixedEval (C.comp φ) (fun i => C (x i) + X i) (Units.map C.toMonoidHom t)

/-- Its image in the truncated ring is the mixed evaluation at the nilpotent coordinates. -/
theorem mk_shiftMixed (d : ℕ) (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    JetRing.mk d (shiftMixed φ x t f) =
      mixedEval ((algebraMap B (JetRing.Carrier σ B d)).comp φ)
        (fun i => algebraMap B _ (x i) + JetRing.coord d i)
        (Units.map (algebraMap B _).toMonoidHom t) f := by
  rw [shiftMixed, mixedEval_map]
  congr 2

/-- The constant term of a shifted Laurent test is its branch evaluation. -/
theorem shiftMixed_constant (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    constantCoeff (shiftMixed φ x t f) = mixedEval φ x t f := by
  rw [shiftMixed, mixedEval_map]
  congr 2
  · ext c
    simp
  · funext i
    simp
  · apply Units.ext
    simp

/-- On the chart equations the mixed shift is the polynomial shift used for the Jacobian. -/
theorem shiftMixed_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    shiftMixed φ x t (polynomialMixed g) = JetRing.shiftChart φ (fun i => i.elim (t : B) x) g := by
  rw [shiftMixed, mixedEval_polynomialMixed]
  unfold JetRing.shiftChart
  congr 2
  funext i
  cases i <;> rfl

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueUniformizer
section
/-! # The uniformizer expansion of a complete branch

Evaluating a power series modulo each power of the maximal ideal only reads
a finite truncation. The compatible evaluations assemble in the complete
ring. Successively subtracting the lift of each residue and dividing by the
uniformizer proves that every element has such an expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries

variable {R k : Type*} [CommRing R] [CommRing k]
  (I : Ideal R) (σ : k →+* R) (s : R)

private theorem eval_congr (hs : s ∈ I) {n : ℕ} {a b : Polynomial k}
    (h : ∀ i < n, a.coeff i = b.coeff i) :
    Ideal.Quotient.mk (I ^ n) (a.eval₂ σ s) = Ideal.Quotient.mk (I ^ n) (b.eval₂ σ s) := by
  obtain ⟨c, hc⟩ : (Polynomial.X : Polynomial k) ^ n ∣ a - b :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]
  apply Ideal.Quotient.eq.mpr
  rw [← Polynomial.eval₂_sub, hc, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n)

private noncomputable def residueTrunc (hs : s ∈ I) (n : ℕ) : k⟦X⟧ →+* R ⧸ I ^ n where
  toFun f := Ideal.Quotient.mk (I ^ n) ((PowerSeries.trunc n f).eval₂ σ s)
  map_zero' := by simp
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), ← Polynomial.eval₂_one σ s]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi, PowerSeries.coeff_one, Polynomial.coeff_one]
  map_add' f g := by simp
  map_mul' f g := by
    rw [← map_mul, ← Polynomial.eval₂_mul]
    apply eval_congr I σ s hs
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left hi]
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hi

private theorem compatibleTrunc (hs : s ∈ I) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hmn).comp (residueTrunc I σ s hs n) =
      residueTrunc I σ s hs m := by
  ext f
  change Ideal.Quotient.mk (I ^ m) ((PowerSeries.trunc n f).eval₂ σ s) = _
  apply eval_congr I σ s hs
  intro i hi
  simp [PowerSeries.coeff_trunc, hi, hi.trans_le hmn]

/-- Evaluate a series by evaluating its compatible truncations in the adically complete ring. -/
noncomputable def uniformizerEval [IsAdicComplete I R] (hs : s ∈ I) : k⟦X⟧ →+* R :=
  IsAdicComplete.liftRingHom I (residueTrunc I σ s hs) (compatibleTrunc I σ s hs)

/-- Reduction modulo a power of the uniformizer reads the corresponding finite polynomial. -/
theorem uniformizerEval_mod [IsAdicComplete I R] (hs : s ∈ I) (n : ℕ) (f : k⟦X⟧) :
    Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs f) =
      Ideal.Quotient.mk (I ^ n) ((f.trunc n).eval₂ σ s) :=
  IsAdicComplete.mk_liftRingHom I _ _ n f

/-- Uniformizer evaluation extends ordinary evaluation of polynomials. -/
theorem uniformizerEval_polynomial [IsAdicComplete I R] (hs : s ∈ I) (f : Polynomial k) :
    uniformizerEval I σ s hs (f : k⟦X⟧) = f.eval₂ σ s := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs (f : k⟦X⟧)) =
      Ideal.Quotient.mk (I ^ n) (f.eval₂ σ s) := by
    rw [uniformizerEval_mod]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi]
  simpa using! h

/-- The series variable evaluates to the prescribed uniformizer. -/
theorem uniformizerEval_X [IsAdicComplete I R] (hs : s ∈ I) :
    uniformizerEval I σ s hs PowerSeries.X = s := by
  simpa using uniformizerEval_polynomial I σ s hs (Polynomial.X : Polynomial k)

section CoefficientField

variable (rep : (R ⧸ I) →+* R) (hrep : ∀ a, Ideal.Quotient.mk I (rep a) = a)

include hrep

private theorem existsTail (hsI : I = Ideal.span {s}) (x : R) :
    ∃ y, x = rep (Ideal.Quotient.mk I x) + s * y := by
  have hx : x - rep (Ideal.Quotient.mk I x) ∈ I := Ideal.Quotient.eq.mp (hrep _).symm
  have hd : s ∣ x - rep (Ideal.Quotient.mk I x) :=
    Ideal.mem_span_singleton.mp (Eq.mp (congrArg (fun J : Ideal R => _ ∈ J) hsI) hx)
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, by rw [← hy]; abel⟩

private noncomputable def tail (hsI : I = Ideal.span {s}) (x : R) : R :=
  (existsTail I s rep hrep hsI x).choose

private theorem tail_step (hsI : I = Ideal.span {s}) (x : R) :
    x = rep (Ideal.Quotient.mk I x) + s * tail I s rep hrep hsI x :=
  (existsTail I s rep hrep hsI x).choose_spec

/-- Reading a residue and dividing the remainder by the uniformizer yields every coefficient. -/
theorem uniformizerEval_surjective [IsAdicComplete I R] (hs : s ∈ I)
    (hsI : I = Ideal.span {s}) : Function.Surjective (uniformizerEval I rep s hs) := by
  intro x
  let peel := tail I s rep hrep hsI
  let f : (R ⧸ I)⟦X⟧ := PowerSeries.mk fun i => Ideal.Quotient.mk I (peel^[i] x)
  have expand (n : ℕ) : x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := ih
        _ = (f.trunc n).eval₂ rep s + s ^ n *
              (rep (Ideal.Quotient.mk I (peel^[n] x)) + s * peel (peel^[n] x)) :=
          congrArg (fun z => (f.trunc n).eval₂ rep s + s ^ n * z) (tail_step I s rep hrep hsI _)
        _ = _ := by simp [PowerSeries.trunc_succ, f, Function.iterate_succ_apply', pow_succ]; ring
  refine ⟨f, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I rep s hs f) = Ideal.Quotient.mk (I ^ n) x := by
    rw [uniformizerEval_mod]
    apply Ideal.Quotient.eq.mpr
    have hx : (f.trunc n).eval₂ rep s - x = -(s ^ n * peel^[n] x) := by
      linear_combination -(expand n)
    rw [hx]
    exact (I ^ n).neg_mem ((I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n))
  simpa using! h

/-- In a domain with nonzero uniformizer, the first nonzero coefficient survives evaluation. -/
theorem uniformizerEval_injective [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) : Function.Injective (uniformizerEval I rep s hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  have hx := congrArg (uniformizerEval I rep s hs) (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
  rw [map_mul, map_pow, uniformizerEval_X, hf] at hx
  have hz := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hs0)
  have h0 := uniformizerEval_mod I rep s hs 1 (PowerSeries.divXPowOrder f)
  simp only [hz, map_zero, PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h0
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h0.symm
  rw [pow_one] at hm
  have hr := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [hrep] at hr
  apply h
  apply PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hr

/-- A complete equal-characteristic ring with principal maximal ideal has the
power series presentation used for the completed branch. -/
noncomputable def uniformizerSeriesEquiv [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) (hsI : I = Ideal.span {s}) : (R ⧸ I)⟦X⟧ ≃+* R :=
  RingEquiv.ofBijective (uniformizerEval I rep s hs)
    ⟨uniformizerEval_injective I s rep hrep hs hs0, uniformizerEval_surjective I s rep hrep hs hsI⟩

end CoefficientField

section Branch

open IsLocalRing

variable [IsDomain R] [IsDiscreteValuationRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  [CharP (ResidueField R) p] [Fintype (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

/-- A choice of uniformizer identifies the complete valuation ring of the
branch with power series over its residue field. -/
noncomputable def completedBranchSeries (π : R) (hπ : Irreducible π) :
    (ResidueField R)⟦X⟧ ≃+* R := by
  letI : CharP (R ⧸ maximalIdeal R) p := inferInstanceAs (CharP (ResidueField R) p)
  letI : PerfectRing (R ⧸ maximalIdeal R) p := inferInstanceAs (PerfectRing (ResidueField R) p)
  exact uniformizerSeriesEquiv (maximalIdeal R) π (coefficientSection (maximalIdeal R) p)
    (reduction_coefficientSection (maximalIdeal R) p) hπ.not_isUnit hπ.ne_zero hπ.maximalIdeal_eq

/-- The fraction field of the completed branch is the Laurent series field κ((s)). -/
noncomputable def completedBranchLaurent (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) : LaurentSeries (ResidueField R) ≃+* L :=
  IsFractionRing.ringEquivOfRingEquiv (completedBranchSeries p π hπ)

/-- The Laurent variable corresponds to the selected uniformizer. -/
theorem completedBranchLaurent_uniformizer (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) :
    completedBranchLaurent p L π hπ (algebraMap _ _ (PowerSeries.X : (ResidueField R)⟦X⟧)) =
      algebraMap R L π := by
  change IsFractionRing.ringEquivOfRingEquiv _ _ = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  apply congrArg (algebraMap R L)
  exact uniformizerEval_X (maximalIdeal R) _ _ _

end Branch

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueCompletion
section
/-! # Laurent expansion of functions on a discrete branch

Given the discrete valuation ring of a branch, pass to its actual adic completion.
The residue field is preserved by completion. Its coefficient section and the
uniformizer expansion identify the completed ring with power series. This yields
an embedding of the original function field in Laurent series over the original
residue field, taking every regular function to a series with the given residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries
open IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Completion in powers of the maximal ideal of the branch. -/
abbrev BranchCompletion (O : Type*) [CommRing O] [IsLocalRing O] :=
  AdicCompletion (maximalIdeal O) O

/-- Embedding the branch valuation ring in its completion is injective. -/
theorem toBranchCompletion_injective : Function.Injective (algebraMap O (BranchCompletion O)) := by
  have := IsHausdorff.of_isDomain (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top
  exact AdicCompletion.of_injective _ _

private theorem trunc_residue {R k : Type*} [CommRing R] [CommRing k] (I : Ideal R)
    [IsAdicComplete I R] (rep : k →+* R) (s : R) (hs : s ∈ I) (f : k⟦X⟧) :
    Ideal.Quotient.mk I (uniformizerEval I rep s hs f) =
      Ideal.Quotient.mk I (rep (PowerSeries.coeff 0 f)) := by
  have h := uniformizerEval_mod I rep s hs 1 f
  simp only [PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h
  have hm := Ideal.Quotient.eq.mp h
  rw [pow_one] at hm
  exact Ideal.Quotient.eq.mpr hm

variable (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p]
  [Finite (ResidueField O)] (π : O) (hπ : Irreducible π)

include p hπ

/-- Completion preserves the residue field and sends the series variable to the uniformizer. -/
theorem exists_completionSeries :
    ∃ e : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O,
      e PowerSeries.X = algebraMap O _ π ∧
      ∀ f, residue (BranchCompletion O) (e f) =
        ResidueField.map (algebraMap O _) (PowerSeries.coeff 0 f) := by
  let A := BranchCompletion O
  let I := maximalIdeal A
  let emb := algebraMap O A
  let r : ResidueField O ≃+* ResidueField A :=
    RingEquiv.ofBijective (ResidueField.map emb) (AdicCompletion.residueField_map_bijective O)
  let : CharP A p := charP_of_injective_ringHom (f := emb) toBranchCompletion_injective p
  let : CharP (ResidueField A) p := charP_of_injective_ringHom r.injective p
  let : Finite (ResidueField A) := Finite.of_surjective r r.surjective
  let : CharP (A ⧸ I) p := inferInstanceAs (CharP (ResidueField A) p)
  let : PerfectRing (A ⧸ I) p := inferInstanceAs (PerfectRing (ResidueField A) p)
  let rep := coefficientSection I p
  have hr := reduction_coefficientSection I p
  have gen : I = Ideal.span {emb π} := by
    calc
      I = (maximalIdeal O).map emb := AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {π}).map emb := congrArg (Ideal.map emb) hπ.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have hs : emb π ∈ I := gen ▸ Ideal.mem_span_singleton_self _
  let F := uniformizerEval I rep (emb π) hs
  have inj : Function.Injective F := by
    let := Ideal.Quotient.field I
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra h
    have he := congrArg F (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    have hX : F PowerSeries.X = emb π := uniformizerEval_X _ _ _ _
    rw [map_mul, map_pow, hX, hf] at he
    have hzero := ((PowerSeries.isUnit_divided_by_X_pow_order h).map F).mul_left_eq_zero.mp he
    rw [← map_pow, ← map_zero emb] at hzero
    exact pow_ne_zero _ hπ.ne_zero (toBranchCompletion_injective hzero)
  let e := RingEquiv.ofBijective F ⟨inj, uniformizerEval_surjective I _ rep hr hs gen⟩
  let ρ := RingEquiv.ofBijective (PowerSeries.map r.toRingHom)
    ⟨PowerSeries.map_injective _ r.injective, PowerSeries.map_surjective _ r.surjective⟩
  refine ⟨ρ.trans e, ?_, ?_⟩
  · change F (PowerSeries.map r.toRingHom PowerSeries.X) = emb π
    rw [PowerSeries.map_X]
    exact uniformizerEval_X _ _ _ _
  · intro f
    change Ideal.Quotient.mk I (F (PowerSeries.map r.toRingHom f)) = r (PowerSeries.coeff 0 f)
    exact (trunc_residue I rep _ hs _).trans (hr _)

/-- Power-series presentation of the actual completion of the valuation ring. -/
noncomputable def completionSeries : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O :=
  (exists_completionSeries p π hπ).choose

/-- Taylor expansion of a regular element, obtained from its image in the completion. -/
noncomputable def branchExpansion : O →+* (ResidueField O)⟦X⟧ :=
  (completionSeries p π hπ).symm.toRingHom.comp (algebraMap O _)

/-- No regular function disappears in its expansion. -/
theorem branchExpansion_injective : Function.Injective (branchExpansion p π hπ) :=
  (completionSeries p π hπ).symm.injective.comp toBranchCompletion_injective

/-- The constant term of a regular function's expansion is its residue. -/
theorem coeff_zero_branchExpansion (x : O) :
    PowerSeries.coeff 0 (branchExpansion p π hπ x) = residue O x := by
  apply (ResidueField.map (algebraMap O (BranchCompletion O))).injective
  rw [← (exists_completionSeries p π hπ).choose_spec.2, ResidueField.map_residue]
  change residue _ ((completionSeries p π hπ) ((completionSeries p π hπ).symm _)) = _
  rw [RingEquiv.apply_symm_apply]

/-- The chosen uniformizer expands as the series variable. -/
theorem branchExpansion_uniformizer : branchExpansion p π hπ π = PowerSeries.X :=
  (completionSeries p π hπ).injective <|
    ((completionSeries p π hπ).apply_symm_apply _).trans (exists_completionSeries p π hπ).choose_spec.1.symm

/-- Laurent expansion of an arbitrary rational function on the branch. -/
noncomputable def branchLaurentExpansion (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    K →+* LaurentSeries (ResidueField O) := IsFractionRing.map (branchExpansion_injective p π hπ)

/-- On the valuation ring the Laurent expansion agrees with its power-series expansion. -/
theorem branchLaurentExpansion_regular (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (x : O) : branchLaurentExpansion p π hπ K (algebraMap O K x) =
      algebraMap _ _ (branchExpansion p π hπ x) :=
  IsLocalization.map_eq (M := nonZeroDivisors O) (T := nonZeroDivisors (ResidueField O)⟦X⟧)
    (g := branchExpansion p π hπ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (branchExpansion_injective p π hπ)) x

/-- The original function-field uniformizer expands as the monomial `s`. -/
theorem branchLaurentExpansion_uniformizer (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    branchLaurentExpansion p π hπ K (algebraMap O K π) = HahnSeries.single (1 : ℤ) 1 := by
  rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
  exact HahnSeries.ofPowerSeries_X

/-- A nonzero function vanishing at the point has strictly positive order
in the Laurent expansion at the chosen uniformizer. -/
theorem branchLaurentExpansion_pos (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (r : O) (hr : r ≠ 0) (hz : residue O r = 0) :
    0 < (branchLaurentExpansion p π hπ K (algebraMap O K r)).order := by
  let f := branchExpansion p π hπ r
  have hzero : PowerSeries.coeff 0 f = 0 := (coeff_zero_branchExpansion p π hπ r).trans hz
  have hf : f ≠ 0 := (map_ne_zero_iff _ (branchExpansion_injective p π hπ)).mpr hr
  rw [branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ _ f).order
  let y := HahnSeries.ofPowerSeries ℤ _ f
  have hy : y ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hf
  by_contra! hn
  have hcoeff : y.coeff y.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hy
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact hcoeff ((PowerSeries.coeff_coe f y.order).trans (ite_eq_left hlt))
  · rw [heq] at hcoeff
    exact hcoeff ((LaurentSeries.coeff_coe_powerSeries f 0).trans hzero)

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchCurveRamification
section
/-!
# Ramification bounded by the degree of the arithmetic function field

In the actual Laurent expansion at the discrete place, the order of every
nonzero element of the parameter field is a multiple of the order of `t`.
The first `ord(t)` powers of a uniformizer therefore have distinct orders
modulo this integer, and are linearly independent over the parameter field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries
open scoped LaurentSeries

/-- Orders of nonzero rational functions in the parameter are multiples of
its positive Laurent order. -/
theorem parameter_order_dvd_rational_order {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (ht : 0 < τ.order)
    (f : FractionRing (Polynomial E) →+* LaurentSeries κ)
    (hf : ∀ p : Polynomial E, f (algebraMap _ _ p) = p.eval₂ φ τ)
    (a : FractionRing (Polynomial E)) (ha : a ≠ 0) : τ.order ∣ (f a).order := by
  obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (Polynomial E) a
  have hp : p ≠ 0 := fun hz => ha (by simpa [hz] using he.symm)
  have hq' := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hp' := order_eval₂_at_positive_parameter φ τ ht p hp
  have hq'' := order_eval₂_at_positive_parameter φ τ ht q hq'
  have hmul : f a * q.eval₂ φ τ = p.eval₂ φ τ := by
    rw [← he, map_div₀, hf, hf, div_mul_cancel₀ _ hq''.1]
  have eo := congrArg HahnSeries.order hmul
  rw [order_mul ((map_ne_zero_iff _ f.injective).mpr ha) hq''.1, hp'.2, hq''.2] at eo
  exact ⟨(p.natTrailingDegree : ℤ) - q.natTrailingDegree, by linarith⟩

/-- A uniformizer has the first `e` powers linearly independent if all
nonzero base field elements have order divisible by `e`. -/
theorem ramification_le_finrank {F L κ : Type*} [Field F] [Field L] [Algebra F L] [Field κ]
    [FiniteDimensional F L] (f : L →+* LaurentSeries κ) (e : ℕ)
    (base_order : ∀ a : F, a ≠ 0 → (e : ℤ) ∣ (f (algebraMap F L a)).order)
    (s : L) (hs : (f s).order = 1) : e ≤ Module.finrank F L := by
  classical
  have hfs : f s ≠ 0 := fun hz => by simp [hz] at hs
  have hli : LinearIndependent F (fun i : Fin e => s ^ (i : ℕ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a he i
    by_contra hi
    let S := Finset.univ.filter (fun j => a j ≠ 0)
    let term := fun j : Fin e => f (a j • s ^ (j : ℕ))
    have ha j (hj : j ∈ S) : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    have nz j (hj : j ∈ S) : term j ≠ 0 := by
      simp only [term, Algebra.smul_def, map_mul, map_pow]
      exact mul_ne_zero ((map_ne_zero_iff _ f.injective).mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj)))
        (pow_ne_zero _ hfs)
    have ho j (hj : j ∈ S) : (term j).order % e = (j.val : ℤ) := by
      have hn : f (algebraMap F L (a j)) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr
        ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj))
      simp only [term, Algebra.smul_def, map_mul, map_pow, order_mul hn (pow_ne_zero _ hfs),
        order_pow, hs, mul_one]
      rw [Int.add_emod, Int.emod_eq_zero_of_dvd (base_order _ (ha _ hj)), zero_add, Int.emod_emod]
      change (j.val : ℤ) % (e : ℤ) = _
      exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (by exact_mod_cast j.isLt)
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun j => (term j).order)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have strict k (hk : k ∈ S) (hkj : k ≠ j) : (term j).order < (term k).order := by
      apply lt_of_le_of_ne (hmin k hk)
      intro eq
      have hv : (j.val : ℤ) = k.val := (ho j hj).symm.trans
        ((congrArg (fun n : ℤ => n % e) eq).trans (ho k hk))
      exact hkj (Fin.ext (by exact_mod_cast hv.symm))
    apply (order_sum_of_unique_min S term j hj (nz _ hj) strict).1
    calc
      ∑ j ∈ S, term j = ∑ j, term j := Finset.sum_subset (Finset.filter_subset _ _) (fun k _ h => by
        have hk : a k = 0 := by simpa [S] using h
        simp [term, hk])
      _ = 0 := (map_sum f _ _).symm.trans ((congrArg f he).trans (map_zero f))
  simpa using hli.fintype_card_le_finrank

/-- The Laurent expansion of the actual DVR uniformizer has order one. -/
theorem normalized_uniformizer_order {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s) :
    (Residue.branchLaurentExpansion p s hs L (algebraMap O L s)).order = 1 := by
  rw [Residue.branchLaurentExpansion_regular, Residue.branchExpansion_uniformizer]
  exact (congrArg HahnSeries.order PowerSeries.coe_X).trans (order_single one_ne_zero)

/-- A nonzero regular function vanishing at the residue point has positive
order in the actual completed uniformizer expansion. -/
theorem positive_order_at_zero {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s)
    (a : O) (ha : a ≠ 0) (hzero : IsLocalRing.residue O a = 0) :
    0 < (Residue.branchLaurentExpansion p s hs L (algebraMap O L a)).order := by
  let w := Residue.branchExpansion p s hs a
  have hw : w ≠ 0 := (map_ne_zero_iff _ (Residue.branchExpansion_injective p s hs)).mpr ha
  have hn : HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hw
  rw [Residue.branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order
  by_contra! h
  apply (coeff_order_eq_zero.not.mpr hn)
  rw [PowerSeries.coeff_coe]
  split_ifs with hl
  · rfl
  · have h0 : (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order = 0 :=
      le_antisymm h (le_of_not_gt hl)
    simp only [h0, Int.natAbs_zero]
    exact (Residue.coeff_zero_branchExpansion p s hs a).trans hzero

/-- The Laurent order of the parameter in the actual completion is positive
and bounded by the degree of the arithmetic function field over `E(t)`. -/
theorem completed_order_le_degree {E L : Type*} [Field E] [Finite E] [Field L]
    [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    [FiniteDimensional (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (s : V) (hs : Irreducible s)
    (ht : algebraMap (Polynomial E) L Polynomial.X ∈ V.nonunits) :
    let τ := Residue.branchLaurentExpansion p s hs L (algebraMap (Polynomial E) L Polynomial.X)
    0 < τ.order ∧ τ.order ≤ Module.finrank (FractionRing (Polynomial E)) L := by
  let F := FractionRing (Polynomial E)
  let t := algebraMap (Polynomial E) L Polynomial.X
  let f := Residue.branchLaurentExpansion p s hs L
  let τ := f t
  let v : V := ⟨t, V.nonunits_subset ht⟩
  have hv : v ≠ 0 := by
    intro h
    have eq : t = 0 := congrArg Subtype.val h
    change algebraMap (Polynomial E) L Polynomial.X = 0 at eq
    rw [IsScalarTower.algebraMap_apply (Polynomial E) F L] at eq
    exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) F
      (((algebraMap F L).injective (eq.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hτ : 0 < τ.order := positive_order_at_zero p s hs v hv
    ((IsLocalRing.residue_eq_zero_iff v).mpr (V.coe_mem_nonunits_iff.mp ht))
  let φ := (f.comp (algebraMap (Polynomial E) L)).comp Polynomial.C
  have ev : f.comp (algebraMap (Polynomial E) L) = Polynomial.eval₂RingHom φ τ :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C φ τ).symm) (Polynomial.eval₂_X φ τ).symm
  have hf (q : Polynomial E) : (f.comp (algebraMap F L)) (algebraMap _ _ q) = q.eval₂ φ τ := by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply (Polynomial E) F L]
    exact RingHom.congr_fun ev q
  have hbase (a : F) (ha : a ≠ 0) : (τ.order.toNat : ℤ) ∣ (f (algebraMap F L a)).order := by
    rw [Int.toNat_of_nonneg hτ.le]
    exact parameter_order_dvd_rational_order φ τ hτ _ hf a ha
  have hdeg := ramification_le_finrank f τ.order.toNat hbase (algebraMap V L s)
    (normalized_uniformizer_order p s hs)
  refine ⟨hτ, ?_⟩
  change τ.order ≤ (Module.finrank F L : ℤ)
  rw [← Int.toNat_of_nonneg hτ.le]
  exact_mod_cast hdeg

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckEnergy
section
/-! # The true score increment controls the next pack's contribution to (6.2)

The candidate selector and the deck refinement together give an increment no
larger than the full one-pack expectation. Averaging the cross term cancels it
against the actual pack mean, even though all cable bits of the pack move
together. The squared norm of the mean is then subtracted from the raw budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J]

/-- Squared norm on the tile and relative-bin arrays, in exact rational arithmetic. -/
def energy (f : B → G → ℚ) : ℚ := ∑ b, ∑ g, (f b g)^2

/-- Squared norm of the current centered counts in the physical bank. -/
def bankEnergy (A : B → G → ℕ) (base : B → ℚ) := energy (fun b g => (A b g : ℚ) - base b)

/-- One pack's raw second-moment budget, using only the finite candidates. Deck translation
preserves each candidate's raw squared norm. -/
def rawBudget (prob : J → ℚ) (C : J → B → G → ℕ) : ℚ :=
  ∑ j, prob j * energy (fun b g => (C j b g : ℚ))

private def sampleWeight (prob : J → ℚ) (s : J × G) : ℚ := prob s.1 / Fintype.card G

private theorem mass (prob : J → ℚ) (hp : ∑ j, prob j = 1) : ∑ s : J × G, sampleWeight prob s = 1 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [sampleWeight, Fintype.sum_prod_type, nsmul_eq_mul, mul_div_cancel₀ _ hn, hn] using hp

omit [Fintype B] in
private theorem firstMoment (prob : J → ℚ) (C : J → B → G → ℕ) (b : B) (x : G) :
    (∑ s : J × G, sampleWeight prob s * C s.1 b (s.2*x)) = PackedDeckMean.mean prob C b 1 := by
  rw [PackedDeckMean.mean_eq prob C b 1, ← PackedDeckMean.mean_eq prob C b x]
  simp only [sampleWeight, Fintype.sum_prod_type, ← Finset.mul_sum, div_eq_mul_inv, PackedDeckMean.mean]
  apply sum_congr rfl
  intro j _
  ring

private theorem scalarVariance {S : Type*} [Fintype S] (p f : S → ℚ) (μ z : ℚ)
    (hp : ∑ s, p s = 1) (hf : ∑ s, p s*f s = μ) :
    (∑ s, p s*((f s-μ)^2 + 2*z*(f s-μ))) = (∑ s, p s*(f s)^2) - μ^2 := by
  have ht (s : S) : p s*((f s-μ)^2+2*z*(f s-μ)) =
      p s*(f s)^2 + (p s*f s)*(2*z-2*μ) + p s*(μ^2-2*z*μ) := by ring
  simp only [ht, sum_add_distrib, ← sum_mul, hf, hp, one_mul]
  ring

private theorem translate_energy (C : B → G → ℕ) (h : G) :
    energy (fun b g => (C b (h*g) : ℚ)) = energy (fun b g => (C b g : ℚ)) := by
  unfold energy
  apply sum_congr rfl
  intro b _
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => (C b g : ℚ)^2)

/-- The expected rational increment is the raw budget minus exactly the squared pack mean.
In particular, prior centered counts make no contribution to this expectation. -/
theorem average_increment (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) :
    let μ := fun b => PackedDeckMean.mean prob C b 1
    (∑ j, prob j * uniformScore A (C j) base μ) = rawBudget prob C - energy (fun (b : B) (_ : G) => μ b) := by
  intro μ
  let p := sampleWeight (G := G) prob
  let f (s : J × G) (b : B) (x : G) : ℚ := C s.1 b (s.2*x)
  let z (b : B) (x : G) : ℚ := (A b x : ℚ) - base b
  have average (g : J × G → ℚ) :
      (∑ j, prob j*((∑ h, g (j,h)) / Fintype.card G)) = ∑ s, p s*g s := by
    simp only [Fintype.sum_prod_type, p, sampleWeight, ← mul_sum, div_eq_mul_inv]
    apply sum_congr rfl
    intro j _
    ring
  let inc (s : J × G) := increment z (fun b g => (C s.1 b g : ℚ)) μ s.2
  change (∑ j, prob j*((∑ h, inc (j,h)) / Fintype.card G)) = _
  rw [average inc]
  change (∑ s, p s * ∑ b, ∑ x, ((f s b x-μ b)^2+2*z b x*(f s b x-μ b))) = _
  have cent (b : B) (x : G) := scalarVariance p (fun s => f s b x) (μ b) (z b x)
    (mass prob hp) (firstMoment prob C b x)
  calc
    _ = ∑ b, ∑ x, ∑ s, p s*((f s b x-μ b)^2 + 2*z b x*(f s b x-μ b)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b, ∑ x, ((∑ s, p s*(f s b x)^2) - μ b^2) := by simp only [cent]
    _ = (∑ s, p s*energy (f s)) - energy (fun (b : B) (_ : G) => μ b) := by
      simp only [energy, sum_sub_distrib, mul_sum]
      congr 1
      rw [sum_comm (f := fun s : J × G => fun b : B => ∑ x : G, p s * f s b x ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [f, translate_energy, Fintype.sum_prod_type, p, sampleWeight, sum_const, card_univ,
        nsmul_eq_mul, rawBudget]
      have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      congr 1
      apply sum_congr rfl
      intro j _
      field_simp

/-- Applying a selected candidate and translation to the physical count bank changes its squared
deviation by the exact score increment. -/
theorem bank_step (A C : B → G → ℕ) (base μ : B → ℚ) (h : G) :
    bankEnergy (fun b x => A b x + C b (h*x)) (fun b => base b+μ b) =
      bankEnergy A base + increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C b g : ℚ)) μ h := by
  simp only [bankEnergy, energy, increment, Nat.cast_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun _ _ => by ring

/-- The actual motion chosen by the finite-list and digit circuits spends at most this pack's
raw energy budget. The hypothesis is their verified one-pack score comparison. -/
theorem bank_step_le (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) (j : J) (h : G)
    (picked : increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C j b g : ℚ))
        (fun b => PackedDeckMean.mean prob C b 1) h ≤
      ∑ u, prob u * uniformScore A (C u) base (fun b => PackedDeckMean.mean prob C b 1)) :
    bankEnergy (fun b x => A b x+C j b (h*x)) (fun b => base b+PackedDeckMean.mean prob C b 1) ≤
      bankEnergy A base + rawBudget prob C := by
  rw [bank_step]
  apply add_le_add_right
  exact picked.trans ((average_increment prob hp A C base).le.trans (sub_le_self _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckEnergyRun
section
/-! # Telescoping the chosen motions over the actual sequence of count banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Successive updated banks contain the chosen translated raw counts and exact accumulated
means. The final squared deviation is bounded by the sum of the one-pack raw budgets. -/
theorem run_energy (prob : Fin K → J → ℚ) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1)) :
    bankEnergy (bank K) (base K) ≤ ∑ i, rawBudget (prob i) (C i) := by
  let budget (j : ℕ) := if h : j < K then rawBudget (prob ⟨j,h⟩) (C ⟨j,h⟩) else 0
  have cumulative (t : ℕ) (ht : t ≤ K) : bankEnergy (bank t) (base t) ≤ ∑ j ∈ range t, budget j := by
    induction t with
    | zero => simp [bankEnergy, energy, start]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have hb : bank (t+1) = fun b g => bank t b g + C i (choice i) b (deck i*g) :=
        funext fun b => funext (update i b)
      have hμ : base (t+1) = fun b => base t b + PackedDeckMean.mean (prob i) (C i) b 1 :=
        funext (means i)
      rw [hb,hμ,sum_range_succ]
      have hc : budget t = rawBudget (prob i) (C i) := by simp [budget, i, show t < K from ht]
      rw [hc]
      exact (bank_step_le (prob i) (hp i) (bank t) (C i) (base t) (choice i) (deck i) (picked i)).trans
        (add_le_add (ih (Nat.le_of_lt ht)) le_rfl)
  have full : (∑ i : Fin K, rawBudget (prob i) (C i)) = ∑ j ∈ range K, budget j := by
    rw [← Fin.sum_univ_eq_sum_range budget]
    exact sum_congr rfl fun i _ => by simp [budget, i.isLt]
  rw [full]
  exact cumulative K le_rfl

omit [Group G] in
/-- A one-pack uniform bound on translated raw energies controls its full probability-weighted
budget. Multiplying by the tile count is exactly the normalization of §6. -/
theorem rawBudget_le {tiles radius : ℝ} (prob : J → ℚ)
    (hpos : ∀ j, 0 ≤ prob j) (hp : ∑ j, prob j = 1) (C : J → B → G → ℕ)
    (bound : ∀ j, tiles * ((energy (fun b g => (C j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    tiles * (rawBudget prob C : ℝ) ≤ radius^2 := by
  have mass : ∑ j, ((prob j : ℚ) : ℝ) = 1 := by exact_mod_cast hp
  simp only [rawBudget, Rat.cast_sum, Rat.cast_mul, mul_sum]
  calc
    _ = ∑ j, (prob j : ℝ) * (tiles * (energy (fun b g => (C j b g : ℚ)) : ℝ)) :=
      sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, (prob j : ℝ) * radius^2 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (by exact_mod_cast hpos j)
    _ = _ := by rw [← sum_mul, mass, one_mul]

omit [Group G] in
/-- Equation (6.2) for the chosen final bank, rather than merely for some outcome of independent
pack sampling. The bank and mean are divided by the number of original packs. -/
theorem normalized_bound (hK : 0 < K) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (A : B → G → ℕ) (base : B → ℚ) (cost : Fin K → ℚ)
    (hbank : bankEnergy A base ≤ ∑ i, cost i) (hcost : ∀ i, tiles * (cost i : ℝ) ≤ radius^2) :
    Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B =>
      (A z.2 z.1 : ℝ)/K - (base z.2 : ℝ)/K)) ≤ radius / Real.sqrt K := by
  let k : ℝ := K
  let E : ℝ := bankEnergy A base
  have hk : 0 < k := by dsimp [k]; exact_mod_cast hK
  have hE : 0 ≤ E := by
    change 0 ≤ ((∑ b, ∑ g, ((A b g : ℚ)-base b)^2 : ℚ) : ℝ)
    exact_mod_cast (sum_nonneg (s := univ) fun (b : B) _ => sum_nonneg (s := univ) fun (g : G) _ => sq_nonneg ((A b g : ℚ)-base b))
  have hcast : E ≤ ∑ i, (cost i : ℝ) := by dsimp [E]; exact_mod_cast hbank
  have hnorm : tiles * E ≤ k * radius^2 := calc
    _ ≤ tiles * ∑ i, (cost i : ℝ) := mul_le_mul_of_nonneg_left hcast ht
    _ = ∑ i, tiles*(cost i : ℝ) := mul_sum ..
    _ ≤ ∑ _ : Fin K, radius^2 := sum_le_sum fun i _ => hcost i
    _ = _ := by simp [k]
  have hscale : binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k) = E/k^2 := by
    simp only [binEnergy, Fintype.sum_prod_type, ← sub_div, div_pow, ← sum_div, E, bankEnergy, energy, Rat.cast_sum,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast]
    rw [sum_comm]
  change Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k)) ≤ radius / Real.sqrt k
  rw [hscale, Real.sqrt_div hE, Real.sqrt_sq hk.le, ← mul_div_assoc, ← Real.sqrt_mul ht,
    div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius)*Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- The complete (6.2) estimate for the actual sequentially updated count bank on the
product deck group. The raw one-pack bound is the geometric concentration bound applied
to the fixed candidate before its final translation. -/
theorem run_concentrated (hK : 0 < K) {radius : ℝ} (hr : 0 ≤ radius)
    (prob : Fin K → J → ℚ) (hn : ∀ i j, 0 ≤ prob i j) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1))
    (bound : ∀ i j, (Fintype.card G : ℝ) * ((energy (fun b g => (C i j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    Real.sqrt (Fintype.card G) * Real.sqrt (binEnergy (fun z : G × B =>
      (bank K z.2 z.1 : ℝ)/K - (base K z.2 : ℝ)/K)) ≤ radius / Real.sqrt K :=
  normalized_bound hK (Nat.cast_nonneg _) hr (bank K) (base K) _
    (run_energy prob hp C bank base choice deck start update means picked)
    (fun i => rawBudget_le (prob i) (hn i) (hp i) (C i) (bound i))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckEnergyArrays
section
/-! # Recovering the normalized bin arrays and motion means in equation (6.2) -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Physical moved counts on the tile-by-bin grid for one candidate and deck posttranslation. -/
def moved (C : Fin K → J → B → G → ℕ) (i : Fin K) (s : J × G) (a : G × B) : ℝ :=
  C i s.1 a.2 (s.2*a.1)

/-- Candidate probability times the uniform probability of its deck translation. -/
noncomputable def motionWeight (prob : Fin K → J → ℚ) (i : Fin K) (s : J × G) : ℝ :=
  (prob i s.1 : ℝ) / Fintype.card G

omit [Fintype B] in

/-- The rational accumulator mean is exactly the real motionMean of the placed pack. -/
theorem mean_cast (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ) (i : Fin K) (a : G × B) :
    ((PackedDeckMean.mean (prob i) (C i) a.2 1 : ℚ) : ℝ) =
      motionMean (motionWeight prob) (moved C) i a := by
  rw [PackedDeckMean.mean_eq _ _ _ 1, ← PackedDeckMean.mean_eq _ _ _ a.1]
  simp only [PackedDeckMean.mean, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    motionMean, motionWeight, moved, Fintype.sum_prod_type, ← mul_sum]
  apply sum_congr rfl
  intro j _
  ring

omit [Group G] in

/-- The unshifted count matrix in the geometric single-pack bound has the same energy as
the cast of its exact rational energy. -/
theorem energy_cast_counts (f : B → G → ℕ) :
    ((energy (fun b g => (f b g : ℚ)) : ℚ) : ℝ) =
      binEnergy (fun a : G × B => (f a.2 a.1 : ℝ)) := by
  simp only [energy, binEnergy, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype B] in

/-- For every coordinate, the final centered bank is the sum of the chosen counts minus
the sum of the true independent-motion means. -/
theorem centered_final (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (a : G × B) :
    (bank K a.2 a.1 : ℝ) - (base K a.2 : ℝ) =
      (∑ i, moved C i (choice i,deck i) a) - ∑ i, motionMean (motionWeight prob) (moved C) i a := by
  let diff (i : Fin K) := moved C i (choice i,deck i) a - motionMean (motionWeight prob) (moved C) i a
  let term (j : ℕ) := if h : j < K then diff ⟨j,h⟩ else 0
  have hb (t : ℕ) (ht : t ≤ K) : (bank t a.2 a.1 : ℝ) - (base t a.2 : ℝ) = ∑ j ∈ range t, term j := by
    induction t with
    | zero =>
      have he : (bank 0 a.2 a.1 : ℝ) = (base 0 a.2 : ℝ) := by exact_mod_cast start a.2 a.1
      simp [he]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have ha := update i a.2 a.1
      have hμ := means i a.2
      change bank (t+1) a.2 a.1 = bank t a.2 a.1 + C i (choice i) a.2 (deck i*a.1) at ha
      change base (t+1) a.2 = base t a.2 + PackedDeckMean.mean (prob i) (C i) a.2 1 at hμ
      rw [ha,hμ,Nat.cast_add,Rat.cast_add,mean_cast _ _ i a, sum_range_succ, ← ih (by omega)]
      have hs : term t = diff i := by simp [term, i, show t < K from ht]
      rw [hs]
      dsimp only [diff,moved]
      ring
  rw [hb K le_rfl, ← Fin.sum_univ_eq_sum_range term, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [term,diff,i.isLt]

/-- The left side of (6.2) in the independent-motion convention is precisely the normalized
final-bank energy controlled by the actual greedy run. -/
theorem normalized_array (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1) :
    binEnergy (fun a : G × B => (bank K a.2 a.1 : ℝ)/K - (base K a.2 : ℝ)/K) =
      binEnergy (fun a => (∑ i, moved C i (choice i,deck i) a)/K -
        (∑ i, motionMean (motionWeight prob) (moved C) i a)/K) := by
  apply congrArg binEnergy
  funext a
  rw [← sub_div, ← sub_div, centered_final prob C bank base choice deck start update means a]

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochStep
section
/-!
# Quantitative estimates for one combining step

These are the two estimates in (6.3). Their inputs separate the profile's
geometric saving, the finite-motion mean estimate, and the deviations bounded
in (6.2). In particular the error from integer pooling is divided by the
number of packs. The concentration estimate allows new incidences to be
duplicated among boundedly many neighboring tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {T B J : Type*} [Fintype T] [Fintype B] [Fintype J] [Nonempty J]

/-- The length estimate in (6.3), retaining the precise pooling cost and the
weighted variation constant for the actual bin arrays. -/
theorem normalized_length_saving (A : J → Equiv.Perm (T × B)) (length : T × B → ℝ)
    {h : ℝ} (hlen : ∀ b, 0 ≤ length b ∧ length b ≤ h) (hh : 0 ≤ h)
    (hpres : ∀ j b, length (A j b) = length b)
    (counts : T × B → ℕ) (mean : T × B → ℝ) {K ν W out err : ℝ} (hK : 0 < K) (hν : 0 ≤ ν)
    {m : ℕ} (hm : 0 < m)
    (hmean : W / 2 ≤ matchedLength A length mean)
    (hdev : Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun b => counts b / K - mean b)) ≤ err)
    (hsave : out / K ≤ W - ν * ((∑ b, length b * pooledBits m (fun j => counts (A j b))) / K)) :
    out / K ≤ (1 - ν / 2) * W +
        ν * (Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err))) +
        ν * ((∑ b, length b * (Fintype.card J * m : ℕ)) / K) := by
  let s : T × B → ℝ := fun b => counts b / K
  let error := fun b => s b - mean b
  let pooled := ∑ b, length b * pooledBits m (fun j => counts (A j b))
  let loss := ∑ b, length b * (Fintype.card J * m : ℕ)
  have herr : (∑ b, |error b|) ≤ Real.sqrt (Fintype.card B) * err :=
    (tile_l1_le error).trans (mul_le_mul_of_nonneg_left hdev (Real.sqrt_nonneg _))
  have htotal : (∑ b, length b * |error b|) ≤ h * (Real.sqrt (Fintype.card B) * err) := by
    calc
      _ ≤ ∑ b, h * |error b| := sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hlen b).2 (abs_nonneg _)
      _ = h * ∑ b, |error b| := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left herr hh
  have hlip := matchedLength_lipschitz A length s mean (fun b => (hlen b).1) hpres
  have hdiff := (abs_le.mp hlip).1
  have hweight := mul_le_mul_of_nonneg_left htotal
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  have hmatch : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) ≤
      matchedLength A length s := by
    change _ ≤ Fintype.card J * ∑ b, length b * |s b - mean b| at hlip
    dsimp [error] at hweight
    linarith
  have hpool := pooledLength_loss_le A length counts hm (fun b => (hlen b).1)
  change matchedLength A length (fun b => counts b) - pooled ≤ loss at hpool
  have hscaled := div_le_div_of_nonneg_right hpool hK.le
  rw [sub_div, ← matchedLength_div A length (fun b => (counts b : ℝ)) hK.le] at hscaled
  have hcombined : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) -
      loss / K ≤ pooled / K := by
    change matchedLength A length s - pooled / K ≤ loss / K at hscaled
    linarith
  have hweighted := mul_le_mul_of_nonneg_left hcombined hν
  change out / K ≤ W - ν * (pooled / K) at hsave
  change out / K ≤ (1 - ν / 2) * W + _ + ν * (loss / K)
  linarith

private theorem sqrt_binEnergy_triangle {α : Type*} [Fintype α] (x y : α → ℝ) :
    Real.sqrt (binEnergy (fun a => x a + y a)) ≤
      Real.sqrt (binEnergy x) + Real.sqrt (binEnergy y) := by
  have hx : 0 ≤ binEnergy x := sum_nonneg fun a _ => sq_nonneg (x a)
  have hy : 0 ≤ binEnergy y := sum_nonneg fun a _ => sq_nonneg (y a)
  have hid : binEnergy (fun a => x a + y a) = binEnergy x + binEnergy y + 2 * ∑ a, x a * y a := by
    simp only [binEnergy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  have hxy := Real.sum_mul_le_sqrt_mul_sqrt univ x y
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hid]
  change _ ≤ Real.sqrt (binEnergy x) * Real.sqrt (binEnergy y) at hxy
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The concentration estimate in (6.3) for profile replacements with
bounded neighboring source and output tiles. -/
theorem normalized_concentration [DecidableEq (T × B)]
    (near : T → Finset (T × B)) (s g : T × B → ℝ) (new : T → ℝ)
    (fanIn fanOut : ℕ) {W err : ℝ} (hnew : ∀ t, 0 ≤ new t)
    (hload : ∀ t, new t ≤ ∑ b ∈ near t, s b)
    (hIn : ∀ t, (near t).card ≤ fanIn)
    (hOut : ∀ b, (univ.filter fun t => b ∈ near t).card ≤ fanOut)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun b => s b - g b)) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy new) ≤
      Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  have hloc := sum_sq_locality near s new fanIn fanOut hnew hload hIn hOut
  change binEnergy new ≤ _ * binEnergy s at hloc
  have hs := Real.sqrt_le_sqrt hloc
  rw [Real.sqrt_mul (by positivity)] at hs
  have htri := sqrt_binEnergy_triangle g (fun b => s b - g b)
  simp only [add_sub_cancel] at htri
  calc
    _ ≤ Real.sqrt (Fintype.card T) * (Real.sqrt ((fanIn : ℝ) * fanOut) * Real.sqrt (binEnergy s)) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((fanIn : ℝ) * fanOut) * (Real.sqrt (Fintype.card T) *
        (Real.sqrt (binEnergy g) + Real.sqrt (binEnergy (fun b => s b - g b)))) := by
      rw [mul_left_comm]
      gcongr
    _ ≤ _ := by rw [mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hmean hdev) (Real.sqrt_nonneg _)

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochIdeal
section
/-!
# Ideal direction counts from independent Haar frames

Uniformly permute the speeds, then sample an independent Haar angle in every
surface factor. A sign change is a rotation by half a turn and preserves Haar
measure, and reordering an independent product of identical angular laws
preserves its law. Hence every signed coordinate permutation preserves the
ideal direction law, even if some speeds vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical

noncomputable section

/-- Haar probability for the component angle. -/
noncomputable def angularHaar : Measure Circle :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure angularHaar :=
  ⟨Measure.haarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩

instance : Measure.IsMulLeftInvariant angularHaar := by unfold angularHaar; infer_instance

variable {I : Type*} [Fintype I]

private noncomputable def angles (I : Type*) [Fintype I] := Measure.pi (fun _ : I => angularHaar)

private def rotateAngles (e : Equiv.Perm I) (s : I → Bool) (a : I → Circle) (i : I) : Circle :=
  (if s i then -1 else 1) * a (e i)

private theorem preserving_rotateAngles (e : Equiv.Perm I) (s : I → Bool) :
    MeasurePreserving (rotateAngles e s) (angles I) (angles I) := by
  have hperm : MeasurePreserving (fun (a : I → Circle) i => a (e i)) (angles I) (angles I) := by
    convert measurePreserving_piCongrLeft (α := fun _ : I => Circle)
      (fun _ : I => angularHaar) e.symm using 1
    · funext a i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    all_goals rfl
  have hrot : MeasurePreserving (fun (a : I → Circle) i => (if s i then -1 else 1) * a i)
      (angles I) (angles I) :=
    measurePreserving_pi (fun _ : I => angularHaar) (fun _ : I => angularHaar)
      (fun i => measurePreserving_mul_left angularHaar (if s i then -1 else 1))
  exact hrot.comp hperm

/-- Tangent vector in a chosen permutation of the speeds and component angles. -/
def fromAngles (speed : I → ℝ) (f : Equiv.Perm I) (a : I → Circle) :
    PiLp 2 fun _ : I => ℂ := WithLp.toLp 2 fun i => speed (f i) • (a i : ℂ)

omit [Fintype I] in
private theorem measurable_fromAngles (speed : I → ℝ) (f : Equiv.Perm I) :
    Measurable (fromAngles speed f) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i => by
    exact (measurable_const_smul (speed (f i))).comp
      (Circle.measurable_coe.comp (measurable_pi_apply (X := fun _ : I => Circle) i)))

omit [Fintype I] in
private theorem factorPerm_fromAngles (speed : I → ℝ) (e f : Equiv.Perm I) (s : I → Bool)
    (a : I → Circle) :
    factorPerm e s (fromAngles speed f a) =
      fromAngles speed (e.trans f) (rotateAngles e s a) := by
  ext1 i
  cases hs : s i
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]

/-- The mixture over all speed orderings of independent Haar component angles. -/
noncomputable def idealDirectionLaw (speed : I → ℝ) : Measure (PiLp 2 fun _ : I => ℂ) :=
  (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ •
    ∑ f : Equiv.Perm I, (angles I).map (fromAngles speed f)

instance (speed : I → ℝ) : IsProbabilityMeasure (idealDirectionLaw speed) := by
  classical
  constructor
  have hun (f : Equiv.Perm I) : ((angles I).map (fromAngles speed f)) univ = 1 := by
    rw [Measure.map_apply (measurable_fromAngles _ _) MeasurableSet.univ, preimage_univ]
    dsimp [angles]; simp
  simp [idealDirectionLaw, Measure.finsetSum_apply, hun]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

/-- The signed factor group preserves the manuscript's actual ideal law. -/
instance (speed : I → ℝ) : SMulInvariantMeasure (signedFactorGroup I) _
    (idealDirectionLaw speed) := by
  classical
  constructor
  intro g S hS
  obtain ⟨e, sign, hg⟩ := g.property
  change idealDirectionLaw speed (g.val ⁻¹' S) = _
  rw [hg]
  have hp := (factorPerm_isometry e sign).continuous.measurable
  have hterm (f : Equiv.Perm I) :
      ((angles I).map (fromAngles speed f)) ((factorPerm e sign) ⁻¹' S) =
        ((angles I).map (fromAngles speed (e.trans f))) S := by
    rw [Measure.map_apply (measurable_fromAngles _ _) (hS.preimage hp),
      Measure.map_apply (measurable_fromAngles _ _) hS]
    have he : (fromAngles speed f) ⁻¹' ((factorPerm e sign) ⁻¹' S) =
        (rotateAngles e sign) ⁻¹' (fromAngles speed (e.trans f) ⁻¹' S) := by
      ext a
      change (factorPerm e sign (fromAngles speed f a) ∈ S) ↔ _
      rw [factorPerm_fromAngles]
      rfl
    rw [he]
    exact (preserving_rotateAngles e sign).measure_preimage (hS.preimage (measurable_fromAngles _ _)).nullMeasurableSet
  simp only [idealDirectionLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    hterm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight e) (fun f => (angles I).map (fromAngles speed f) S)

/-- The mean ideal bin counts are invariant for each of the crossing
permutations, for the actual Haar-angle mixture. -/
theorem ideal_bin_invariant (speed : I → ℝ)
    (bins : DirectionBins (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ))
    (g : signedFactorGroup I) (b : bins.Address) :
    idealDirectionLaw speed (bins.code ⁻¹' {bins.perm g b}) =
      idealDirectionLaw speed (bins.code ⁻¹' {b}) :=
  bins.ideal_mass _ g b

end

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochPlacement
section
/-!
# Placing a profiled crossing at the representative center

Scale the Euclidean gadget by half the segment length, embed its axes by
the signed factor directions and move the resulting product configuration
to the chosen center. Its ordinary and selector wires retain at least
the Euclidean saving after paying for a separate hook at each port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

universe u

variable {I : Type*} [Fintype I] {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Moving the standard point to the chosen center by a translation and
positive scaling in each upper half-plane. -/
noncomputable def shiftTo (center x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => (center i).re +ᵥ
    ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) • (x i))

/-- Center shifts preserve the product metric exactly. -/
theorem shiftTo_isometry (center : HyperbolicHost I) : Isometry (shiftTo center) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show dist (shiftTo center x i) (shiftTo center y i) = dist (x i) (y i) from
    ((UpperHalfPlane.isometry_real_vadd (center i).re).comp
      (UpperHalfPlane.isometry_pos_mul ⟨(center i).im, (center i).im_pos⟩)).dist_eq _ _]

omit [Fintype I] in
/-- The origin of the translated tangent chart is the actual representative center. -/
theorem shiftTo_chart_zero (center : HyperbolicHost I) :
    shiftTo center (productChart 0) = center := by
  ext1 i
  apply UpperHalfPlane.ext_re_im
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).re = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re]
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).im = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im]

/-- The Euclidean gadget axes embed as the orthonormal signed factor permutations
of the representative tangent direction. -/
noncomputable def crossingAxes (u : Direction D ℂ) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] Direction D ℂ := by
  let basis := EuclideanSpace.basisFun (Fin D) ℝ
  let f := basis.toBasis.constr ℝ (fun j => signedFlip j u)
  apply f.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal
  have h : f ∘ basis.toBasis = fun j => signedFlip j u :=
    funext fun j => basis.toBasis.constr_basis ℝ _ j
  rw [h]
  exact signedFlip_orthonormal u hu

/-- The image of a positive axis terminal is its prescribed direction. Negative
terminals follow by linearity of the embedding. -/
theorem crossingAxes_axis (u : Direction D ℂ) (hu : ‖u‖ = 1) (j : Fin D) :
    crossingAxes u hu (EuclideanSpace.single j 1) = signedFlip j u := by
  change (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr ℝ (fun j => signedFlip j u)
      (EuclideanSpace.single j 1) = _
  rw [← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr_basis ℝ _ j

/-- Actual weighted wire cost after placing all sites of one profile in the host. -/
noncomputable def placedCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) :
    ℝ := ∑ e : N.Edge, (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e))

/-- Actual hook cost, including a separate hook of the whole port width for
each displaced external terminal. -/
noncomputable def hookCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) (actual : P → H) : ℝ :=
  ∑ p, (bits p : ℝ) * dist (actual p) (place (N.attach p))

/-- A strict profile saving in the Euclidean unit ball survives uniform
rescaling, embedding into any product tangent plane, translation to any
representative center, and terminal displacements. This single radius works
for every number of copies and every term histogram of the identity. -/
theorem place_profile_saving {ν : ℝ} (hν : 0 < ν) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ {D : ℕ} {P : Type u} [Fintype P] {bits : P → ℕ}
      (N : Crossing.Network D P bits)
      (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
      (center : HyperbolicHost I) (actual : P → HyperbolicHost I),
      let total := ∑ p, (bits p : ℝ)
      let place := fun v => shiftTo center (productChart (s • axes (N.position v)))
      let canonical := fun p => shiftTo center (productLine (axes (N.position (N.attach p))) s)
      N.cost ≤ (1 - ν) * total →
      (∀ p, dist (actual p) (canonical p) ≤ (ν / 4) * s) →
      placedCost N place + hookCost N place actual ≤ (1 - ν / 2) * s * total := by
  obtain ⟨h, hh, hhook⟩ := uniform_product_hooks (I := I) (show 0 < ν / 4 by positivity)
  refine ⟨h, hh, ?_⟩
  intro s hs D P inst bits N axes center actual total place canonical hc ha
  have hwire : placedCost N place ≤ s * N.cost := by
    unfold placedCost Crossing.Network.cost
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    dsimp only [place]
    rw [(shiftTo_isometry center).dist_eq, mul_left_comm s]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (productChart_dist_le _ _).trans_eq
    rw [dist_smul₀, axes.isometry.dist_eq, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hport : hookCost N place actual ≤ (ν / 2 * s) * total := by
    dsimp only [hookCost, total]
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [mul_comm (ν / 2 * s)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hx := hhook s hs (axes (N.position (N.attach p)))
      (by simpa using N.in_ball (N.attach p))
    have hcan : dist (canonical p) (place (N.attach p)) ≤ ν / 4 * s := by
      dsimp only [canonical, place]
      rw [(shiftTo_isometry center).dist_eq, dist_comm]
      exact hx
    linarith only [dist_triangle (actual p) (canonical p) (place (N.attach p)), ha p, hcan]
  have hscaled := mul_le_mul_of_nonneg_left hc hs.1
  linarith only [hwire, hport, hscaled]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BitVolume
section
/-!
# Degree and volume of bit networks

A bit wire has one binary index. A loop supplies two local ports at its
site, and an open wire supplies one local port at its attachment site.
The volume counts vertices and wires, including the external wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Volume of a network with one bit on every cable and every external port. -/
def bitVolume (N : Network D P bits) : ℕ :=
  Fintype.card N.Site + Fintype.card N.Edge + Fintype.card P

open scoped Classical in
/-- Degree counts incidences, even if the two ends of a cable have the same site. -/
noncomputable def bitDegree (N : Network D P bits) (v : N.Site) : ℕ :=
  (Finset.univ.filter (fun e : P ⊕ N.Edge × Bool =>
    Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1) e = v)).card

/-- Each index carries a single bit, and no site has more than three ports. -/
def Trivalent (N : Network D P (fun _ => 1)) : Prop :=
  (∀ e, N.width e = 1) ∧ ∀ v, N.bitDegree v ≤ 3

end Crossing.Network

end BorderVNP
end Computability
end OAI
end
