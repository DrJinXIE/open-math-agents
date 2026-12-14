-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Pi

-- SOURCE OAI.LinearAlgebra.SpectralBooks.RieszSplit
section
/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianAbsolute
section
/-! # Absolute first moment of the standard Gaussian -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianTies
section
/-! # Uniqueness of projections of a finite set in a Gaussian direction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A tie between two distinct points has Gaussian measure zero, since their
difference gives a one-dimensional projection of positive variance. -/
theorem measure_projection_tie_eq_zero {x y : E} (hxy : x ≠ y) :
    stdGaussian E {u : E | ⟪u, x⟫ = ⟪u, y⟫} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ (x - y)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos hnorm
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  convert hzero using 2
  ext u
  change ⟪u, x⟫ = ⟪u, y⟫ ↔ ⟪x - y, u⟫ = 0
  rw [real_inner_comm u (x - y), inner_sub_right, sub_eq_zero]

/-- Almost every Gaussian direction separates every pair in a finite point set. -/
theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [ae_iff, not_not] using measure_projection_tie_eq_zero hxy
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianSquares
section
/-! # Mean square of independent standard Gaussian coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section

/-- The law of a countably infinite sequence of independent standard normals. -/
noncomputable def gaussianSequence : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

instance : IsProbabilityMeasure gaussianSequence := by
  unfold gaussianSequence
  infer_instance

theorem gaussianSequence_map_zero :
    Measure.map (fun x : ℕ → ℝ ↦ x 0) gaussianSequence = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) 0

/-- The empirical second moment of the coordinates after the zeroth tends to one. -/
theorem gaussianSquares_tendsto :
    ∀ᵐ x ∂gaussianSequence, Tendsto
      (fun d : ℕ ↦ (∑ i ∈ Finset.range d, x (i + 1) ^ 2) / (d : ℝ)) atTop (𝓝 1) := by
  let X (i : ℕ) (x : ℕ → ℝ) := x (i + 1) ^ 2
  have hLaw (i : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x (i + 1)) (gaussianReal 0 1)
      gaussianSequence :=
    ⟨(measurable_pi_apply (i + 1)).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (i + 1)⟩
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x) (by simp) 2
  have hIndep : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i ^ 2) gaussianSequence :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (t : ℝ) ↦ t ^ 2) (by fun_prop)
  have hmean : ∫ x, X 0 x ∂gaussianSequence = 1 := by
    calc
      _ = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 :=
        (hLaw 0).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      _ = 1 := by
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        simpa using hv
  rw [← hmean]
  exact strong_law_ae_real X ((hLaw 0).integrable_comp hsq)
    (fun i j hij ↦ hIndep.indepFun (Nat.succ_ne_succ_iff.mpr hij))
    (fun i ↦ ((hLaw i).identDistrib (hLaw 0)).comp (u := fun t : ℝ ↦ t ^ 2) (by fun_prop))

/-- The Student variate with `d` degrees of freedom, coupled to its limiting normal
using independent Gaussian coordinates for its denominator. -/
noncomputable def studentVariate (d : ℕ) (x : ℕ → ℝ) : ℝ :=
  x 0 / Real.sqrt ((∑ i ∈ Finset.range d, x (i + 1) ^ 2) / (d : ℝ))

@[fun_prop]
theorem measurable_studentVariate (d : ℕ) : Measurable (studentVariate d) := by
  unfold studentVariate
  fun_prop

/-- Under the Gaussian coupling the Student variates converge almost surely to the numerator. -/
theorem studentVariate_tendsto :
    ∀ᵐ x ∂gaussianSequence, Tendsto (fun d ↦ studentVariate d x) atTop (𝓝 (x 0)) := by
  filter_upwards [gaussianSquares_tendsto] with x hx
  simpa only [studentVariate, Pi.div_def, Real.sqrt_one, div_one] using
    (tendsto_const_nhds (x := x 0)).div hx.sqrt (by simp)

/-- Upper tails of the Student variates converge to the standard Gaussian tail,
including along any sequence of convergent thresholds. -/
theorem studentVariate_tail_tendsto {s : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun d ↦ gaussianSequence.real {x | s d ≤ studentVariate d x})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Ici a))) := by
  have hLaw : HasLaw (fun x : ℕ → ℝ ↦ x 0) (gaussianReal 0 1) gaussianSequence :=
    ⟨(measurable_pi_apply 0).aemeasurable, gaussianSequence_map_zero⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hne : ∀ᵐ x ∂gaussianSequence, x 0 ≠ a :=
    (hLaw.ae_iff (p := fun t ↦ t ≠ a) (by fun_prop)).mpr ((gaussianReal 0 1).ae_ne a)
  have hlim : Tendsto (fun d ↦ gaussianSequence {x | s d ≤ studentVariate d x})
      atTop (𝓝 (gaussianSequence {x | a ≤ x 0})) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (measurableSet_le measurable_const (measurable_pi_apply 0))
        (fun d ↦ measurableSet_le measurable_const (measurable_studentVariate d))
    filter_upwards [studentVariate_tendsto, hne] with x hx hxa
    rcases lt_or_gt_of_ne hxa with h | h
    · filter_upwards [hx.eventually_lt hs h] with d hd
      exact iff_of_false (not_le.mpr hd) (not_le.mpr h)
    · filter_upwards [hs.eventually_lt hx h] with d hd
      exact iff_of_true hd.le h.le
  have htail : gaussianSequence.real {x | a ≤ x 0} = (gaussianReal 0 1).real (Set.Ici a) :=
    hLaw.measureReal_eq (p := fun t ↦ a ≤ t) measurableSet_Ici
  rw [← htail]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StraighteningCount
section
/-!
# Counting leaves in the straightening procedure

Replacing one packet of `m` bits branches at most `2^(σm)` times and lowers
the integral potential by at least `m` along every branch. The actual packet
width and the children can depend on the current graph. A terminal expansion
costs a fixed factor for the bounded-width wires that still cross.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- Iterate direct-sum comparisons, with bounds on the number of sources and
on each source's incident widths. `bounded y x` records the latter condition,
and `good` is the noncrossing predicate. -/
theorem straightening_count_of_steps {S R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] (tensor : S → R) (potential : S → ℕ)
    (good : S → Prop) (bounded : S → S → Prop)
    (trans : ∀ {u v w}, bounded u v → bounded v w → bounded u w) {σ D : ℝ} (hσ : 0 ≤ σ)
    (step : ∀ x : S,
      (∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^D ∧
        (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i)) ∨
      (∃ m : ℕ, 0 < m ∧ ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ*m) ∧
        (∀ i, potential (terms i) + m ≤ potential x ∧ bounded (terms i) x) ∧
        tensor x ≤ ∑ i, tensor (terms i))) (x : S) :
    ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ * potential x + D) ∧
      (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i) := by
  induction h : potential x using Nat.strong_induction_on generalizing x with
  | h d ih =>
    rcases step x with ⟨L,t,hL,ht,hs⟩ | ⟨m, hm, L, t, hL, ht, hs⟩
    · refine ⟨L, t, hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), ht, hs⟩
      linarith only [mul_nonneg hσ (Nat.cast_nonneg (α := ℝ) d)]
    · have smaller (i : Fin L) : potential (t i) < d := by
        have := (ht i).1
        omega
      choose size leaf hcount hleaf hcomp using fun i => ih _ (smaller i) _ rfl
      let P := (i : Fin L) × Fin (size i)
      let fam (p : P) := leaf p.1 p.2
      let e := Fintype.equivFin P
      let b := (2:ℝ)^(σ * ((d:ℝ)-m) + D)
      have hb (i : Fin L) : (size i : ℝ) ≤ b := by
        apply (hcount i).trans
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ hσ
        have hpm : potential (t i) + m ≤ d := (ht i).1.trans_eq h
        have hh : (potential (t i):ℝ) + m ≤ d := by exact_mod_cast hpm
        linarith
      refine ⟨Fintype.card P, fam ∘ e.symm, ?_, fun i => ⟨(hleaf _ _).1,
        trans (hleaf _ _).2 (ht _).2⟩, ?_⟩
      · calc
          (Fintype.card P:ℝ) = ∑ i, (size i : ℝ) := by simp [P]
          _ ≤ ∑ _i : Fin L, b := Finset.sum_le_sum fun i _ => hb i
          _ = L*b := by simp
          _ ≤ (2:ℝ)^(σ*m)*b := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by norm_num) _)
          _ = _ := by
            dsimp [b]
            rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
            congr 1
            ring
      · calc
          tensor x ≤ ∑ i, tensor (t i) := hs
          _ ≤ ∑ i, ∑ j, tensor (leaf i j) := Finset.sum_le_sum fun i _ => hcomp i
          _ = ∑ p : P, tensor (fam p) := (Fintype.sum_sigma (fun p : P => tensor (fam p))).symm
          _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationCoverBound
section
/-! # Probability estimate for covering ordered pairs by permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The number of independent permutations used in Lemma `lem:stretch`
makes the union bound over all ordered pairs strictly less than one. -/
theorem missedPairs_lt_one (N : ℕ) (hN : 0 < N) :
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^(⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) < 1 := by
  let M := ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊
  change (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M < 1
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hn'
  have hlogb : Real.log 2 + Real.log N ≤ Real.logb 2 (2 * (N : ℝ)) := by
    rw [Real.logb, Real.log_mul (by norm_num) hn.ne']
    apply (le_div_iff₀ hlog2).2
    exact mul_le_of_le_one_right (by positivity) hlog2'
  have hexp : 2 * Real.log N < (M : ℝ) / N := by
    apply (lt_div_iff₀ hn).2
    calc
      2 * Real.log N * N < 3 * (N : ℝ) * (Real.log 2 + Real.log N) := by
        nlinarith [mul_pos hn hlog2, mul_nonneg hn.le hlog]
      _ ≤ 3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ)) := by gcongr
      _ ≤ (M : ℝ) := Nat.le_ceil _
  have hbase : 0 ≤ 1 - 1 / (N : ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr hn')
  calc
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M ≤
        (N : ℝ)^2 * (Real.exp (-(1 / (N : ℝ))))^M := by
      gcongr
      linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
    _ = Real.exp (Real.log ((N : ℝ)^2) - (M : ℝ) / N) := by
      rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
      congr 2
      ring
    _ < 1 := by
      rw [Real.exp_lt_one_iff, Real.log_pow]
      norm_num at *
      linarith

/-- For words of length `m` on `R` letters, the base-two logarithm of the
union-bound list size exceeds `m * logb 2 R` by at most a logarithmic term. -/
theorem permutationCover_logb_le {R m N M : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hN : 0 < N) (hM : 0 < M)
    (hwords : N ≤ R^m) (hcover : M ≤ ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) :
    Real.logb 2 M ≤ m * Real.logb 2 R + Real.logb 2 (4 * (1 + Real.logb 2 R)) +
      Real.logb 2 m := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogR := Real.logb_nonneg base hR1
  have hlogN := Real.logb_nonneg base hn1
  have hnle : (N : ℝ) ≤ (R : ℝ)^m := by exact_mod_cast hwords
  have hlogs := Real.logb_le_logb_of_le base (by positivity) hnle
  rw [Real.logb_pow] at hlogs
  have htwice : Real.logb 2 (2 * (N : ℝ)) = 1 + Real.logb 2 N := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N))
  rw [htwice] at hcover
  have hM' : (M : ℝ) ≤ ⌈3 * (N : ℝ) * (1 + Real.logb 2 N)⌉₊ := by exact_mod_cast hcover
  have hfactor : 1 + Real.logb 2 N ≤ (1 + Real.logb 2 R) * m := by linarith
  have hMle : (M : ℝ) ≤ (R : ℝ)^m * (4 * (1 + Real.logb 2 R)) * m := by
    calc
      (M : ℝ) ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N) + 1 := (hM'.trans hceil.le)
      _ ≤ 4 * (N : ℝ) * (1 + Real.logb 2 N) := by nlinarith [mul_nonneg (Nat.cast_nonneg N) hlogN]
      _ ≤ 4 * (R : ℝ)^m * ((1 + Real.logb 2 R) * m) :=
        mul_le_mul (by gcongr) hfactor (by positivity) (by positivity)
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le base (by positivity) hMle
  rwa [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h

open Filter
open scoped Topology

/-- The logarithmic overhead in the permutation-cover bound vanishes after
normalization by word length for every fixed alphabet size. -/
theorem tendsto_permutationCover_error (R : ℕ) :
    Tendsto (fun m : ℕ ↦ (Real.logb 2 (4 * (1 + Real.logb 2 R)) + Real.logb 2 m) / m)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ ↦ Real.logb 2 m / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [add_div, add_zero] using
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 (4 * (1 + Real.logb 2 R)))).add hlog

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentPrice
section
/-! # One-sided tangent prices of convex dilation profiles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- At the center of a dilation the price vanishes. Nonnegativity then bounds
its increasing secant slopes from below, giving a finite tangent price. -/
theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩

/-- Dilating the configuration by a positive factor multiplies its tangent
price by the same factor. -/
theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroupedSlices
section
/-!
# Changing the grouped site to a basis of slices

The rows of a grouped tensor are its coordinate slices. Replacing these rows
by a basis of their span gives mutual restrictions by linear maps on the
grouped factor. The coordinate indexing the ungrouped factors can itself be
a product, and the maps below leave every such coordinate fixed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

variable {K A B I : Type*} [Field K] [Fintype A] [Fintype I]

/-- The grouped-site coefficient maps in both directions between a tensor's
family of slices and a basis of their span. -/
theorem groupedSliceBasis_mutualRestriction (rows : A → B → K)
    (w : Module.Basis I K (Submodule.span K (Set.range rows))) :
    (∃ expand : A → I → K, ∀ a b,
      ∑ i, expand a i * (w i).val b = rows a b) ∧
    (∃ compress : I → A → K, ∀ i b,
      ∑ a, compress i a * rows a b = (w i).val b) := by
  classical
  let row (a : A) : Submodule.span K (Set.range rows) :=
    ⟨rows a, Submodule.subset_span (Set.mem_range_self a)⟩
  constructor
  · refine ⟨fun a => w.repr (row a), ?_⟩
    intro a b
    have h := congrArg (fun x : Submodule.span K (Set.range rows) => x.val b)
      (w.sum_repr (row a))
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, row] using h
  · have h (i : I) := (Submodule.mem_span_range_iff_exists_fun K).mp (w i).property
    choose compress hcompress using h
    refine ⟨compress, fun i b => ?_⟩
    simpa [Finset.sum_apply] using congrFun (hcompress i) b

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ScalarSpanDescent
section
/-! # Descent of span membership under scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- If scalar extension expresses a ground-field function in the span of a finite
family of ground-field functions, an expansion already exists over the ground field. -/
theorem mem_span_of_map_mem_span {F E X J : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype J] (x : X → F) (U : J → X → F)
    (h : (fun i => algebraMap F E (x i)) ∈
      Submodule.span E (Set.range (fun j i => algebraMap F E (U j i)))) :
    x ∈ Submodule.span F (Set.range U) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have retract (t : F) : l (algebraMap F E t) = t := LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h
  refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨fun j => l (a j), ?_⟩
  funext i
  have hi := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have hli := congrArg l hi
  rw [map_sum, retract] at hli
  convert hli using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (a j), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConvexPatch
section
/-! # Recovering a convex dilation profile from its one-sided slopes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift

/-- The last real-variable step of the flat diagonal law. Here `f t` is the price
of the configuration dilated by `t` and `W` is its normalized mean width. -/
theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

/-- Version of the convex patch argument using an eventual epsilon bound for
each interior difference quotient. -/
theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AffinePatch
section
/-! # Centering a Euclidean patch in its affine span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty convex patch admits affine Euclidean coordinates centered at a
relative interior point. This also applies to a singleton in its zero-dimensional span. -/
theorem exists_centered_affinePatch {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    ∃ i : (affineSpan ℝ C).direction →ᵃⁱ[ℝ] E,
      C ⊆ range i ∧ (0 : (affineSpan ℝ C).direction) ∈ interior (i ⁻¹' C) := by
  let A := affineSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  let : Nonempty A := ⟨⟨x, subset_affineSpan ℝ C hx⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hC (show C.Nonempty from ⟨x, hx⟩)
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ z
  let i := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    let y' : A := ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨v, hv⟩ := e.surjective y'
    exact ⟨v, congrArg Subtype.val hv⟩
  · let B : Set A := Subtype.val ⁻¹' C
    change 0 ∈ interior (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior B
    simpa [e] using hz

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChiRadius
section
/-! # Gaussian radial integrals

The chi density in positive integral dimension, its first moment, the effect of
size biasing by the radius, and its squared-radius Laplace transform.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Set MeasureTheory

section

/-- The unnormalized chi density with Gaussian decay coefficient `b`. -/
def chiKernel (q : ℕ) (b : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun h : ℝ ↦ h ^ ((q : ℝ) - 1) * Real.exp (-b * h ^ 2))

/-- The integral of the unnormalized standard chi density. -/
def chiNormalizer (q : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (-(q : ℝ) / 2) * (1 / 2) * Real.Gamma ((q : ℝ) / 2)

/-- Density of the chi distribution with `q` degrees of freedom. -/
def chiDensity (q : ℕ) (h : ℝ) : ℝ := (chiNormalizer q)⁻¹ * chiKernel q (1 / 2) h

/-- The mean radius, as a ratio of consecutive radial normalization factors. -/
def chiMean (q : ℕ) : ℝ := chiNormalizer (q + 1) / chiNormalizer q

lemma chiNormalizer_pos {q : ℕ} (hq : 0 < q) : 0 < chiNormalizer q := by
  unfold chiNormalizer
  have h : 0 < (q : ℝ) / 2 := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) (Real.Gamma_pos_of_pos h)

lemma chiMean_pos {q : ℕ} (hq : 0 < q) : 0 < chiMean q :=
  div_pos (chiNormalizer_pos (Nat.succ_pos _)) (chiNormalizer_pos hq)

lemma measurable_chiKernel (q : ℕ) (b : ℝ) : Measurable (chiKernel q b) := by
  unfold chiKernel
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

lemma measurable_chiDensity (q : ℕ) : Measurable (chiDensity q) :=
  measurable_const.mul (measurable_chiKernel q _)

lemma chiKernel_nonneg (q : ℕ) (b h : ℝ) : 0 ≤ chiKernel q b h := by
  by_cases hh : 0 < h
  · simp only [chiKernel, indicator_of_mem (mem_Ioi.mpr hh)]
    positivity
  · simp [chiKernel, hh]

lemma chiDensity_nonneg {q : ℕ} (hq : 0 < q) (h : ℝ) : 0 ≤ chiDensity q h :=
  mul_nonneg (inv_nonneg.mpr (chiNormalizer_pos hq).le) (chiKernel_nonneg ..)

lemma integrable_chiKernel {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    Integrable (chiKernel q b) := by
  unfold chiKernel
  rw [integrable_indicator_iff measurableSet_Ioi]
  apply integrableOn_rpow_mul_exp_neg_mul_sq hb
  have : 0 < (q : ℝ) := by exact_mod_cast hq
  linarith

lemma integral_chiKernel {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    ∫ h, chiKernel q b h = b ^ (-(q : ℝ) / 2) * (1 / 2) * Real.Gamma ((q : ℝ) / 2) := by
  unfold chiKernel
  rw [integral_indicator measurableSet_Ioi]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  simpa only [Real.rpow_two, sub_add_cancel] using
    (integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (q : ℝ) - 1)
      (by norm_num) (by linarith) hb)

lemma integrable_chiDensity {q : ℕ} (hq : 0 < q) : Integrable (chiDensity q) :=
  (integrable_chiKernel hq (by norm_num : 0 < (1/2 : ℝ))).const_mul _

lemma integral_chiDensity {q : ℕ} (hq : 0 < q) : ∫ h, chiDensity q h = 1 := by
  unfold chiDensity
  rw [integral_const_mul, integral_chiKernel hq (by norm_num)]
  exact inv_mul_cancel₀ (chiNormalizer_pos hq).ne'

/-- Weighting by the radius changes the radial dimension from `q` to `q + 1`. -/
theorem chiDensity_sizeBias {q : ℕ} (hq : 0 < q) (h : ℝ) :
    h * chiDensity q h = chiMean q * chiDensity (q + 1) h := by
  by_cases hh : 0 < h
  · simp only [chiDensity, chiKernel, indicator_of_mem (mem_Ioi.mpr hh), Nat.cast_add_one,
      add_sub_cancel_right, chiMean]
    rw [Real.rpow_sub_one hh.ne']
    field_simp [hh.ne', (chiNormalizer_pos hq).ne', (chiNormalizer_pos (Nat.succ_pos q)).ne']
  · simp [chiDensity, chiKernel, hh]

lemma integrable_mul_chiDensity {q : ℕ} (hq : 0 < q) :
    Integrable (fun h ↦ h * chiDensity q h) := by
  simp_rw [chiDensity_sizeBias hq]
  exact (integrable_chiDensity (Nat.succ_pos q)).const_mul _

lemma integral_mul_chiDensity {q : ℕ} (hq : 0 < q) : ∫ h, h * chiDensity q h = chiMean q := by
  simp_rw [chiDensity_sizeBias hq]
  rw [integral_const_mul, integral_chiDensity (Nat.succ_pos q), mul_one]

private lemma chiDensity_mul_exp (q : ℕ) (t h : ℝ) :
    chiDensity q h * Real.exp (-(t * h ^ 2) / 2) =
      (chiNormalizer q)⁻¹ * chiKernel q ((1 + t) * (1 / 2)) h := by
  by_cases hh : 0 < h
  · simp only [chiDensity, chiKernel, indicator_of_mem (mem_Ioi.mpr hh), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  · simp [chiDensity, chiKernel, hh]

lemma integrable_chiDensity_laplace {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun h ↦ chiDensity q h * Real.exp (-(t * h ^ 2) / 2)) := by
  simp_rw [chiDensity_mul_exp]
  exact (integrable_chiKernel hq (by positivity)).const_mul _

/-- The Laplace transform of half the squared standard Gaussian radius. -/
theorem integral_chiDensity_laplace {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    ∫ h : ℝ, chiDensity q h * Real.exp (-(t * h ^ 2) / 2) = (1 + t) ^ (-(q : ℝ) / 2) := by
  simp_rw [chiDensity_mul_exp]
  rw [integral_const_mul, integral_chiKernel hq (by positivity),
    Real.mul_rpow (by positivity) (by norm_num)]
  change (chiNormalizer q)⁻¹ * _ = _
  rw [mul_assoc ((1 + t) ^ _), mul_assoc ((1 + t) ^ _)]
  change (chiNormalizer q)⁻¹ * (_ * chiNormalizer q) = _
  field_simp [(chiNormalizer_pos hq).ne']

/-- The polar-coordinate radial integral, expressed in terms of the normalized chi law. -/
theorem integral_chiKernel_nat_eq {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Real.exp (-r ^ 2 / 2) * f r) =
      chiNormalizer q * ∫ r, chiDensity q r * f r := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : 0 < r
  · simp only [indicator_of_mem (mem_Ioi.mpr hr), chiDensity, chiKernel]
    have hcast : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
    rw [← hcast, Real.rpow_natCast]
    rw [show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
    field_simp [(chiNormalizer_pos hq).ne']
  · simp [chiDensity, chiKernel, hr]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianRadiusLaw
section
/-! # The radius of a standard Gaussian vector

Cartesian factorization yields the Gaussian volume density. Polar integration then gives
the distribution of the length of the vector.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section

private theorem pi_gaussianReal_density (q : ℕ) :
    (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) =
      volume.withDensity (fun x : Fin q → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi := Integrable.fintype_prod (μ := fun i : Fin q ↦ volume.restrict (s i))
    (f := fun _ ↦ gaussianPDFReal 0 1) (fun _ ↦ (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (fun x ↦
    Finset.prod_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ (x i)))),
    integral_fintype_prod_eq_prod (fun _ : Fin q ↦ gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]

private theorem prod_gaussianPDFReal (q : ℕ) (x : Fin q → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (x i)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The density of a standard Gaussian vector depends only on its Euclidean norm. -/
theorem euclidean_stdGaussian_density (q : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin q)) = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin q) ↦ ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖x‖ ^ 2 / 2))) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_density]
  ext s hs
  have hm := PiLp.volume_preserving_toLp (Fin q)
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs]
  simp_rw [prod_gaussianPDFReal]
  exact hm.setLIntegral_comp_preimage hs (f := fun x : EuclideanSpace ℝ (Fin q) ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖x‖ ^ 2 / 2))) (by fun_prop)

/-- Polar integration reduces an arbitrary radial observable to one real integral. -/
theorem integral_stdGaussian_norm {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin q), f ‖x‖ ∂stdGaussian _ =
      ((q : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) *
        (Real.sqrt (2 * Real.pi))⁻¹ ^ q) *
        ∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Real.exp (-r ^ 2 / 2) * f r := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [euclidean_stdGaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ q := by positivity
  simp only [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le), smul_eq_mul]
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin q)))
    (fun r ↦ ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-r ^ 2 / 2)) * f r)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc (q : ℝ), mul_assoc ((q : ℝ) * _)]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  ring

/-- Integrating the norm of a standard Gaussian vector against its chi density. -/
theorem integral_stdGaussian_norm_eq_chi {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin q), f ‖x‖ ∂stdGaussian _ =
      ∫ r, chiDensity q r * f r := by
  have h := integral_stdGaussian_norm hq (fun _ ↦ 1)
  rw [integral_chiKernel_nat_eq hq] at h
  simp only [integral_const, probReal_univ, one_smul, mul_one,
    integral_chiDensity hq] at h
  rw [integral_stdGaussian_norm hq, integral_chiKernel_nat_eq hq, ← mul_assoc, ← h, one_mul]

/-- Orthonormal coordinates give the same radial integral on an arbitrary Euclidean space. -/
theorem integral_stdGaussian_norm_eq_chi_finrank (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hq : 0 < Module.finrank ℝ E) (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ ∂stdGaussian E = ∫ r, chiDensity (Module.finrank ℝ E) r * f r := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have hm : MeasurePreserving e (stdGaussian E) (stdGaussian _) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  rw [← integral_stdGaussian_norm_eq_chi hq,
    ← hm.integral_comp e.toHomeomorph.measurableEmbedding (fun x ↦ f ‖x‖)]
  simp

/-- The length of a standard Gaussian vector in positive dimension has the chi law. -/
theorem map_norm_stdGaussian_eq_chi {q : ℕ} (hq : 0 < q) :
    (stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun x ↦ ‖x‖) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (chiDensity q r)) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_chiDensity hq).2
  ext s hs
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map (by fun_prop) ((measurable_one.indicator hs).aestronglyMeasurable),
    integral_stdGaussian_norm_eq_chi hq, integral_withDensity_eq_integral_toReal_smul
      (measurable_chiDensity q).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (chiDensity_nonneg hq _), smul_eq_mul]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlaneCompression
section
/-!
# Iterating the compression of spherical maps

In the Tree case of the circuit dichotomy, each network compression replaces
the size bound `N` by `max 1 (N / a)`. Its table width satisfies
`w' ≤ 10 w + B log(2N)`. Here we count all successive table-building gates,
including the last contraction, and recover the exponent `log_a 10` in the
planar network bound used to exclude Tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The remaining vertex bound after `j` compression rounds. -/
def compressedVertexBound (a N j : ℕ) : ℕ := max 1 (N / a ^ j)

theorem compressedVertexBound_succ {a : ℕ} (ha : 1 < a) (N j : ℕ) :
    compressedVertexBound a N (j+1) = max 1 (compressedVertexBound a N j / a) := by
  unfold compressedVertexBound
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  by_cases h : N / a ^ j = 0
  · simp [h, Nat.div_eq_of_lt ha]
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]

theorem compressedVertexBound_clog {a : ℕ} (ha : 1 < a) (N : ℕ) :
    compressedVertexBound a N (Nat.clog a N) = 1 :=
  max_eq_left (Nat.div_le_of_le_mul (by simpa using Nat.le_pow_clog ha N))

private theorem ten_pow_rounds_le {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N) :
    (10:ℝ)^Nat.clog a N ≤ 10 * (N:ℝ)^Real.logb a 10 := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg ha' hN')
  rw [Real.natCeil_logb_natCast] at h
  calc
    _ = (10:ℝ) ^ ((Nat.clog a N:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (10:ℝ) ^ (Real.logb a N + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 10), Real.rpow_one, mul_comm]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 10),
        Real.rpow_def_of_pos (zero_lt_one.trans_le hN')]
      congr 1
      unfold Real.logb
      ring

/-- Adding a fixed width charge once makes the accumulated width geometric. -/
private theorem compressedWidth {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {L : ℕ}
    (hu : ∀ i, i < L → w (i+1) ≤ 10 * w i + B) (j : ℕ) (hj : j ≤ L) :
    w j + B ≤ (10:ℝ)^j * (w 0 + B) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hu j (by omega)
    have g := ih (by omega)
    rw [pow_succ]
    linarith only [h, g, hB]

/-- Uniform constants in the width and gate estimates give a uniform
`2 ^ (C * N^(log_a 10) * log(2N))` upper bound after all rounds. The last
entry of `cost` accounts for contraction at the one-vertex bound. -/
theorem iterated_compression_size {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (w cost : ℕ → ℝ)
    (init : w 0 ≤ B * Real.log (2*N))
    (width : ∀ j, j < Nat.clog a N → w (j+1) ≤ 10 * w j + B * Real.log (2*N))
    (gates : ∀ j, j ≤ Nat.clog a N → cost j ≤ (2:ℝ)^(A * (w j + Real.log (2*N)))) :
    ∑ j ∈ Finset.range (Nat.clog a N + 1), cost j ≤
      (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) * ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let L := Nat.clog a N
  let P := (N:ℝ)^Real.logb a 10
  let b := Real.log (2*N)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 ≤ b := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ 2*N by linarith)
  have hP : 1 ≤ P := Real.one_le_rpow hN' (Real.logb_nonneg (by exact_mod_cast ha) (by norm_num))
  have hL := ten_pow_rounds_le ha hN
  change (10:ℝ)^L ≤ 10 * P at hL
  have hmax (j : ℕ) (hj : j ≤ L) : w j + b ≤ (20*B + 1) * (P*b) := by
    have hc := compressedWidth (mul_nonneg hB (hlog.le.trans hb)) width j hj
    have hi : (10:ℝ)^j ≤ 10*P := (pow_le_pow_right₀ (by norm_num) hj).trans hL
    have hh : (10:ℝ)^j * (w 0 + B*b) ≤ (10*P) * (2*B*b) := by
      apply (mul_le_mul_of_nonneg_left (show w 0 + B*b ≤ 2*B*b by linarith [init]) (by positivity)).trans
      exact mul_le_mul_of_nonneg_right hi (mul_nonneg (by positivity) (hlog.le.trans hb))
    change w j + B*b ≤ (10:ℝ)^j * (w 0 + B*b) at hc
    have hPb : b ≤ P*b := le_mul_of_one_le_left (hlog.le.trans hb) hP
    linarith only [hc, hh, hPb, mul_nonneg hB (hlog.le.trans hb)]
  let G := (2:ℝ) ^ (A * ((20*B + 1)*(P*b)))
  have allcost (j : ℕ) (hj : j < L+1) : cost j ≤ G :=
    (gates j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (hmax j (by omega)) hA))
  have hround : (L : ℝ) ≤ 10 / Real.log 2 * (P*b) := by
    have hn : (L:ℝ) ≤ (10:ℝ)^L := by exact_mod_cast (Nat.lt_pow_self (a := 10) (n := L) (by decide)).le
    apply (hn.trans hL).trans
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 10 * P by positivity)
    apply (le_div_iff₀ hlog).mpr at hh
    convert hh using 1
    ring
  calc
    _ ≤ ∑ _j ∈ Finset.range (L+1), G :=
      Finset.sum_le_sum fun j hj => allcost j (Finset.mem_range.mp hj)
    _ = ((L+1 : ℕ) : ℝ) * G := by simp
    _ ≤ (2:ℝ) ^ (L:ℝ) * G := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
      rw [Real.rpow_natCast]
      exact_mod_cast (show L+1 ≤ 2^L from Nat.lt_two_pow_self)
    _ ≤ (2:ℝ) ^ (10 / Real.log 2 * (P*b)) * G := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hround)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
      dsimp only [G]
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      change _ = (10 / Real.log 2 + A * (20*B+1)) * (P*b)
      ring

/-- A one-step table-building bound iterates to the planar network estimate.
`cost n w` is the cost of computing the scalar sum with vertex bound `n` and
width `w`. It may share every intermediate table entry wherever it is used. -/
theorem planar_size_of_compression_step {a N W : ℕ} (ha : 1 < a) (hN : 1 ≤ N) (hW : 0 < W)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (cost : ℕ → ℕ → ℝ)
    (initial : (W : ℝ) ≤ B * Real.log (2*N))
    (base : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(A * (w + Real.log 2)))
    (step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      (w' : ℝ) ≤ 10*w + B * Real.log (2*n) ∧
      cost n w ≤ (2:ℝ)^(A * (w + Real.log (2*n))) + cost (max 1 (n/a)) w') :
    cost N W ≤ (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) *
      ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let n := compressedVertexBound a N
  have hpos (j : ℕ) : 1 ≤ n j := le_max_left _ _
  have hle (j : ℕ) : n j ≤ N := max_le hN (Nat.div_le_self _ _)
  have hlog (j : ℕ) : Real.log (2*n j) ≤ Real.log (2*N) :=
    Real.log_le_log (by positivity [show (0:ℝ) < n j by exact_mod_cast hpos j]) (by
      gcongr
      exact hle j)
  have hlogN : 0 ≤ Real.log (2*N) :=
    Real.log_nonneg (by
      have : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  let Width := {w : ℕ // 0 < w}
  have hs (j : ℕ) (w : Width) : ∃ v : Width, (v.val : ℝ) ≤ 10 * w.val + B * Real.log (2*N) ∧
      cost (n j) w.val ≤ (2:ℝ)^(A * (w.val + Real.log (2*N))) + cost (n (j+1)) v.val := by
    by_cases hj : 1 < n j
    · obtain ⟨v, hvpos, hv, hc⟩ := step (n j) w.val hj w.property
      refine ⟨⟨v, hvpos⟩, hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hlog j) hB) _), hc.trans ?_⟩
      rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j]
      gcongr
      · norm_num
      · exact hle j
    · have heq : n j = 1 := le_antisymm (by omega) (hpos j)
      have heq' : n (j+1) = 1 := by
        rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j, heq, Nat.div_eq_of_lt ha]
        rfl
      refine ⟨w, ?_, ?_⟩
      · nlinarith only [mul_nonneg hB hlogN, Nat.cast_nonneg (α := ℝ) w.val]
      · rw [heq, heq']
        linarith only [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (A * (w.val + Real.log (2*N)))]
  choose next hw hc using hs
  let v (j : ℕ) : Width := Nat.rec (motive := fun _ => Width) ⟨W,hW⟩ next j
  let w (j : ℕ) : ℕ := (v j).val
  let G (j : ℕ) := (2:ℝ)^(A * (w j + Real.log (2*N)))
  have hc' (j : ℕ) : cost (n j) (w j) ≤ G j + cost (n (j+1)) (w (j+1)) := hc j (v j)
  have total (j : ℕ) : cost N W ≤ ∑ i ∈ Finset.range j, G i + cost (n j) (w j) := by
    induction j with
    | zero => simp [n, compressedVertexBound, w, v, max_eq_right hN]
    | succ j ih =>
      have h := hc' j
      rw [Finset.sum_range_succ]
      linarith only [h, ih]
  let L := Nat.clog a N
  have hbase : cost (n L) (w L) ≤ G L := by
    rw [show n L = 1 from compressedVertexBound_clog ha N]
    apply (base _ (v L).property).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hA
    apply add_le_add_right
    apply Real.log_le_log (by norm_num)
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range L, G i + G L := (total L).trans (add_le_add_right hbase _)
    _ = ∑ i ∈ Finset.range (L+1), G i := (Finset.sum_range_succ ..).symm
    _ ≤ _ := iterated_compression_size ha hN A B hA hB (fun j => w j) G initial
      (fun j _ => hw j (v j)) (fun _ _ => le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlaneSizeGap
section
/-!
# The grid size contradiction in the proof that every characteristic is Plane

The grid for a bipartite graph on `n` vertices has one site per row-column
intersection and two ends per line. For a fixed positive border lower-bound
exponent, we choose the subdivision parameter before taking `n` to infinity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

/-- The number of sites of the independent-set grid, in terms of the sizes
of the two vertex classes, obeys the quadratic estimate in the phase proof. -/
theorem bipartite_grid_size_le {u v n : ℕ} (h : u + v = n) :
    ((u * v + 2 * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n := by
  subst n
  push_cast
  nlinarith [sq_nonneg ((u : ℝ) - v)]

/-- The subdivision base can be fixed so the exponent of the quadratic grid
is strictly below the border-size exponent. -/
theorem exists_base_two_logb_ten_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, 2 ≤ a ∧ 2 * Real.logb a 10 < δ := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (2 * Real.log 10 / δ)
  obtain ⟨a, ha, hlarge⟩ := ((eventually_ge_atTop (2 : ℕ)).and hlog).exists
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  refine ⟨a, ha, ?_⟩
  rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ (Real.log_pos ha')]
  simpa only [Function.comp_apply, mul_comm δ] using (div_lt_iff₀ hδ).mp hlarge

/-- On a quadratic-size grid, a fixed power of the number of sites times its
logarithm is eventually smaller than any strictly higher power of `n`. -/
theorem eventually_grid_exponent_lt {N : ℕ → ℕ} {p δ C : ℝ}
    (hp : 0 ≤ p) (hgap : 2 * p < δ) (hC : 0 < C)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n) :
    ∀ᶠ n : ℕ in atTop, C * (N n : ℝ) ^ p * Real.log (2 * N n) < (n : ℝ) ^ δ := by
  have hsmall := ((isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).const_mul_left
    (2 * C)).comp_tendsto tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ‖(n : ℝ) ^ (δ - 2 * p)‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  filter_upwards [hgrid, eventually_ge_atTop 8,
    hsmall.eventuallyLT_norm_of_eventually_pos hpos] with n hn h8 hlog
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast h8
  have hnpos : (0 : ℝ) < n := by linarith
  have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn.1
  have hN2 : 2 * (N n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [hn.2, mul_nonneg hnpos.le (sub_nonneg.mpr hn8)]
  have hN : (N n : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  have hNpow : (N n : ℝ) ^ p ≤ (n : ℝ) ^ (2 * p) := by
    convert Real.rpow_le_rpow hNpos.le hN hp using 1
    exact Real.rpow_natCast_mul hnpos.le 2 p
  have hNlog : Real.log (2 * (N n : ℝ)) ≤ 2 * Real.log n := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hNpos) hN2
  have hnlog := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
  change ‖2 * C * Real.log n‖ < ‖(n : ℝ) ^ (δ - 2 * p)‖ at hlog
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hlog
  calc
    C * (N n : ℝ) ^ p * Real.log (2 * N n)
        ≤ C * (N n : ℝ) ^ p * (2 * Real.log n) := by gcongr
    _ ≤ C * (n : ℝ) ^ (2 * p) * (2 * Real.log n) := by gcongr
    _ = (n : ℝ) ^ (2 * p) * (2 * C * Real.log n) := by ring
    _ < (n : ℝ) ^ (2 * p) * (n : ℝ) ^ (δ - 2 * p) :=
      mul_lt_mul_of_pos_left hlog (Real.rpow_pos_of_pos hnpos _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hnpos]; congr 1; ring

/-- No exact and degree-`n` border circuit sizes can satisfy both the
compression estimate for every fixed base and the Tree lower bound on the
same graph family. The constants and eventual thresholds may depend on the
base. -/
theorem grid_circuit_size_bounds_incompatible (N exactSize borderSize : ℕ → ℕ)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n)
    (hborder : ∀ᶠ n : ℕ in atTop, borderSize n ≤ exactSize n)
    (hupper : ∀ a : ℕ, 2 ≤ a → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (exactSize n : ℝ) ≤ (2 : ℝ) ^ (C * (N n : ℝ) ^ Real.logb a 10 * Real.log (2 * N n)))
    {δ : ℝ} (hδ : 0 < δ)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ (borderSize n : ℝ)) :
    False := by
  obtain ⟨a, ha, hgap⟩ := exists_base_two_logb_ten_lt hδ
  obtain ⟨C, hC, hsize⟩ := hupper a ha
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  have hne := eventually_grid_exponent_lt (Real.logb_nonneg ha' (by norm_num)) hgap hC hgrid
  obtain ⟨n, hn, hl, hb, hu⟩ := (hne.and (hlower.and (hborder.and hsize))).exists
  have hbe : (borderSize n : ℝ) ≤ (exactSize n : ℝ) := by exact_mod_cast hb
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hn).not_ge
    (hl.trans (hbe.trans hu))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGrid.IndependentSetGrid
section
/-! # The bit-wire grid for a bipartite independent-set polynomial

Each crossing propagates both line bits and, at an edge, forbids the occupied
pair. Summing the network over every wire segment gives the weighted
independent-set enumerator over any commutative semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGrid

open scoped BigOperators Classical

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- One occupation bit for each of the two vertex classes. -/
abbrev Bits (m n : ℕ) := (Fin m → Bool) × (Fin n → Bool)

/-- Horizontal and vertical segment labels. Each line has one more segment than crossings. -/
abbrev Wires (m n : ℕ) :=
  (Fin m → Fin (n + 1) → Bool) × (Fin n → Fin (m + 1) → Bool)

/-- The selected vertices contain no edge. -/
def Independent (E : Fin m → Fin n → Prop) (b : Bits m n) : Prop :=
  ∀ i j, E i j → b.1 i = true → b.2 j ≠ true

/-- The local table in left, top, right, bottom order. -/
def crossing (edge : Prop) (l t r b : Bool) : R :=
  if l = r ∧ t = b ∧ (edge → l = true → t ≠ true) then 1 else 0

/-- Contraction with arbitrary unary tables at both ends of every line. -/
def contraction (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) : R :=
  ∑ w : Wires m n,
    ((∏ i, left i (w.1 i 0) * right i (w.1 i (Fin.last n))) *
      ∏ j, top j (w.2 j 0) * bottom j (w.2 j (Fin.last m))) *
    ∏ p : Fin m × Fin n, crossing (E p.1 p.2)
      (w.1 p.1 p.2.castSucc) (w.2 p.2 p.1.castSucc) (w.1 p.1 p.2.succ) (w.2 p.2 p.1.succ)

/-- The independent-set generating sum with a unary weight at each vertex. -/
def generatingSum (E : Fin m → Fin n → Prop)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) : R :=
  ∑ b : Bits m n, if Independent E b then
    (∏ i, row i (b.1 i)) * ∏ j, col j (b.2 j) else 0

private def fill (b : Bits m n) : Wires m n := (fun i _ => b.1 i, fun j _ => b.2 j)

private def entrance (w : Wires m n) : Bits m n := (fun i => w.1 i 0, fun j => w.2 j 0)

private theorem constant_of_adjacent {k : ℕ} (x : Fin (k + 1) → Bool)
    (h : ∀ t : Fin k, x t.castSucc = x t.succ) (t : Fin (k + 1)) : x 0 = x t :=
  Fin.inductionOn t rfl fun j ih => ih.trans (h j)

/-- Contracting the crossings enforces a single bit on each row and column.
The two endpoint weights multiply on each occupied or unoccupied line. -/
theorem contraction_eq_generatingSum (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) :
    contraction E left right top bottom =
      generatingSum E (fun i b => left i b * right i b) (fun j b => top j b * bottom j b) := by
  classical
  unfold contraction generatingSum
  symm
  apply Fintype.sum_of_injective fill
  · exact Function.LeftInverse.injective (g := entrance) (fun _ => rfl)
  · intro w hw
    have hbad : ¬(∀ (i : Fin m) (j : Fin n),
        w.1 i j.castSucc = w.1 i j.succ ∧ w.2 j i.castSucc = w.2 j i.succ ∧
        (E i j → w.1 i j.castSucc = true → w.2 j i.castSucc ≠ true)) := by
      intro h
      apply hw
      refine ⟨entrance w, Prod.ext ?_ ?_⟩
      · funext i j
        exact constant_of_adjacent (w.1 i) (fun t => (h i t).1) j
      · funext j i
        exact constant_of_adjacent (w.2 j) (fun t => (h t j).2.1) i
    simp only [crossing, Fintype.prod_boole, Prod.forall, hbad, ite_false, mul_zero]
  · intro b
    simp only [crossing, fill, eq_self, true_and, Fintype.prod_boole, Prod.forall]
    unfold Independent
    split_ifs <;> simp

/-- The homogeneous bipartite independent-set polynomial has two variable weights
per graph vertex. -/
def polynomial (E : Fin m → Fin n → Prop) : MvPolynomial ((Fin m ⊕ Fin n) × Bool) R :=
  generatingSum E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b))

/-- With variable entrance tables and all-one exits the grid computes the paper's
polynomial over every coefficient semiring. -/
theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    contraction E (fun i b => MvPolynomial.X (Sum.inl i, b)) (fun _ _ => 1)
      (fun j b => MvPolynomial.X (Sum.inr j, b)) (fun _ _ => 1) =
      polynomial (R := R) E := by
  simp only [contraction_eq_generatingSum, mul_one, polynomial]

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end
