-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0070x4
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas

-- SOURCE OAI.Computability.BorderVNP.Model
section
/-!
# Degree-component border circuits

Section 2.1 takes the Zariski closure over the algebraic closure of the scalar field.
The coordinates of the ambient affine space record only the prescribed degree. Circuit
outputs before this projection may have arbitrary degree. The circuit size counts binary
gates and permits the use of any earlier gate as an operand.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The exponent vectors indexing the coefficient space of a degree-`d` form. -/
def DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

instance {σ : Type*} [Finite σ] (d : ℕ) : Finite (DegreeMonomial σ d) :=
  Finsupp.finite_of_degree_eq d

/-- Projection from arbitrary formal polynomials to their degree-`d` coefficient vectors. -/
def coeffVector {σ K : Type*} [CommSemiring K] (d : ℕ) (p : MvPolynomial σ K) :
    DegreeMonomial σ d → K := fun i => p.coeff i.val

/-- Taking the homogeneous component first gives the same coefficient vector. -/
theorem coeffVector_homogeneousComponent {σ K : Type*} [CommSemiring K] (d : ℕ)
    (p : MvPolynomial σ K) : coeffVector d (homogeneousComponent d p) = coeffVector d p := by
  funext i
  simp only [coeffVector, coeff_homogeneousComponent, i.property, ite_true]

/-- Scalar extension on coefficient vectors is pointwise. -/
theorem coeffVector_map {σ K E : Type*} [CommSemiring K] [CommSemiring E] (d : ℕ)
    (h : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map h p) = h ∘ coeffVector d p := by
  funext i
  exact coeff_map h _ _

/-- The affine Zariski closure, expressed as the common zero locus of all equations of a set. -/
def imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ q : MvPolynomial ι K, (∀ y ∈ S, eval y q = 0) → eval x q = 0}

/-- Agreement with the affine zero locus of the vanishing ideal. -/
theorem imageClosure_eq_zeroLocus {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure S = zeroLocus K (vanishingIdeal K S) := rfl

/-- The set being approximated lies in its closure. -/
theorem subset_imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : S ⊆ imageClosure S :=
  fun _ hx _ hq => hq _ hx

/-- Enlarging the set of attainable outputs enlarges its closure. -/
theorem imageClosure_mono {ι K : Type*} [Field K] {S T : Set (ι → K)} (h : S ⊆ T) :
    imageClosure S ⊆ imageClosure T :=
  fun _ hx q hq => hx q fun y hy => hq y (h hy)

/-- Taking the closure twice has the same equations as taking it once. -/
theorem imageClosure_idem {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure (imageClosure S) = imageClosure S :=
  Set.Subset.antisymm (fun _ hx q hq => hx q fun _ hy => hy q hq) (subset_imageClosure _)

/-- Polynomial maps send a point of a closure into the closure of the image. -/
theorem imageClosure_polynomial {ι κ K : Type*} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ imageClosure S) (f : κ → MvPolynomial ι K) :
    (fun i => eval x (f i)) ∈ imageClosure ((fun y i => eval y (f i)) '' S) := by
  intro q hq
  have pullback (y : ι → K) : eval y (eval₂ C f q) = eval (fun i => eval y (f i)) q := by
    rw [eval_eval₂]
    have h : (eval y).comp C = RingHom.id K := by ext; simp
    rw [h, eval₂_id]
  rw [← pullback]
  exact hx _ fun y hy => (pullback y).trans (hq _ ⟨y, hy, rfl⟩)

/-- The set of degree-`d` vectors attained by circuits over `K` using at most `s` gates. -/
def circuitImage (K σ : Type*) [Field K] (d s : ℕ) : Set (DegreeMonomial σ d → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coeffVector d c.polynomial = v}

/-- Approximation in a given ambient field. For geometric border size the ambient field is
the algebraic closure of the original scalar field. -/
def geometricApprox {σ K : Type*} [Field K] (d s : ℕ) (p : MvPolynomial σ K) : Prop :=
  coeffVector d p ∈ imageClosure (circuitImage K σ d s)

/-- Section 2.1's approximation predicate over `F`. Both circuit labels and closure equations
are taken over `AlgebraicClosure F`. -/
def BorderApprox {σ F : Type*} [Field F] (d s : ℕ) (p : MvPolynomial σ F) : Prop :=
  geometricApprox d s (map (algebraMap F (AlgebraicClosure F)) p)

/-- More available gates preserve an approximation. -/
theorem geometricApprox_mono {σ K : Type*} [Field K] {d s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (hst : s ≤ t) : geometricApprox d t p := by
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans hst, c, hc⟩

/-- An exact formal output belongs to the geometric image at its circuit size. -/
theorem geometricApprox_circuitSize {σ K : Type*} [Field K] (d : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d (VPVNP.circuitSize p) p := by
  obtain ⟨c, hc⟩ := VPVNP.circuitSize_spec p
  exact subset_imageClosure _ ⟨_, le_rfl, c, congrArg (coeffVector d) hc⟩

/-- An exact circuit over the original field gives a geometric approximation at the same size. -/
theorem borderApprox_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (VPVNP.circuitSize p) p :=
  geometricApprox_mono (geometricApprox_circuitSize d _)
    (VPVNP.circuitSize_map_le (algebraMap F (AlgebraicClosure F)) p)

/-- The least gate count in the projected image closure of §2.1. For homogeneous inputs of
degree `d` this is the manuscript's degree-component border size. -/
noncomputable def borderSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, BorderApprox d s p from ⟨_, borderApprox_circuitSize d p⟩)

/-- A gate bound on the minimum is equivalent to the full image-closure condition. -/
theorem borderSize_le_iff {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

/-- The minimum is attained as a closure condition. -/
theorem borderSize_spec {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (borderSize d p) p := borderSize_le_iff.mp le_rfl

/-- Degree-component border size is bounded above by exact circuit size. -/
theorem borderSize_le_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ VPVNP.circuitSize p :=
  borderSize_le_iff.mpr (borderApprox_circuitSize d p)

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ModelExtension
section
/-!
# Extending the scalar field of an image closure

Section 2.1 uses equations with coefficients in the chosen ambient field. At points
whose coordinates belong to the base field, each linear functional on the extension
transforms an extension-field equation into a base-field polynomial equation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Taking a linear functional of a polynomial value at ground-field coordinates
is the same as applying the functional to each coefficient before evaluation. -/
private theorem eval_coefficientFunctional (f : E →ₗ[K] K) (p : MvPolynomial ι E)
    (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

/-- A ground-field point in the polynomial-vanishing closure of a set stays
in the closure after scalar extension. -/
theorem map_mem_imageClosure {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional]
  apply hx
  intro y hy
  rw [eval_coefficientFunctional, hp _ (hST y hy), map_zero]

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ModelSpecializationMap
section
/-!
# Linear operations on degree components

A fixed linear operation on formal polynomials induces a polynomial map on the coefficient
space of forms of a given degree. This lets us pass from a construction on actual circuits
to a statement on their image closures, in the order required in §2.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K σ τ : Type*} [Field K] [Finite σ]

/-- Expand the exact homogeneous component in the basis of degree-`d` monomials. -/
theorem homogeneousComponent_eq_sum_basis (d : ℕ) (p : MvPolynomial σ K) :
    let _ := Fintype.ofFinite (DegreeMonomial σ d)
    homogeneousComponent d p =
      ∑ i : DegreeMonomial σ d, coeffVector d p i • monomial i.val (1 : K) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases hm : m.degree = d
  · simp only [hm, ite_true]
    symm
    trans (coeffVector d p (⟨m, hm⟩ : DegreeMonomial σ d) • monomial m (1 : K)).coeff m
    · apply Finset.sum_eq_single (⟨m, hm⟩ : DegreeMonomial σ d)
      · intro i _ h
        have hi : i.val ≠ m := fun e => h (Subtype.ext e)
        simp [smul_monomial, coeff_monomial, hi]
      · exact fun h => (h (@Finset.mem_univ (DegreeMonomial σ d) (Fintype.ofFinite _) ⟨m, hm⟩)).elim
    · simp [coeffVector, smul_monomial, coeff_monomial]
  · simp only [hm, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ m := fun e => hm (e ▸ i.property)
    simp [smul_monomial, coeff_monomial, hi]

/-- Polynomial giving a target coefficient after a fixed linear operation on homogeneous
degree-`d` inputs. -/
noncomputable def componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (j : DegreeMonomial τ e) : MvPolynomial (DegreeMonomial σ d) K := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  exact ∑ i : DegreeMonomial σ d, X i * C ((f (monomial i.val 1)).coeff j.val)

/-- Evaluating the coordinate polynomials applies the linear operation to the extracted form. -/
theorem eval_componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    (fun j => eval (coeffVector d p) (componentCoordinate d e f j)) =
      coeffVector e (f (homogeneousComponent d p)) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  funext j
  rw [homogeneousComponent_eq_sum_basis]
  simp [coeffVector, componentCoordinate, map_sum]

/-- To transport an approximation, it suffices to implement the linear operation on actual
degree-`d` circuit outputs and realize their target coefficients with the new gate budget. -/
theorem geometricApprox_componentMap {d e s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (hf : ∀ m ≤ s, ∀ c : VPVNP.Circuit K σ m,
      coeffVector e (f (homogeneousComponent d c.polynomial)) ∈ circuitImage K τ e t) :
    geometricApprox e t (f (homogeneousComponent d p)) := by
  unfold geometricApprox
  rw [← eval_componentCoordinate]
  refine imageClosure_mono ?_ (imageClosure_polynomial h (componentCoordinate d e f))
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  change (fun j => eval (coeffVector d c.polynomial) (componentCoordinate d e f j)) ∈ _
  rw [eval_componentCoordinate]
  exact hf m hm c

end BorderVNP
end Computability
end OAI
end
