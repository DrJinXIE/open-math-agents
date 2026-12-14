-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.Circuits
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- SOURCE OAI.Computability.VPVNP.ProjectionDegree
section
/-! # Total degree under variable-or-scalar projections -/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- A p-projection preserves the total-degree upper bound, even when it identifies
variables or specializes them to arbitrary constants. -/
theorem Projection.totalDegree_hom_le {R σ τ : Type*} [CommSemiring R]
    (φ : Projection R σ τ) (p : MvPolynomial σ R) : (φ.hom p).totalDegree ≤ p.totalDegree := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (φ.hom p) 0, totalDegree_zero]
    exact Nat.zero_le _
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [Projection.hom, eval₂Hom_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support _).trans (le_trans ?_ (le_totalDegree hm))
  apply Finset.sum_le_sum
  intro i hi
  cases hφ : φ i with
  | inl j => simp [hφ]
  | inr r =>
    simp only [hφ, Sum.elim_inr]
    change (C r ^ m i : MvPolynomial τ R).totalDegree ≤ m i
    rw [← map_pow, totalDegree_C]
    exact Nat.zero_le _

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentPadding
section
/-!
# Diagonal padding for the permanent

Section 15.1 of *VP and VNP differ over every field* pads a matrix of
indeterminates by adjoining one diagonal entry equal to one and setting all
other entries in its new row and column to zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Equiv MvPolynomial

/-- The permanent of the generic `m` by `m` matrix. -/
noncomputable def permanentPolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  Matrix.permanent (Matrix.of fun i j => X (i, j))

/-- The row-first formula used in the paper. -/
theorem permanentPolynomial_eq_sum (R : Type*) [CommSemiring R] (m : ℕ) :
    permanentPolynomial R m = ∑ π : Perm (Fin m), ∏ i, X (i, π i) := by
  exact (Matrix.permanent_transpose (Matrix.of fun i j : Fin m => X (R := R) (i, j))).symm

/-- Vertex zero is the new vertex, and `Fin.succ` embeds the old indices. -/
def permanentPadding (R : Type*) [CommRing R] (m : ℕ) :
    Projection R (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m) := fun (i, j) =>
  Fin.cases (Fin.cases (.inr 1) (fun _ => .inr 0) j)
    (fun i => Fin.cases (.inr 0) (fun j => .inl (i, j)) j) i

/-- Exactly the permutations fixing the new index survive diagonal padding. -/
theorem permanentPadding_polynomial (R : Type*) [CommRing R] (m : ℕ) :
    (permanentPadding R m).hom (permanentPolynomial R (m + 1)) = permanentPolynomial R m := by
  classical
  rw [permanentPolynomial_eq_sum, permanentPolynomial_eq_sum, map_sum,
    Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Equiv.toEmbedding_apply, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Projection.hom, permanentPadding]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentCoefficient
section
/-!
# The permanent as a squarefree column coefficient

In a product of row forms, a summand chooses one column in each row. It contributes
to the monomial using every column once precisely when the choices form a permutation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

/-- One occurrence of each column. -/
noncomputable def fullDegree (V : Type*) [Fintype V] : V →₀ ℕ :=
  ∑ j : V, Finsupp.single j 1

@[simp] theorem fullDegree_apply (j : V) : fullDegree V j = 1 := by
  simp [fullDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem degrees_eq_full_iff (f : V → V) :
    (∑ i, Finsupp.single (f i) 1) = fullDegree V ↔ Function.Bijective f := by
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro j
    by_contra! hmiss
    have hj := DFunLike.congr_fun h j
    simp [Finsupp.finsetSum_apply, hmiss] at hj
  · intro hf
    exact (Equiv.ofBijective f hf).sum_comp (fun j => Finsupp.single j 1)

omit [Fintype V] [DecidableEq V] in
theorem prod_monomials {I : Type*} (s : Finset I) (d : I → V →₀ ℕ) (a : I → R) :
    (∏ i ∈ s, monomial (d i) (a i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The product of the row forms over an arbitrary finite index type. -/
noncomputable def rowProduct (M : Matrix V V R) : MvPolynomial V R :=
  ∏ i, ∑ j, C (M i j) * X j

theorem coeff_rowProduct (M : Matrix V V R) : (rowProduct M).coeff (fullDegree V) = M.permanent := by
  classical
  simp only [rowProduct, Fintype.prod_sum, C_mul_X_eq_monomial, prod_monomials, coeff_sum,
    coeff_monomial, degrees_eq_full_iff]
  rw [← Finset.sum_filter]
  have hsub := Finset.sum_subtype (p := Function.Bijective (α := V) (β := V))
    (F := inferInstance)
    (Finset.univ.filter Function.Bijective) (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
    (fun f : V → V => ∏ i, M i (f i))
  rw [hsub]
  calc
    _ = ∑ e : Equiv.Perm V, ∏ i, M i (e i) :=
      Equiv.bijectiveEquiv.sum_comp (fun e : Equiv.Perm V => ∏ i, M i (e i))
    _ = M.permanent := Matrix.permanent_transpose M

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentRings
section
/-!
# Variable rings in the permanent reduction

Each row of a variable ring chooses its own column or the next column cyclically.
Covering all columns exactly once forces a common choice throughout each ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open scoped BigOperators

/-- One ring of length `m + 2` for each of the `k` variables. -/
abbrev RingRow (k m : ℕ) := Fin k × Fin (m + 2)

variable {k m : ℕ}

/-- The false edge stays in the column of its row. The true edge advances cyclically. -/
def ringTarget (u : RingRow k m) (b : Bool) : RingRow k m :=
  (u.1, if b then u.2 + 1 else u.2)

/-- Two consecutive rows of a permutation must make the same choice. -/
private theorem ringChoice_step (b : RingRow k m → Bool)
    (hb : Function.Bijective fun u => ringTarget u (b u))
    (v : Fin k) (j : Fin (m + 1)) :
    b (v, j.succ) = b (v, j.castSucc) := by
  cases hj : b (v, j.castSucc) <;> cases hs : b (v, j.succ)
  · rfl
  · obtain ⟨⟨v', i⟩, hi⟩ := hb.2 (v, j.succ)
    have hv : v' = v := congrArg Prod.fst hi
    subst v'
    have hc := congrArg Prod.snd hi
    cases h : b (v, i) with
    | false =>
      have e : i = j.succ := by simpa [ringTarget, h] using hc
      rw [e, hs] at h
      contradiction
    | true =>
      have e : i + 1 = j.castSucc + 1 := by simpa [ringTarget, h, Fin.coeSucc_eq_succ] using hc
      rw [add_right_cancel e, hj] at h
      contradiction
  · have e := hb.1 (a₁ := (v, j.castSucc)) (a₂ := (v, j.succ))
        (by simp [ringTarget, hj, hs, Fin.coeSucc_eq_succ])
    exact (Fin.castSucc_lt_succ.ne (congrArg Prod.snd e)).elim
  · rfl

/-- The destinations permute all ring positions exactly when each variable chooses
one of its two orientations consistently. -/
theorem ringTarget_bijective_iff (b : RingRow k m → Bool) :
    (Function.Bijective fun u => ringTarget u (b u)) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  constructor
  · intro hb v j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (ringChoice_step b hb v j).trans ih
  · intro h
    constructor
    · rintro ⟨v, i⟩ ⟨w, j⟩ he
      have hw : v = w := congrArg Prod.fst he
      subst w
      have hc := congrArg Prod.snd he
      cases hv : b (v, 0) <;> simpa [ringTarget, h v i, h v j, hv] using hc
    · rintro ⟨v, i⟩
      cases hv : b (v, 0) with
      | false => exact ⟨(v, i), by simp [ringTarget, h v i, hv]⟩
      | true => exact ⟨(v, i - 1), by simp [ringTarget, h v (i - 1), hv]⟩

/-- The full column monomial selects precisely the consistent ring choices. -/
theorem ringDegrees_eq_full_iff (b : RingRow k m → Bool) :
    (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  rw [degrees_eq_full_iff, ringTarget_bijective_iff]

/-- Reading the orientation at position zero identifies consistent choices with
Boolean assignments to the variables. -/
def ringChoicesEquiv (k m : ℕ) :
    {b : RingRow k m → Bool // ∀ v j, b (v, j) = b (v, 0)} ≃ (Fin k → Bool) where
  toFun b v := b.1 (v, 0)
  invFun x := ⟨fun u => x u.1, fun _ _ => rfl⟩
  left_inv b := Subtype.ext (funext fun u => (b.2 u.1 u.2).symm)
  right_inv _ := rfl

open scoped Classical in
/-- After imposing the full ring-column degree, the sum over row choices counts
each Boolean assignment once, with its original weight. -/
theorem sum_ring_choices {A : Type*} [AddCommMonoid A] (weight : (RingRow k m → Bool) → A) :
    (∑ b, if (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m)
      then weight b else 0) = ∑ x : Fin k → Bool, weight (fun u => x u.1) := by
  simp_rw [ringDegrees_eq_full_iff]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun b : RingRow k m → Bool =>
    ∀ v j, b (v, j) = b (v, 0)) _ (by simp)]
  exact (ringChoicesEquiv k m).symm.sum_comp (fun b => weight b.val) |>.symm

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentEquality
section
/-!
# An equality gadget for the permanent

The three internal rows have column weights `(-b,-b,b)`, `(-1,-1,1)`,
and `(1,1,1)`. The first two rows can also exit with weights `A` and `B`.
Taking the coefficient that fills every internal column exactly once
cancels the choices that use only one incoming port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Product of the three internal row forms, including the two possible exits. -/
noncomputable def equalityRows (b A B : R) : MvPolynomial (Fin 3) R :=
  (-C b * X 0 - C b * X 1 + C b * X 2 + C A) *
    (-X 0 - X 1 + X 2 + C B) * (X 0 + X 1 + X 2)

/-- Weights of the internal directed edges, in port order. -/
def equalityMatrix (b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![-b, -b, b; -1, -1, 1; 1, 1, 1]

/-- Each row chooses an internal column or exits the gadget. -/
theorem equalityRows_eq_prod (b A B : R) :
    equalityRows b A B = ∏ i : Fin 3,
      ((∑ j : Fin 3, C (equalityMatrix b i j) * X j) + C (![A, B, 0] i)) := by
  rw [Fin.prod_univ_three]
  simp [equalityRows, equalityMatrix, Fin.sum_univ_three, sub_eq_add_neg]

private theorem eq_fullDegree_three (d : Fin 3 →₀ ℕ) :
    d = fullDegree (Fin 3) ↔ d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₀, h₁, h₂⟩
    ext j
    fin_cases j <;> simpa

/-- When neither port enters, the internal cycle covers have total weight
one. When both enter, the two exits contribute `A * B`. -/
theorem coeff_equalityRows (b A B : R) (hb : -2 * b = 1) (i₀ i₁ : Bool) :
    ((if i₀ then X 0 else 1) * (if i₁ then X 1 else 1) *
      equalityRows b A B).coeff (fullDegree (Fin 3)) =
      if i₀ then (if i₁ then A * B else 0) else (if i₁ then 0 else 1) := by
  cases i₀ <;> cases i₁ <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one] <;>
    simp only [equalityRows, X, C_apply, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
      monomial_mul_monomial, AddMonoidAlgebra.coeff_add, coeff_neg, coeff_monomial, eq_fullDegree_three,
      Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply] <;>
    simp (config := { decide := true })
  · calc
      _ = -2 * b := by ring
      _ = 1 := hb
  all_goals ring

/-- In a field of characteristic different from two, the required weight
`b = −1/2` remains normalized after applying any coefficient homomorphism. -/
theorem map_neg_half_normalized {F : Type*} [Field F] (q : ℕ) [CharP F q]
    (hq : q ≠ 2) (φ : F →+* R) : -2 * φ (-(2 : F)⁻¹) = 1 := by
  have h₂ : (2 : F) ≠ 0 := Ring.two_ne_zero (by simpa [ringChar.eq F q] using hq)
  have h : -(2 : F) * (-(2 : F)⁻¹) = 1 := by simp [h₂]
  simpa [map_ofNat] using congrArg φ h

end PermanentReduction

end VPVNP
end Computability
end OAI
end
