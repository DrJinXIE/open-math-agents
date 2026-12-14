-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0099x5
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Sign

-- SOURCE OAI.Computability.BorderVNP.BranchCurvePlace
section
/-!
# Simultaneous specialization of all output coefficients

For a polynomial table over an infinite field, membership in its affine image
closure is equivalent to simultaneous specialization in one valuation ring of
the field of rational functions in the parameters. The valuation is allowed to
have arbitrary rank. Section 9.2 additionally needs a one-dimensional branch
of bounded degree for the residue algorithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A point satisfying all relations on a subring of a field has a valuation
ring in that field taking its vanishing ideal into the maximal ideal. -/
theorem valuationRing_of_kernel_le {R K L : Type*} [CommRing R] [Field K] [Field L]
    (f : R →+* L) (g : R →+* K) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ V : ValuationSubring L, f.range ≤ V.toSubring ∧
      ∀ r : R, g r = 0 → f r ∈ V.nonunits := by
  let specialization : f.range →+* K :=
    (Ideal.Quotient.lift (RingHom.ker f) g (fun r hr => h hr)).comp
      f.quotientKerEquivRange.symm.toRingHom
  have apply_specialization (r : R) : specialization (f.rangeRestrict r) = g r := by
    change (Ideal.Quotient.lift (RingHom.ker f) g (fun _ hr => h hr))
      (f.quotientKerEquivRange.symm (f.rangeRestrict r)) = g r
    have he : f.quotientKerEquivRange (Ideal.Quotient.mk (RingHom.ker f) r) = f.rangeRestrict r :=
      rfl
    rw [← he, RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker specialization) (RingHom.ker_ne_top specialization)
  refine ⟨V, hV, fun r hr => hm ⟨f.rangeRestrict r, ?_, rfl⟩⟩
  exact (apply_specialization r).trans hr

/-- Generic parameters in their rational function field. -/
abbrev ParameterField (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- Inclusion of the polynomial table entries into the parameter field. -/
noncomputable def genericTable {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K) :
    MvPolynomial ι K →+* ParameterField σ K :=
  (algebraMap _ _).comp (eval₂Hom C Y)

private theorem eval_table {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (a : σ → K) (q : MvPolynomial ι K) :
    eval a (eval₂Hom C Y q) = eval (fun i => eval a (Y i)) q := by
  change eval a (eval₂ C Y q) = _
  rw [eval_eval₂]
  have h : (eval a).comp C = RingHom.id K := by ext; simp
  rw [h, eval₂_id]

/-- The valuative characterization of polynomial image closure. All polynomials
in the outputs are regular at the same place, with the residue given by their
evaluation at the prescribed coefficient vector. -/
theorem mem_imageClosure_iff_valuation {σ ι K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (c : ι → K) :
    c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i))) ↔
      ∃ V : ValuationSubring (ParameterField σ K), (genericTable Y).range ≤ V.toSubring ∧
        ∀ q : MvPolynomial ι K,
          genericTable Y q - genericTable Y (C (eval c q)) ∈ V.nonunits := by
  let inc := algebraMap (MvPolynomial σ K) (ParameterField σ K)
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  constructor
  · intro hc
    have hker : RingHom.ker (genericTable Y) ≤ RingHom.ker (eval c) := by
      intro q hq
      change eval c q = 0
      apply hc q
      rintro _ ⟨a, rfl⟩
      rw [← eval_table]
      change inc (eval₂Hom C Y q) = 0 at hq
      have h : eval₂Hom C Y q = 0 := hi (hq.trans (map_zero inc).symm)
      rw [h, map_zero]
    obtain ⟨V, hV, hres⟩ := valuationRing_of_kernel_le (genericTable Y) (eval c) hker
    refine ⟨V, hV, fun q => ?_⟩
    rw [← map_sub]
    exact hres (q - C (eval c q)) (by simp)
  · rintro ⟨V, _, hres⟩ q hq
    have hz : eval₂Hom C Y q = 0 := MvPolynomial.funext fun a => by
      rw [map_zero, eval_table]
      exact hq _ ⟨a, rfl⟩
    by_contra h
    let u := C (eval c q)⁻¹ * q
    have hu : eval c u = 1 := by simp [u, h]
    have hgu : genericTable Y u = 0 := by
      change inc (eval₂Hom C Y (C (eval c q)⁻¹ * q)) = 0
      rw [map_mul, hz, mul_zero, map_zero]
    have hm := hres u
    rw [hu, map_one, hgu, zero_sub] at hm
    have h1 : (1 : ParameterField σ K) ∈ V.nonunits := by simpa using V.nonunits.neg_mem hm
    simp [ValuationSubring.mem_nonunits_iff] at h1

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingClosure
section
/-!
# Simultaneous border approximations in a crossing

In §4.4 each first side has its own set of attainable splits. Fixing all other
tables specializes a polynomial equation to a polynomial in one side. Successively
using the closures for these independent inputs therefore gives a point in the
closure of the joint attainable sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {I K : Type*} {κ : I → Type*} [Field K]

/-- A product of independently attainable table sets, with all entries regarded as one
affine coordinate vector. -/
def jointTables (S : ∀ i, Set (κ i → K)) : Set ((i : I) × κ i → K) :=
  {a | ∀ i, (fun j => a ⟨i, j⟩) ∈ S i}

/-- Specializing all but one table preserves polynomiality in the remaining entries. -/
private theorem polynomial_slice [DecidableEq I] (q : MvPolynomial ((i : I) × κ i) K)
    (y : ∀ i, κ i → K) (i : I) :
    ∃ r : MvPolynomial (κ i) K, ∀ z : κ i → K,
      eval z r = eval (Sigma.uncurry (Function.update y i z)) q := by
  let block : ∀ j, κ j → MvPolynomial (κ i) K :=
    Function.update (fun j k => C (y j k)) i X
  refine ⟨eval₂ C (Sigma.uncurry block) q, fun z => ?_⟩
  rw [← eval_assoc]
  apply congrArg (fun v => eval v q)
  funext ⟨j, k⟩
  by_cases hj : j = i
  · subst j
    simp [block, Sigma.uncurry]
  · simp [block, Sigma.uncurry, hj]

variable [Fintype I]

/-- For a finite collection of independent inputs, closing each set of tables separately
gives exactly the Zariski closure of the jointly attainable table vectors. -/
theorem imageClosure_jointTables (S : ∀ i, Set (κ i → K)) :
    imageClosure (jointTables S) = jointTables (fun i => imageClosure (S i)) := by
  classical
  ext a
  constructor
  · intro ha i
    have h := imageClosure_polynomial ha (fun k : κ i => X (R := K) ⟨i, k⟩)
    simp only [eval_X] at h
    apply imageClosure_mono _ h
    rintro _ ⟨y, hy, rfl⟩
    exact hy i
  · intro ha q hq
    have aux (s : Finset I) (y : ∀ i, κ i → K) (hc : ∀ i ∈ s, y i ∈ imageClosure (S i))
        (he : ∀ i ∉ s, y i ∈ S i) : eval (Sigma.uncurry y) q = 0 := by
      induction s using Finset.induction_on generalizing y with
      | empty => exact hq _ (fun i => he i (Finset.notMem_empty i))
      | @insert i s hi ih =>
        obtain ⟨r, hr⟩ := polynomial_slice q y i
        have hzero := hc i (Finset.mem_insert_self ..) r (fun z hz => by
          rw [hr]
          apply ih
          · intro j hj
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            simpa only [Function.update_of_ne hji] using hc j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa only [Function.update_self] using hz
            · simpa only [Function.update_of_ne hji] using he j (by simp [hji, hj]))
        simpa only [hr, Function.update_eq_self] using hzero
    exact aux Finset.univ (fun i j => a ⟨i, j⟩) (fun i _ => ha i) (by simp)

/-- A polynomial contraction of independently approximated sides lies in the closure of
the contractions obtained by choosing actual parameters on every side. -/
theorem imageClosure_joint_contraction {O : Type*} {P : I → Type*}
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (Q : O → MvPolynomial ((i : I) × κ i) K) :
    (fun o => eval (Sigma.uncurry a) (Q o)) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => eval (Sigma.uncurry fun i => side i (p i)) (Q o)) := by
  have h : Sigma.uncurry a ∈ imageClosure (jointTables (fun i => Set.range (side i))) := by
    rw [imageClosure_jointTables]
    exact ha
  apply imageClosure_mono _ (imageClosure_polynomial h Q)
  rintro _ ⟨y, hy, rfl⟩
  choose p hp using hy
  refine ⟨p, ?_⟩
  have he : (Sigma.uncurry fun i => side i (p i)) = y := by
    funext ⟨i, j⟩
    exact congrFun (hp i) j
  exact congrArg (fun z o => eval z (Q o)) he

/-- Contract each approximated first-side table against a fixed opposite-side table and sum
over orientations. This is the linear contraction used in the last paragraph of §4.4. -/
theorem imageClosure_sum_contractions {O : Type*} {P : I → Type*} [∀ i, Fintype (κ i)]
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (weights : ∀ i, O → κ i → K) :
    (fun o => ∑ i, ∑ j, weights i o j * a i j) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => ∑ i, ∑ j, weights i o j * side i (p i) j) := by
  let Q (o : O) : MvPolynomial ((i : I) × κ i) K :=
    ∑ i, ∑ j, C (weights i o j) * X ⟨i, j⟩
  have eqv (v : ∀ i, κ i → K) (o : O) :
      eval (Sigma.uncurry v) (Q o) = ∑ i, ∑ j, weights i o j * v i j := by
    simp only [Q, map_sum, map_mul, eval_C, eval_X, Sigma.uncurry]
  simpa only [eqv] using imageClosure_joint_contraction side a ha Q

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSpan
section
/-!
# Tensor powers at a point in a Zariski closure

Lemma 3.3 expresses a power of a limiting tensor as an exact linear combination of
powers of attainable tensors. The bound on the number of terms counts multisets of
coordinates. It requires neither a division by a factorial nor an infinite base field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {ι K : Type*} [Field K]

/-- The coordinates of the ordered tensor power of a vector in a product basis. -/
def coordinatePower (t : ℕ) (x : ι → K) (w : Fin t → ι) : K :=
  ∏ i, x (w i)

/-- Each coordinate of the tensor-power map is a monomial. -/
theorem coordinatePower_eval (t : ℕ) (x : ι → K) (w : Fin t → ι) :
    eval x (∏ i, (X (w i) : MvPolynomial ι K)) = coordinatePower t x w := by
  simp [coordinatePower]

variable [Fintype ι]

/-- A linear functional on a finite coordinate space is represented by a linear polynomial. -/
private theorem polynomial_of_linear (f : (ι → K) →ₗ[K] K) :
    ∃ q : MvPolynomial ι K, ∀ x : ι → K, eval x q = f x := by
  classical
  refine ⟨∑ i, X i * C (f (Pi.single i 1)), fun x => ?_⟩
  simp only [map_sum, map_mul, eval_X, eval_C]
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul']
  simp

/-- Linear equations cut out the span of any subset of a finite coordinate space. -/
theorem imageClosure_subset_span (S : Set (ι → K)) :
    imageClosure S ⊆ (Submodule.span K S : Set (ι → K)) := by
  intro x hx
  by_contra h
  obtain ⟨f, hfx, hS⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨q, hq⟩ := polynomial_of_linear f
  exact hfx ((hq x).symm.trans (hx q fun y hy =>
    (hq y).trans (hS (Submodule.subset_span hy))))

/-- All powers of a point in the closure lie in the span of actual powers, even in
positive characteristic. -/
theorem coordinatePower_mem_span {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    coordinatePower t x ∈ Submodule.span K (coordinatePower t '' S) := by
  classical
  apply imageClosure_subset_span
  simpa only [coordinatePower_eval] using
    imageClosure_polynomial hx (fun w : Fin t → ι => ∏ i, X (w i))

/-- The dimension of the span of actual powers is bounded by the number of degree-`t`
monomials in the ambient coordinates. -/
theorem finrank_powerSpan_le (S : Set (ι → K)) (t : ℕ) :
    Module.finrank K (Submodule.span K (coordinatePower t '' S)) ≤
      (Fintype.card ι + t - 1).choose t := by
  classical
  let wordMultiset (w : Fin t → ι) : Sym ι t := ⟨List.ofFn w, by simp⟩
  let lift := LinearMap.funLeft K K wordMultiset
  have h : Submodule.span K (coordinatePower t '' S) ≤ LinearMap.range lift := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    refine ⟨fun m : Sym ι t => (m.val.map x).prod, ?_⟩
    funext w
    change ((↑(List.ofFn w) : Multiset ι).map x).prod = ∏ i, x (w i)
    simp [Function.comp_def, Fin.prod_ofFn]
  calc
    _ ≤ Module.finrank K (LinearMap.range lift) := Submodule.finrank_mono h
    _ ≤ Module.finrank K (Sym ι t → K) := lift.finrank_range_le
    _ = _ := (Module.finrank_pi K).trans (Sym.card_sym_eq_choose t)

/-- Choose a basis from the attainable powers, and express the limiting power in that basis. -/
theorem coordinatePower_interpolate {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ a : Fin b → ι → K, ∃ c : Fin b → K,
      (∀ i, a i ∈ S) ∧ coordinatePower t x = ∑ i, c i • coordinatePower t (a i) := by
  classical
  obtain ⟨f, hf, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (coordinatePower t '' S)
  choose a ha he using hf
  have h := coordinatePower_mem_span hx t
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun K] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨_, finrank_powerSpan_le S t, a, c, ha, ?_⟩
  simpa only [he] using hc.symm

/-- Expanding the attainable sums in Lemma 3.3 gives at most
`choose(v + t - 1, t) * L ^ t` ordinary product terms. Each outer index selects
an actual parameter assignment and each inner word selects its `t` network factors. -/
theorem interpolate_network_sums {α : Type*} {L : ℕ} (term : α → Fin L → ι → K)
    {x : ι → K} (hx : x ∈ imageClosure (Set.range fun p => ∑ i, term p i)) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ p : Fin b → α, ∃ c : Fin b → K,
      ∀ w : Fin t → ι, coordinatePower t x w =
        ∑ i, ∑ word : Fin t → Fin L, c i * ∏ j, term (p i) (word j) (w j) := by
  classical
  obtain ⟨b, hb, a, c, ha, hsum⟩ := coordinatePower_interpolate hx t
  choose p hp using ha
  refine ⟨b, hb, p, c, fun w => ?_⟩
  have hw := congrFun hsum w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinatePower, ← hp] at hw
  simpa only [coordinatePower, Finset.sum_apply, Fintype.prod_sum, Finset.mul_sum] using hw

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.OrderedModel
section
/-!
# Ordered circuits and degree-component approximation

The free associative algebra has a basis indexed by words. Section 13 uses ordered binary
multiplication, with arbitrary reuse of previous gates. Approximation in degree `d` uses only
the coordinates of the words of length `d`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

/-- Noncommutative polynomials in the alphabet `σ`, with their word basis. -/
abbrev WordPoly (K σ : Type*) [CommRing K] := MonoidAlgebra K (FreeMonoid σ)

/-- The word with the given letters in the order of their positions. -/
def word {σ : Type*} {d : ℕ} (a : Fin d → σ) : FreeMonoid σ :=
  FreeMonoid.ofList (List.ofFn a)

/-- The degree-`d` word coefficients. -/
def coefficients {K σ : Type*} [CommRing K] (d : ℕ) (p : WordPoly K σ) :
    (Fin d → σ) → K := fun a => p.coeff (word a)

/-- Interpretation of a shared circuit in the word algebra. -/
noncomputable def output {K σ : Type*} [CommRing K] {s : ℕ} (c : VPVNP.Circuit K σ s) :
    WordPoly K σ :=
  c.eval (MonoidAlgebra.single 1) (fun a => MonoidAlgebra.single (FreeMonoid.of a) 1)

/-- The projected image of all ordered circuit shapes at a fixed binary gate bound. -/
def degreeImage (K σ : Type*) [Field K] (d s : ℕ) : Set ((Fin d → σ) → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coefficients d (output c) = v}

/-- Geometric border approximation over the algebraic closure of the coefficient field. -/
def approximates {F σ : Type*} [Field F] (d s : ℕ) (p : WordPoly F σ) : Prop :=
  (fun a => algebraMap F (AlgebraicClosure F) (coefficients d p a)) ∈
    imageClosure (degreeImage (AlgebraicClosure F) σ d s)

/-- Any word polynomial is computed by a finite shared ordered circuit. -/
theorem exists_output {K σ : Type*} [CommRing K] (p : WordPoly K σ) :
    ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = p := by
  let P (f : WordPoly K σ) := ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = f
  have combine (op : VPVNP.BinOp) {f g : WordPoly K σ} (hf : P f) (hg : P g) :
      P (op.apply f g) := by
    obtain ⟨_, c, rfl⟩ := hf
    obtain ⟨_, e, rfl⟩ := hg
    exact ⟨_, VPVNP.Circuit.combine op c e, VPVNP.Circuit.eval_combine ..⟩
  have constant (r : K) : P (MonoidAlgebra.single 1 r) :=
    ⟨0, VPVNP.Circuit.constant r, rfl⟩
  refine MonoidAlgebra.induction_on (motive := P) p ?_ (fun _ _ => combine .add) ?_
  · intro w
    induction w using FreeMonoid.recOn with
    | one => exact constant 1
    | of_mul a w ih =>
      rw [map_mul]
      exact combine .mul ⟨0, VPVNP.Circuit.variable a, rfl⟩ ih
  · intro r f hf
    rw [Algebra.smul_def]
    exact combine .mul (constant r) hf

/-- Every word polynomial has some finite border approximation in any specified degree. -/
theorem exists_approximation {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) :
    ∃ s, approximates d s p := by
  obtain ⟨m, c, hc⟩ := exists_output
    (MonoidAlgebra.mapRingHom (FreeMonoid σ) (algebraMap F (AlgebraicClosure F)) p)
  refine ⟨m, subset_imageClosure _ ⟨m, le_rfl, c, ?_⟩⟩
  rw [hc]
  funext a
  exact MonoidAlgebra.coeff_mapRingHom ..

/-- Least gate count for approximating the specified length of words. -/
noncomputable def borderSize {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) : ℕ := by
  classical
  exact Nat.find (exists_approximation d p)

/-- The minimum is equivalent to the projected image-closure definition. -/
theorem borderSize_le_iff {F σ : Type*} [Field F] {d s : ℕ} {p : WordPoly F σ} :
    borderSize d p ≤ s ↔ approximates d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  refine ⟨?_, fun h => ⟨_, le_rfl, h⟩⟩
  rintro ⟨t, ht, h⟩
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans ht, c, hc⟩

/-- The permutation word in increasing row order, with its sign in the determinant case. -/
noncomputable def rowPolynomial (F : Type*) [CommRing F] (n : ℕ) (signed : Bool) :
    WordPoly F (Fin n × Fin n) :=
  ∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)

/-- Substitution of arbitrary, possibly noncommuting, elements for the letters. -/
noncomputable def substitute {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (v : σ → A) : WordPoly K σ →ₐ[K] A :=
  MonoidAlgebra.lift K A (FreeMonoid σ) (FreeMonoid.lift v)

/-- After substitution the matrix entries in each term are still multiplied in row order. -/
theorem substitute_rowPolynomial {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (n : ℕ) (signed : Bool) (v : Fin n × Fin n → A) :
    substitute v (rowPolynomial F n signed) =
      ∑ π : Equiv.Perm (Fin n), (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)
        • (List.ofFn fun i => v (i, π i)).prod := by
  simp only [rowPolynomial, map_sum, substitute, MonoidAlgebra.lift_single, word,
    FreeMonoid.lift_ofList, List.map_ofFn, Function.comp_def]

end Ordered

end BorderVNP
end Computability
end OAI
end
