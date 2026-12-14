-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

-- SOURCE OAI.Computability.BorderVNP.BranchGridExtension
section
/-! # A common finite field for branch choices

The fixed points of an iterated Frobenius give an extension inside the specified
algebraically closed field. Its cardinality can be chosen between the forbidden
degree and that degree times the ground-field cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable (E₀ K : Type*) [Field E₀] [Fintype E₀] [Field K] [Algebra E₀ K]

/-- The field of constants in the algebraic closure fixed by the indicated Frobenius power. -/
noncomputable def gridExtension (m : ℕ) : IntermediateField E₀ K where
  __ := ((FiniteField.frobeniusAlgHom E₀ K ^ m).toRingHom).eqLocusField (RingHom.id K)
  algebraMap_mem' x := (FiniteField.frobeniusAlgHom E₀ K ^ m).commutes x

/-- Membership in the grid extension is tested by a single Frobenius equation. -/
theorem mem_gridExtension {m : ℕ} (x : K) :
    x ∈ gridExtension E₀ K m ↔ x ^ (Fintype.card E₀ ^ m) = x := by
  change (FiniteField.frobeniusAlgHom E₀ K ^ m) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- There are exactly `|E₀|^m` elements in the fixed field for `m > 0`. -/
theorem card_gridExtension [IsAlgClosed K] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (gridExtension E₀ K m) = Fintype.card E₀ ^ m := by
  classical
  let g := (Polynomial.X ^ (Fintype.card E₀ ^ m) - Polynomial.X : Polynomial E₀)
  have hne : g ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E₀ hm Fintype.one_lt_card
  obtain ⟨p, hp, k, _, hcard⟩ := FiniteField.card' E₀
  let := hp
  have hdiv : p ∣ Fintype.card E₀ ^ m := by
    rw [hcard, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero k.pos.ne' hm)
  have hroots : Fintype.card (g.rootSet K) = Fintype.card E₀ ^ m := by
    rw [Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p _ hdiv)
      (IsAlgClosed.splits _)]
    exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq E₀ hm Fintype.one_lt_card
  have hset : (↑(gridExtension E₀ K m) : Set K) = g.rootSet K := by
    ext x
    rw [SetLike.mem_coe, mem_gridExtension, Polynomial.mem_rootSet_of_ne hne]
    simp [g, sub_eq_zero]
  calc
    Nat.card (gridExtension E₀ K m) = Nat.card (g.rootSet K) := by
      change Nat.card (↑(gridExtension E₀ K m) : Set K) = _
      rw [hset]
    _ = _ := (Nat.card_eq_fintype_card).trans hroots

/-- A finite extension inside the ambient closure whose size exceeds the degree budget.
Its size increases by at most one factor of `|E₀|` beyond that budget. -/
theorem exists_gridExtension [IsAlgClosed K] (D : ℕ) :
    ∃ E : IntermediateField E₀ K, Finite E ∧
      D < Nat.card E ∧ Nat.card E ≤ Fintype.card E₀ * max D 1 := by
  let q := Fintype.card E₀
  let m := Nat.log q D + 1
  let E := gridExtension E₀ K m
  have hc : Nat.card E = q ^ m := card_gridExtension E₀ K (Nat.succ_ne_zero _)
  have hd : D < q ^ m := Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  refine ⟨E, (Nat.card_pos_iff.mp (hc ▸ Nat.zero_lt_of_lt hd)).2, hc ▸ hd, ?_⟩
  rw [hc, show m = Nat.log q D + 1 from rfl, pow_succ', ← show Fintype.card E₀ = q from rfl]
  gcongr
  rcases D with _ | d
  · simp
  · exact (Nat.pow_log_le_self q (Nat.succ_ne_zero _)).trans (le_max_left ..)

/-- A singly exponential degree bound needs only its bit length plus the ground-field
bit length to encode each chosen constant. -/
theorem size_grid_card_le {D e q : ℕ} (h : e ≤ q * max D 1) :
    e.size ≤ q.size + (max D 1).size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact h.trans_lt <| Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self q)
    (Nat.lt_size_self (max D 1)).le (Nat.two_pow_pos _)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchGrid
section
/-! # Grids for the choices in Proposition 9.2

The coefficients of the excluded hypersurface can lie in a larger field than the grid.
In particular, the last hypersurface in the slicing construction has rational-function
coefficients while the grid consists of constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset MvPolynomial

/-- A nonzero polynomial has a nonzero value on a grid of side greater than its degree. -/
theorem exists_grid_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R] {h : ℕ}
    {P : MvPolynomial (Fin h) R} (hP : P ≠ 0) (S : Finset R) (hS : P.totalDegree < S.card) :
    ∃ x : Fin h → R, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  classical
  by_contra! hvan
  have hfilter : (Fintype.piFinset fun _ : Fin h ↦ S).filter (fun x ↦ eval x P = 0) =
      Fintype.piFinset fun _ : Fin h ↦ S := by
    apply filter_true_of_mem
    intro x hx
    exact hvan x (Fintype.mem_piFinset.mp hx)
  have hz := schwartz_zippel_totalDegree hP S
  rw [hfilter, Fintype.card_piFinset] at hz
  have hc : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hS
  have hn : (S.card : ℚ≥0) ^ h ≠ 0 := pow_ne_zero _ hc.ne'
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self hn] at hz
  have := (le_div_iff₀ hc).mp hz
  norm_cast at this
  omega

/-- One constant tuple avoids all the specified hypersurfaces simultaneously, including
hypersurfaces with coefficients in an extension of the finite field of constants. -/
theorem exists_constants_avoiding {E R : Type*} [Field E] [Fintype E] [Field R]
    (ι : E →+* R) {h k : ℕ} (P : Fin k → MvPolynomial (Fin h) R) (hne : ∀ j, P j ≠ 0)
    (hsize : (∑ j, (P j).totalDegree) < Fintype.card E) :
    ∃ x : Fin h → E, ∀ j, eval (ι ∘ x) (P j) ≠ 0 := by
  classical
  let S := Finset.univ.map ⟨ι, ι.injective⟩
  let Q := ∏ j, P j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
  have hdeg : Q.totalDegree < S.card := by
    apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd ..)
    simpa [S] using hsize
  obtain ⟨y, hy, hyQ⟩ := exists_grid_eval_ne_zero hQ S hdeg
  have hy' : ∀ i, ∃ a : E, ι a = y i := by
    intro i
    simpa [S] using hy i
  choose x hx using hy'
  refine ⟨x, fun j ↦ ?_⟩
  have he : ι ∘ x = y := funext hx
  rw [he]
  rw [show Q = ∏ j, P j from rfl, map_prod, Finset.prod_ne_zero_iff] at hyQ
  exact hyQ j (mem_univ j)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationNumberField
section
/-!
# Good reduction of the fixed tensor constants

For a fixed tuple in a number field and a finite list of polynomial
nonvanishings, one integer clears denominators of the tuple and of the
reciprocals of the nonvanishings. At every prime away from this integer,
reducing the localized ring of integers preserves every polynomial identity
and every specified nonvanishing. The residue field has degree at most that
of the original number field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open NumberField MvPolynomial
open scoped NumberField

universe u

/-- A prime of the ring of integers over `p` supplies a finite residue
field of cardinality at most `p^[K:ℚ]`. -/
theorem exists_residue_field (K : Type u) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
      Nat.card E ≤ p ^ Module.finrank ℚ K ∧ Nonempty (𝓞 K →+* E) := by
  have hz := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hz.ne_zero).mpr hz).isMaximal (by simpa using hz.ne_zero)
  obtain ⟨P, hmax, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
      exact bot_le)
  let E := 𝓞 K ⧸ P
  let : Field E := Ideal.Quotient.field P
  have hmem : (p : 𝓞 K) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := hP ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa only [Ideal.under, Ideal.mem_comap, map_natCast] using h
  have hzero : (p : E) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  refine ⟨E, inferInstance, (CharP.charP_iff_prime_eq_zero hp).mpr hzero, inferInstance, ?_,
    ⟨Ideal.Quotient.mk P⟩⟩
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdiv
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, E] using
    Nat.le_of_dvd (pow_pos hp.pos _) hdiv

/-- Integral polynomial evaluations commute with reduction of their arguments. -/
private theorem map_eval_int {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → R) (q : MvPolynomial ι ℤ) :
    f (eval₂Hom (Int.castRingHom R) x q) = eval₂Hom (Int.castRingHom S) (f ∘ x) q := by
  rw [map_eval₂Hom]
  congr 2
  exact Subsingleton.elim _ _

private theorem localize_constants {K : Type u} [Field K] [NumberField K] (s : Finset K) :
    ∃ (d : ℤ) (_ : d ≠ 0)
      (emb : Localization.Away (d : 𝓞 K) →+* K), Function.Injective emb ∧
        ∀ x ∈ s, x ∈ Set.range emb := by
  obtain ⟨d, hd, hds⟩ := exists_integral_multiples ℤ ℚ s
  let L := Localization.Away (d : 𝓞 K)
  let j := algebraMap (𝓞 K) K
  have hunit : IsUnit (j (d : 𝓞 K)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  let emb : L →+* K := IsLocalization.Away.lift _ hunit
  have hbase (z : 𝓞 K) : emb (algebraMap (𝓞 K) L z) = j z := IsLocalization.Away.lift_eq _ _ _
  have hinj : Function.Injective emb := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : 𝓞 K)) emb).mpr
    intro x y
    constructor
    · exact congrArg emb
    · intro h
      rw [hbase, hbase] at h
      exact congrArg (algebraMap (𝓞 K) L) (Subtype.val_injective h)
  refine ⟨d, hd, emb, hinj, ?_⟩
  intro x hx
  let z : 𝓞 K := ⟨d • x, hds x hx⟩
  let inv : L := IsLocalization.Away.invSelf (d : 𝓞 K)
  have he : (d : K) * emb inv = 1 := by
    have h := congrArg emb (IsLocalization.Away.mul_invSelf (S := L) (d : 𝓞 K))
    simpa only [map_mul, hbase, map_intCast, map_one] using h
  refine ⟨algebraMap (𝓞 K) L z * inv, ?_⟩
  rw [map_mul, hbase]
  change (d • x) * emb inv = x
  rw [zsmul_eq_mul, mul_comm (d : K) x, mul_assoc, he, mul_one]

/-- Lemma 9.1 for fixed number-field constants. Outside the divisors of one
nonzero integer there is a common reduction of the tuple preserving all its
integral polynomial relations and the prescribed finite list of nonvanishings. -/
theorem exists_good_reduction {ι : Type*} [Fintype ι]
    (K : Type u) [Field K] [NumberField K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ Module.finrank ℚ K ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  classical
  let invTest := fun q => (eval₂Hom (Int.castRingHom K) x q)⁻¹
  let s := Finset.univ.image x ∪ tests.image invTest
  obtain ⟨d, hd, emb, hinj, hrange⟩ := localize_constants s
  let L := Localization.Away (d : 𝓞 K)
  choose y hy using fun i => hrange (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have htuple : emb ∘ y = x := funext hy
  have hval (q : MvPolynomial ι ℤ) :
      emb (eval₂Hom (Int.castRingHom L) y q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [map_eval_int, htuple]
  refine ⟨d, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, hcard, ⟨g⟩⟩ := exists_residue_field K p hp
  have hg : IsUnit (g (d : 𝓞 K)) := by
    rw [map_intCast, isUnit_iff_ne_zero]
    exact fun h => hpd ((CharP.intCast_eq_zero_iff E p d).mp h)
  let red : L →+* E := IsLocalization.Away.lift _ hg
  refine ⟨E, fE, cE, finE, red ∘ y, hcard, ?_, ?_⟩
  · intro q hq
    have hz : eval₂Hom (Int.castRingHom L) y q = 0 := hinj ((hval q).trans (hq.trans (map_zero emb).symm))
    rw [← map_eval_int, hz, map_zero]
  · intro q hq
    obtain ⟨w, hw⟩ := hrange (invTest q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have hunit : eval₂Hom (Int.castRingHom L) y q * w = 1 := by
      apply hinj
      rw [map_mul, map_one, hval, hw]
      exact mul_inv_cancel₀ (htests q hq)
    have h := congrArg red hunit
    rw [map_mul, map_one, map_eval_int] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)

end Specialization

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationConstants
section
/-!
# Descending the fixed identities to a number field

A tuple in an arbitrary characteristic-zero field may have transcendental
entries. Its polynomial identities and finitely many required nonvanishings
can first be realized in a number field. This permits the good reduction used
in Lemma 9.1 without an algebraicity assumption on the original constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open MvPolynomial

universe u v

/-- Over any base field, a tuple with a finite list of required inequations
specializes into a finite extension, preserving all its integral equations. -/
theorem exists_finiteExtension_realization {ι : Type u} [Fintype ι]
    (F : Type v) [Field F] (K : Type*) [Field K] [Algebra F K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  classical
  let T := ι ⊕ ↥tests
  let A := MvPolynomial T F
  let vars : ι → A := X ∘ Sum.inl
  let lift := eval₂Hom (Int.castRingHom A) vars
  let f : A →+* K := eval₂Hom (algebraMap F K) (Sum.elim x (fun q => (eval₂Hom (Int.castRingHom K) x q.val)⁻¹))
  have hf (q : MvPolynomial ι ℤ) : f (lift q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
    · exact Subsingleton.elim _ _
    · funext i
      exact eval₂Hom_X' _ _ _
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top _)
  let L := A ⧸ P
  let : Field L := Ideal.Quotient.field P
  have : Algebra.IsIntegral F L := by
    rw [← algebraMap_isIntegral_iff]
    exact comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Module.Finite F L := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  let g : A →+* L := Ideal.Quotient.mk P
  let y := g ∘ vars
  have hg (q : MvPolynomial ι ℤ) : g (lift q) = eval₂Hom (Int.castRingHom L) y q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
  have desc (a : A) (ha : f a = 0) : g a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
  refine ⟨L, inferInstance, inferInstance, inferInstance, y, fun q hq => (hg q).symm.trans (desc _ ((hf q).trans hq)), ?_⟩
  intro q hq
  let v : A := X (Sum.inr (⟨q, hq⟩ : ↥tests))
  have h : f (lift q * v - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hf]
    change _ * (eval₂Hom (algebraMap F K) _ (X (Sum.inr (⟨q, hq⟩ : ↥tests)))) - 1 = 0
    rw [eval₂Hom_X']
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (htests q hq))
  have h' := desc _ h
  rw [map_sub, map_mul, map_one, hg, sub_eq_zero] at h'
  exact left_ne_zero_of_mul (h' ▸ one_ne_zero)

/-- Specialization to a number field keeps every integral identity and the
prescribed nonvanishings of an arbitrary characteristic-zero tuple. -/
theorem exists_numberField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  obtain ⟨L, fL, _, _, y, hy, ht⟩ := exists_finiteExtension_realization ℚ K x tests htests
  exact ⟨L, fL, NumberField.of_module_finite ℚ L, y, hy, ht⟩

/-- In fixed positive characteristic, the tuple of tensor constants can be
realized over one finite field of that characteristic. -/
theorem exists_finiteField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] (p : ℕ) [CharP K p] (hp : p.Prime) (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : CharP L p) (_ : Finite L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  obtain ⟨L, fL, aL, _, y, hy, ht⟩ := exists_finiteExtension_realization (ZMod p) K x tests htests
  have hc : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  exact ⟨L, fL, hc, Module.finite_of_finite (ZMod p), y, hy, ht⟩

/-- For constants from any characteristic-zero field, both the exclusion
integer and the extension degree bound can be chosen before the prime. -/
theorem exists_fixed_constants_reduction {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (d : ℤ) (k : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ k ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  obtain ⟨L, _, _, y, hy, hytests⟩ := exists_numberField_realization K x tests htests
  obtain ⟨d, hd, hred⟩ := exists_good_reduction L y tests hytests
  refine ⟨d, Module.finrank ℚ L, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, x', hsize, heq, ht⟩ := hred p hp hpd
  exact ⟨E, fE, cE, finE, x', hsize, fun q hq => heq q (hy q hq), ht⟩

end Specialization

end BorderVNP
end Computability
end OAI
end
