-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Teichmuller

-- SOURCE OAI.Computability.BorderVNP.ResidueBox
section
/-!
# Finite support of the Cartier tests

Section 10.2 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses the exponent box with nonnegative polynomial coordinates and one signed Laurent
coordinate. This file proves the support assertion for the actual product in (10.3) and for
the compression of an arbitrary test in the proof that the residue vector is nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

open scoped BigOperators Pointwise

variable {σ ι E : Type*} [CommSemiring E]

/-- Laurent exponent vectors, with `none` denoting the coordinate of `t`. -/
abbrev Exponent (σ : Type*) := Option σ → ℤ

/-- Finite Laurent polynomials in the coordinates of the curve chart. -/
abbrev Laurent (σ E : Type*) [CommSemiring E] := AddMonoidAlgebra E (Exponent σ)

/-- The support box of §10.2, with signed exponents allowed only in the last variable. -/
def InBox (H : ℕ) (e : Exponent σ) : Prop :=
  (- (H : ℤ) ≤ e none ∧ e none ≤ H) ∧ ∀ i, 0 ≤ e (some i) ∧ e (some i) ≤ H

/-- The radius of the box of tests, for degree bound `L` and sum of equation degrees `S`. -/
def radius (L S : ℕ) : ℕ := 4 * (L + S + 2)

/-- Including the exponent vectors of ordinary polynomials among signed vectors. -/
def polynomialExponents (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The polynomial chart equations embedded in the Laurent algebra. -/
noncomputable def toLaurent : MvPolynomial (Option σ) E →+* Laurent σ E :=
  AddMonoidAlgebra.mapDomainRingHom E (polynomialExponents _)

/-- Each coordinate of an embedded polynomial monomial is between zero and the total degree. -/
theorem polynomial_coordinate_bounds (g : MvPolynomial (Option σ) E)
    {e : Exponent σ} (he : e ∈ (toLaurent g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ g.totalDegree := by
  classical
  change e ∈ (g.coeff.mapDomain (polynomialExponents _)).support at he
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  change 0 ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ g.totalDegree
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (g.degreeOf_le_totalDegree i)⟩

/-- The polynomial factor multiplying each test before Cartier extraction. -/
noncomputable def equationProduct [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : Laurent σ E :=
  toLaurent (∏ i, g i ^ (q - 1))

/-- The interval of possible shifts of a test exponent, including possible cancellations. -/
theorem equationProduct_coordinate_bounds [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) {e : Exponent σ}
    (he : e ∈ (equationProduct q g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ ((q - 1) * ∑ j, (g j).totalDegree : ℕ) := by
  obtain ⟨hl, hu⟩ := polynomial_coordinate_bounds _ he i
  refine ⟨hl, hu.trans ?_⟩
  exact_mod_cast calc
    (∏ j, g j ^ (q - 1)).totalDegree ≤ ∑ j, (g j ^ (q - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j, (q - 1) * (g j).totalDegree := Finset.sum_le_sum fun j _ =>
      MvPolynomial.totalDegree_pow _ _
    _ = _ := (Finset.mul_sum ..).symm

/-- The exponent inspected to compute the coefficient at `d` in the Cartier extraction. -/
def sourceIndex (q : ℕ) (d : Exponent σ) : Exponent σ :=
  fun i => q * d i + (q : ℤ) - 1

private theorem sourceIndex_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (sourceIndex (σ := σ) q) := by
  intro x y h
  funext i
  have hi := congrFun h i
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  apply mul_left_cancel₀ hq'
  change (q : ℤ) * x i + q - 1 = (q : ℤ) * y i + q - 1 at hi
  omega

/-- The coefficient operator of (10.2). The coefficient map is inverse Frobenius,
or the identity when `q` is a power of the coefficient field's cardinality. -/
noncomputable def extract (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E) :
    Laurent σ E := .ofCoeff
  ((f.coeff.comapDomain (sourceIndex q) (sourceIndex_injective hq).injOn).mapRange root root.map_zero)

/-- Coefficient rule for the Laurent-polynomial extraction. -/
theorem extract_coeff (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E)
    (d : Exponent σ) : (extract q hq root f).coeff d = root (f.coeff (sourceIndex q d)) := rfl

private theorem mem_source_of_mem_extract {q : ℕ} {hq : 0 < q} {root : E →+* E}
    {f : Laurent σ E} {d : Exponent σ} (hd : d ∈ (extract q hq root f).coeff.support) :
    sourceIndex q d ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff] at hd ⊢
  intro hz
  exact hd ((extract_coeff ..).trans (by rw [hz, map_zero]))

/-- Each exponent before extraction is the sum of an exponent of the test and a
nonnegative shift whose coordinates are bounded by `(q − 1) S`. -/
theorem before_extraction_bounds [Fintype ι] (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (f : Laurent σ E) {j : Exponent σ} (hj : j ∈ (f * equationProduct q g).coeff.support) :
    ∃ e ∈ f.coeff.support, ∀ i, e i ≤ j i ∧
      j i ≤ e i + ((q - 1) * ∑ k, (g k).totalDegree : ℕ) := by
  classical
  obtain ⟨e, he, a, ha, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hj)
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨hl, hu⟩ := equationProduct_coordinate_bounds q g ha i
  change e i ≤ e i + a i ∧ e i + a i ≤ _
  omega

private theorem extracted_nonnegative {q d : ℤ} (hq : 0 < q) (hl : 0 ≤ q * d + q - 1) :
    0 ≤ d := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hq.le
  linarith

private theorem extracted_lower {q H d : ℤ} (hq : 1 ≤ q) (hH : 0 ≤ H)
    (hl : -H ≤ q * d + q - 1) : -H ≤ d := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show d ≤ -H - 1 by omega) (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hH]

private theorem extracted_upper {q S L d : ℤ} (hq : 2 ≤ q) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hu : q * d + q - 1 ≤ 4 * (L + S + 2) + (q - 1) * S) :
    d + L ≤ 4 * (L + S + 2) := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show 4 * (L + S + 2) - L + 1 ≤ d by omega)
    (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3 * L + 3 * S + 10 by omega)]

/-- The Laurent polynomial in a row of a residue pin matrix, as written in (10.3). -/
noncomputable def rowPolynomial [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) : Laurent σ E :=
  AddMonoidAlgebra.single μ a *
    extract q hq root (AddMonoidAlgebra.single e b * equationProduct q g)

/-- The coefficient of (10.3) before expressing it in the prime-field basis. -/
theorem rowPolynomial_coeff [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ k : Exponent σ) : (rowPolynomial q hq g root a b e μ).coeff k =
      a * root ((AddMonoidAlgebra.single e b * equationProduct q g).coeff
        (sourceIndex q (k - μ))) := by
  rw [rowPolynomial, AddMonoidAlgebra.coeff_single_mul_apply, extract_coeff]
  simp only [sub_eq_add_neg, add_comm k]

/-- The support of (10.3) stays in the same box. The shift `μ` has zero Laurent coordinate
and coordinate bounds `0 ≤ μᵢ ≤ L`, as follows in particular from its total degree bound. -/
theorem row_supported [Fintype ι] {q L : ℕ} (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) (he : InBox (radius L (∑ k, (g k).totalDegree)) e)
    (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    {k : Exponent σ} (hk : k ∈ (rowPolynomial q (by omega) g root a b e μ).coeff.support) :
    InBox (radius L (∑ j, (g j).totalDegree)) k := by
  classical
  let S := ∑ j, (g j).totalDegree
  let H := radius L S
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset _ _ _ hk)
  have hs := mem_source_of_mem_extract hd
  obtain ⟨u, hu, hb⟩ := before_extraction_bounds q g _ hs
  have hue : u = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  have hh (i : Option σ) := hb i
  have hwidth : (((q - 1) * S : ℕ) : ℤ) = ((q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have upper (i : Option σ) (hi : e i ≤ H) : d i + L ≤ H := by
    apply le_trans (extracted_upper hq' (Int.natCast_nonneg S) (Int.natCast_nonneg L) ?_) hH.ge
    have h := (hh i).2
    change (q : ℤ) * d i + q - 1 ≤ e i + (((q - 1) * S : ℕ) : ℤ) at h
    rw [hwidth] at h
    linarith
  constructor
  · change - (H : ℤ) ≤ μ none + d none ∧ μ none + d none ≤ H
    rw [hμt, zero_add]
    refine ⟨extracted_lower (by omega) (Int.natCast_nonneg H) (he.1.1.trans (hh none).1), ?_⟩
    have := upper none he.1.2
    omega
  · intro i
    have hpos := extracted_nonnegative (by omega : (0 : ℤ) < q) ((he.2 i).1.trans (hh _).1)
    have htop := upper _ (he.2 i).2
    have := hμ i
    change 0 ≤ μ (some i) + d (some i) ∧ μ (some i) + d (some i) ≤ H
    omega

/-- For any test in `E[X,t,t⁻¹]`, taking `Q` larger than the absolute values of its
exponents brings the extracted test into the fixed box, independently of the test's degree. -/
theorem large_extraction_supported [Fintype ι] {Q : ℕ} (hQ : 0 < Q) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i))
    (hlarge : ∀ e ∈ f.coeff.support, ∀ i, (e i).natAbs < Q)
    {d : Exponent σ} (hd : d ∈ (extract Q hQ root (f * equationProduct Q g)).coeff.support) :
    InBox (radius L (∑ k, (g k).totalDegree)) d := by
  let S := ∑ k, (g k).totalDegree
  let H := radius L S
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hS : (0 : ℤ) ≤ S := Int.natCast_nonneg S
  have hwidth : (((Q - 1) * S : ℕ) : ℤ) = ((Q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨e, he, hspan⟩ := before_extraction_bounds Q g f (mem_source_of_mem_extract hd)
  have hsmall (i : Option σ) : - (Q : ℤ) < e i ∧ e i < Q := by
    have h := hlarge e he i
    omega
  have upper (i : Option σ) : d i ≤ S := by
    have hu := (hspan i).2
    change (Q : ℤ) * d i + Q - 1 ≤ e i + (((Q - 1) * S : ℕ) : ℤ) at hu
    rw [hwidth] at hu
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left (show (S : ℤ) + 1 ≤ d i by omega) hQ'.le
    nlinarith [(hsmall i).2]
  constructor
  · have hl := (hspan none).1
    change e none ≤ (Q : ℤ) * d none + Q - 1 at hl
    have hlow : -1 ≤ d none := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left (show d none ≤ -2 by omega) hQ'.le
      linarith [(hsmall none).1]
    have hu := upper none
    change - (H : ℤ) ≤ d none ∧ d none ≤ H
    omega
  · intro i
    have hpos := extracted_nonnegative hQ' ((hpoly e he i).trans (hspan _).1)
    have hu := upper (some i)
    change 0 ≤ d (some i) ∧ d (some i) ≤ H
    omega

/-- A positive power of any integer `p ≥ 2` suffices to compress a prescribed finite test
into the box. This auxiliary power may depend on the test. -/
theorem exists_large_extraction [Fintype ι] [Fintype σ] {p : ℕ} (hp : 2 ≤ p) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i)) :
    ∃ u > 0, ∀ root : E →+* E, ∀ d ∈
      (extract (p ^ u) (pow_pos (by omega) _) root (f * equationProduct (p ^ u) g)).coeff.support,
      InBox (radius L (∑ k, (g k).totalDegree)) d := by
  classical
  let T := ∑ e ∈ f.coeff.support, ∑ i, (e i).natAbs
  refine ⟨T + 1, by omega, fun root d hd => ?_⟩
  apply large_extraction_supported _ L g root f hpoly _ hd
  intro e he i
  have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (e j).natAbs) (Finset.mem_univ i)
  have he' := Finset.single_le_sum (fun e' _ => Nat.zero_le (∑ j, (e' j).natAbs)) he
  have h : (e i).natAbs ≤ T := hi.trans he'
  exact (h.trans (Nat.le_succ T)).trans_lt (Nat.lt_pow_self (by omega))

/-- In an interval shorter than the multiplicative group order, no distinct Laurent exponents
are congruent. The interval may start at a negative exponent. -/
theorem eq_of_modEq_of_mem_interval {lo W N a b : ℤ} (hW : W < N)
    (ha : lo ≤ a ∧ a ≤ lo + W) (hb : lo ≤ b ∧ b ≤ lo + W) (hab : a ≡ b [ZMOD N]) :
    a = b := by
  have h := (hab.sub_right lo).eq
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

end ResidueBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueBoxIndex
section
/-! # Finite indexing of the Laurent monomial tests in §10.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

variable {σ : Type*}

/-- Index the signed parameter exponent by shifting it up by `H`, and retain the
nonnegative polynomial exponents as bounded natural numbers. -/
def boxEquiv (H : ℕ) :
    {e : Exponent σ // InBox H e} ≃ Fin (2 * H + 1) × (σ → Fin (H + 1)) where
  toFun x :=
    (⟨(x.1 none + H).toNat, by have := x.2.1.2; omega⟩,
     fun i => ⟨(x.1 (some i)).toNat, by have := (x.2.2 i).2; omega⟩)
  invFun y := ⟨fun i => match i with
    | none => (y.1.val : ℤ) - H
    | some k => (y.2 k).val, by
      constructor
      · have := y.1.isLt
        change - (H : ℤ) ≤ (y.1.val : ℤ) - H ∧ (y.1.val : ℤ) - H ≤ H
        omega
      · intro i
        have := (y.2 i).isLt
        change 0 ≤ ((y.2 i).val : ℤ) ∧ ((y.2 i).val : ℤ) ≤ H
        omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change ((x.1 none + H).toNat : ℤ) - H = x.1 none
      have := x.2.1.1
      omega
    | some k =>
      change ((x.1 (some k)).toNat : ℤ) = x.1 (some k)
      exact Int.toNat_of_nonneg (x.2.2 k).1
  right_inv y := by
    apply Prod.ext
    · apply Fin.ext
      change (((y.1.val : ℤ) - H + H).toNat) = y.1.val
      simp
    · funext i
      apply Fin.ext
      exact Int.toNat_natCast _

/-- Finiteness of the actual subtype of box monomials used as row and column indices. -/
noncomputable instance boxFintype [Fintype σ] (H : ℕ) :
    Fintype {e : Exponent σ // InBox H e} := by
  classical
  exact Fintype.ofEquiv _ (boxEquiv H).symm

/-- The number of Laurent monomial tests in the residue pin vector. -/
theorem box_card [Fintype σ] (H : ℕ) :
    Fintype.card {e : Exponent σ // InBox H e} =
      (2 * H + 1) * (H + 1) ^ Fintype.card σ := by
  classical
  rw [Fintype.card_congr (boxEquiv H), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end ResidueBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueFourier
section
/-!
# Coefficient extraction for the residue matrices

The interpolation formula in §10.2 (page 38) reads a coefficient of a Laurent polynomial
using evaluations on the multiplicative grid of a finite extension. Each exponent lies in
a translated coordinate interval. Only its width matters, including in the Laurent
parameter where the translation can be negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open scoped BigOperators Classical

variable {ι E K : Type*} [Fintype ι] [Field E] [Field K]

/-- Evaluation of one Laurent monomial on a tuple of nonzero field elements. -/
def monomialValue (x : ι → Kˣ) (a : ι → ℤ) : K := ∏ i, (x i : K) ^ (a i)

/-- Evaluation after extending the field of coefficients. Exponents are signed in every
coordinate, so the last coordinate can represent the Laurent parameter. -/
noncomputable def gridValue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (x : ι → Kˣ) : K :=
  ∑ a ∈ v.support, φ (v a) * monomialValue x a

/-- The product of a monomial and an inverse monomial has their exponent difference. -/
theorem monomialValue_mul_neg (x : ι → Kˣ) (a j : ι → ℤ) :
    monomialValue x a * monomialValue x (-j) = monomialValue x (a - j) := by
  unfold monomialValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (zpow_add₀ (x i).ne_zero (a i) (-j i)).symm

variable [Fintype K]

/-- An integer power sums to zero on the nonzero field elements unless its exponent is
divisible by the group order. This includes inverse powers. -/
theorem sum_units_zpow (k : ℤ) :
    ∑ x : Kˣ, (x : K) ^ k =
      if (Fintype.card Kˣ : ℤ) ∣ k then (Fintype.card Kˣ : K) else 0 := by
  classical
  let χ : Kˣ →* K :=
    { toFun := fun x => (x : K) ^ k
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_zpow] }
  have trivial : χ = 1 ↔ (Fintype.card Kˣ : ℤ) ∣ k := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have horder : orderOf g = Fintype.card Kˣ :=
        (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
      rw [← horder, orderOf_dvd_iff_zpow_eq_one]
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      exact DFunLike.congr_fun h g
    · intro h
      ext x
      have hd : (orderOf x : ℤ) ∣ k :=
        (Int.natCast_dvd_natCast.mpr orderOf_dvd_card).trans h
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply,
        ← Units.val_zpow_eq_zpow_val, orderOf_dvd_iff_zpow_eq_one.mp hd, Units.val_one]
  change ∑ x : Kˣ, χ x = _
  rw [sum_hom_units, trivial]
  split_ifs <;> simp

/-- Character orthogonality on the product grid. -/
theorem sum_monomialValue (a : ι → ℤ) :
    ∑ x : ι → Kˣ, monomialValue x a =
      if ∀ i, (Fintype.card Kˣ : ℤ) ∣ a i
      then (Fintype.card Kˣ : K) ^ Fintype.card ι else 0 := by
  classical
  change (∑ x : ι → Kˣ, ∏ i, (x i : K) ^ (a i)) = _
  rw [← Fintype.prod_sum (fun (i : ι) (u : Kˣ) => (u : K) ^ a i)]
  simp_rw [sum_units_zpow]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The order of the multiplicative grid is invertible in its field, including in
characteristic two. -/
theorem card_units_ne_zero : (Fintype.card Kˣ : K) ≠ 0 := by
  have h : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Fintype.card_units, Nat.cast_sub h, FiniteField.cast_card_eq_zero, Nat.cast_one,
    zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- Extract a Laurent coefficient from grid values when its exponent is the unique
representative of its residue class in the support. The exponent being queried may
lie outside the support, in which case both sides vanish. -/
theorem coefficient_of_unique_residue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j : ι → ℤ)
    (unique : ∀ a ∈ v.support, (∀ i, (Fintype.card Kˣ : ℤ) ∣ a i - j i) → a = j) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  classical
  let c : K := (Fintype.card Kˣ : K) ^ Fintype.card ι
  have hc : c ≠ 0 := pow_ne_zero _ card_units_ne_zero
  have sum_eq : (∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j)) =
      c * φ (v j) := by
    simp only [gridValue, Finset.sum_mul, mul_assoc, monomialValue_mul_neg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_monomialValue]
    rw [Finset.sum_eq_single j]
    · simp [c, mul_comm]
    · intro a ha hne
      have h : ¬∀ i, (Fintype.card Kˣ : ℤ) ∣ (a - j) i :=
        fun hdiv => hne (unique a ha hdiv)
      simp only [ite_eq_right_iff.mpr (fun h' => (h h').elim), mul_zero]
    · intro hj
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [sum_eq]
  change φ (v j) = c⁻¹ * (c * φ (v j))
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Page 38's multiplicative interpolation formula for a box of coordinate width less
than the number of nonzero field elements, allowing arbitrary signed translations. -/
theorem coefficient_on_box (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j lo : ι → ℤ) (width : ℕ)
    (hwidth : width < Fintype.card Kˣ)
    (hj : ∀ i, lo i ≤ j i ∧ j i ≤ lo i + width)
    (hv : ∀ a ∈ v.support, ∀ i, lo i ≤ a i ∧ a i ≤ lo i + width) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  apply coefficient_of_unique_residue
  intro a ha hdiv
  funext i
  exact ResidueBox.eq_of_modEq_of_mem_interval (by exact_mod_cast hwidth) (hv a ha i) (hj i)
    (Int.modEq_of_dvd (hdiv i)).symm

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueAmbientCartier
section
/-!
# Cartier on the Laurent polynomial parameter space

The ambient coefficient extractor of §10.1 is additive and moves a Frobenius power out
of a product. Composing extractions adds their iteration counts. These identities apply
before restriction to the curve and retain the signed exponent of the parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped Classical

variable {K σ : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The ambient `Λ_q` of (10.2) for `q = p^u`. -/
noncomputable def ambientCartier (f : Laurent σ K) : Laurent σ K :=
  extract (p ^ u) (expChar_pow_pos K p u) (iterateFrobeniusEquiv K p u).symm.toRingHom f

/-- The output coefficient is the inverse Frobenius of the coefficient at the shifted index. -/
theorem ambientCartier_coeff (f : Laurent σ K) (d : Exponent σ) :
    (ambientCartier p u f).coeff d =
    (iterateFrobeniusEquiv K p u).symm (f.coeff (sourceIndex (p ^ u) d)) := rfl

/-- Extraction respects addition, including cancellation of Laurent monomials. -/
theorem ambientCartier_add (f g : Laurent σ K) :
    ambientCartier p u (f + g) = ambientCartier p u f + ambientCartier p u g := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

/-- Extracting from zero returns zero. -/
theorem ambientCartier_zero : ambientCartier p u (0 : Laurent σ K) = 0 := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]

/-- Two successive ambient extractions give the extraction at the product of their powers. -/
theorem ambientCartier_comp (v : ℕ) (f : Laurent σ K) :
    ambientCartier p u (ambientCartier p v f) = ambientCartier p (u + v) f := by
  ext d
  simp only [ambientCartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  funext i
  simp only [sourceIndex, pow_add, Nat.cast_mul]
  ring

private theorem sourceIndex_sub (q : ℕ) (d e : Exponent σ) :
    sourceIndex q (-e + d) = -(q • e) + sourceIndex q d := by
  funext i
  change (q : ℤ) * (-e i + d i) + q - 1 = -(q • e i) + ((q : ℤ) * d i + q - 1)
  rw [nsmul_eq_mul]
  ring

/-- A `q`-th power can be pulled through the ambient Cartier operator. -/
theorem ambientCartier_pow_mul (D f : Laurent σ K) :
    ambientCartier p u (D ^ p ^ u * f) = D * ambientCartier p u f := by
  let : ExpChar (Laurent σ K) p := expChar_of_injective_ringHom
    (f := AddMonoidAlgebra.singleZeroRingHom) (RingHom.injective _) p
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (expChar_pow_pos K p u).ne', ambientCartier_zero]
  | add D G hD hG => rw [add_pow_expChar_pow, add_mul, ambientCartier_add, hD, hG, add_mul]
  | single e b =>
    ext d
    rw [ambientCartier_coeff, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single_mul_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, ambientCartier_coeff, sourceIndex_sub, map_mul]
    exact congrArg (· * _) ((iterateFrobeniusEquiv K p u).symm_apply_apply b)

/-- On a monomial with exponents between `0` and `q−1`, the extractor reads just the
top corner of the box. -/
theorem ambientCartier_reduced_single (r : Option σ → ℕ) (hr : ∀ i, r i < p ^ u) :
    ambientCartier p u (AddMonoidAlgebra.single (fun i => (r i : ℤ)) (1 : K)) =
      if r = (fun _ => p ^ u - 1) then 1 else 0 := by
  classical
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hit (d : Exponent σ) :
      (fun i => (r i : ℤ)) = sourceIndex q d ↔ r = (fun _ => q - 1) ∧ d = 0 := by
    constructor
    · intro h
      have hd (i : Option σ) : d i = 0 := by
        have h' := congrFun h i
        change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
        have hupper : (r i : ℤ) < q := by exact_mod_cast hr i
        rcases lt_trichotomy (d i) 0 with hh | hh | hh
        · have := mul_le_mul_of_nonneg_left (show d i ≤ -1 by omega) hq'.le
          linarith [Int.natCast_nonneg (r i)]
        · exact hh
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ d i by omega) hq'.le
          linarith
      refine ⟨?_, funext hd⟩
      funext i
      have h' := congrFun h i
      change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
      rw [hd, mul_zero, zero_add] at h'
      omega
    · rintro ⟨rfl, rfl⟩
      funext i
      change ((q - 1 : ℕ) : ℤ) = (q : ℤ) * 0 + q - 1
      rw [Nat.cast_sub (by omega), Nat.cast_one, mul_zero, zero_add]
  ext d
  rw [ambientCartier_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  change (iterateFrobeniusEquiv K p u).symm (if _ = sourceIndex q d then 1 else 0) =
    (if r = (fun _ => q - 1) then (1 : Laurent σ K) else 0).coeff d
  rw [hit d]
  by_cases ht : r = (fun _ => q - 1)
  · by_cases hd : d = 0
    · simp [ht, hd]
    · simp [ht, hd, AddMonoidAlgebra.one_def]
  · simp [ht]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueAmbientJet
section
/-!
# Top coefficients of truncated parameter jets

A linear functional reading the top monomial in a box of truncated variables also
reads the same coefficient after translation of polynomials of degree less than
the truncation order in each coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped BigOperators
open ResidueBox

variable {ι σ K B A : Type*}

/-- Translation by constants preserves the coefficient of the top box monomial on reduced
representatives. The hypothesis describes the values of the coefficient functional on the
monomial basis. -/
theorem jet_top_translate [Fintype ι] [CommRing B] [CommRing A] [Algebra B A]
    (n : ℕ) (top : A →ₗ[B] B) (v : ι → B) (ε : ι → A)
    (hbasis : ∀ b : ι → ℕ, (∀ i, b i ≤ n) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => n) then 1 else 0)
    (r : ι → ℕ) (hr : ∀ i, r i ≤ n) :
    top (∏ i, (algebraMap B A (v i) + ε i) ^ r i) = if r = (fun _ => n) then 1 else 0 := by
  classical
  let s := Fintype.piFinset fun i => Finset.range (r i + 1)
  let c (b : ι → ℕ) := ∏ i, (v i ^ (r i - b i)) * (r i).choose (b i)
  have expand : (∏ i, (algebraMap B A (v i) + ε i) ^ r i) =
      ∑ b ∈ s, algebraMap B A (c b) * ∏ i, ε i ^ b i := by
    simp only [add_comm (algebraMap B A _), add_pow, Finset.prod_univ_sum, s]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [c]
    rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_mul, map_natCast, map_pow]
    ring
  rw [expand, map_sum]
  have term (b : ι → ℕ) (hb : b ∈ s) :
      top (algebraMap B A (c b) * ∏ i, ε i ^ b i) =
        c b * (if b = (fun _ => n) then 1 else 0) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, hbasis]
    intro i
    have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
    exact Nat.le_trans (by omega) (hr i)
  by_cases h : r = (fun _ => n)
  · subst r
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (fun _ : ι => n)
      (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
    · rw [term _ (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
      simp [c]
    · intro b hb hn
      simp [term b hb, hn]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ (fun _ => n) := by
      intro he
      apply h
      funext i
      have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
      rw [congrFun he i] at hi
      exact le_antisymm (hr i) (by omega)
    simp [term b hb, hbn]

/-- The chart algebra polynomial in the parameter variables and Laurent in the base parameter. -/
abbrev Mixed (σ K : Type*) [CommSemiring K] := AddMonoidAlgebra K ((σ → ℕ) × ℤ)

/-- The exponent embedding distinguishes the invertible parameter from the polynomial variables. -/
def mixedIndex : ((σ → ℕ) × ℤ) →+ Exponent σ where
  toFun e := fun i => i.elim e.2 (fun k => (e.1 k : ℤ))
  map_zero' := by funext i; cases i <;> simp
  map_add' x y := by funext i; cases i <;> simp

/-- Embedding of the mixed chart algebra in the full algebra of signed exponent vectors. -/
noncomputable def mixedToLaurent [CommSemiring K] : Mixed σ K →+* Laurent σ K :=
  AddMonoidAlgebra.mapDomainRingHom K mixedIndex

/-- Distinct mixed Laurent polynomials remain distinct in the full Laurent algebra. -/
theorem mixedToLaurent_injective [CommSemiring K] :
    Function.Injective (mixedToLaurent (K := K) (σ := σ)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro x y h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- The embedding preserves individual chart monomials and coefficients. -/
theorem mixedToLaurent_single [CommSemiring K] (e : (σ → ℕ) × ℤ) (c : K) :
    mixedToLaurent (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (mixedIndex e) c :=
  AddMonoidAlgebra.mapDomain_single

/-- The value of a monomial, with integer powers at the unit parameter. -/
def mixedMonomial [Fintype σ] [CommRing B] (v : σ → B) (t : Bˣ) :
    Multiplicative ((σ → ℕ) × ℤ) →* B where
  toFun e := (↑(t ^ e.toAdd.2) : B) * ∏ i, v i ^ e.toAdd.1 i
  map_one' := by simp
  map_mul' e d := by
    change (↑(t ^ (e.toAdd.2 + d.toAdd.2)) : B) * ∏ i, v i ^ (e.toAdd.1 i + d.toAdd.1 i) = _
    simp only [zpow_add, Units.val_mul, pow_add, Finset.prod_mul_distrib]
    ring

/-- Evaluation on the affine chart, permitting the polynomial variables to vanish. -/
noncomputable def mixedEval [Fintype σ] [CommRing K] [CommRing B]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) : Mixed σ K →+* B :=
  AddMonoidAlgebra.liftNCRingHom φ (mixedMonomial v t) (fun _ _ => Commute.all _ _)

/-- Formula for evaluation on a single chart monomial. -/
theorem mixedEval_single [Fintype σ] [CommRing K] [CommRing B] (φ : K →+* B)
    (v : σ → B) (t : Bˣ) (e : (σ → ℕ) × ℤ) (c : K) :
    mixedEval φ v t (AddMonoidAlgebra.single e c) = φ c * ((↑(t ^ e.2) : B) * ∏ i, v i ^ e.1 i) :=
  AddMonoidAlgebra.liftNCRingHom_single ..

/-- Evaluation commutes with a homomorphism of the target rings, including on negative
powers of the base parameter. -/
theorem mixedEval_map [Fintype σ] [CommRing K] [CommRing B] [CommRing A]
    (φ : K →+* B) (ψ : B →+* A) (v : σ → B) (t : Bˣ) (f : Mixed σ K) :
    ψ (mixedEval φ v t f) =
      mixedEval (ψ.comp φ) (fun i => ψ (v i)) (Units.map ψ.toMonoidHom t) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single e c =>
    rw [mixedEval_single, mixedEval_single, map_mul, map_mul, map_prod]
    simp only [map_pow, RingHom.comp_apply]
    have ht := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) t e.2)
    rw [← ht]
    rfl

private theorem mixedEval_jet_pow [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar A p] (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ)
    (ε : Option σ → A) (hτ : (τ : A) = algebraMap B A (t : B) + ε none)
    (hε : ∀ i, ε i ^ p ^ u = 0) (f : Mixed σ K) :
    (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) ^ p ^ u =
      algebraMap B A ((mixedEval φ v t f) ^ p ^ u) := by
  let T := iterateFrobenius A p u
  rw [map_pow (algebraMap B A)]
  change T (mixedEval _ _ _ _) = T (algebraMap B A (mixedEval φ v t f))
  rw [mixedEval_map, mixedEval_map φ (algebraMap B A), mixedEval_map]
  congr 2
  · funext i
    change (algebraMap B A (v i) + ε (some i)) ^ p ^ u = (algebraMap B A (v i)) ^ p ^ u
    rw [add_pow_expChar_pow, hε, add_zero]
  · apply Units.ext
    change (τ : A) ^ p ^ u = (algebraMap B A (t : B)) ^ p ^ u
    rw [hτ, add_pow_expChar_pow, hε, add_zero]

/-- The ambient top coefficient after jet evaluation is the Frobenius power of the
point evaluation of `Λ_q f`. The ordinary chart coordinates may vanish, and the base
parameter may have negative exponents. The nilpotents and the functional can belong
to any truncated algebra satisfying the monomial basis identities. -/
theorem ambient_top_jet [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar K p] [PerfectRing K p] [ExpChar B p] [ExpChar A p]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ) (ε : Option σ → A)
    (hτ : (τ : A) = algebraMap B A (t : B) + ε none) (hε : ∀ i, ε i ^ p ^ u = 0)
    (top : A →ₗ[B] B) (hbasis : ∀ b : Option σ → ℕ, (∀ i, b i ≤ p ^ u - 1) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => p ^ u - 1) then 1 else 0) (f : Mixed σ K) :
    ∃ g : Mixed σ K, mixedToLaurent g = ambientCartier p u (mixedToLaurent f) ∧
      top (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) =
        (mixedEval φ v t g) ^ p ^ u := by
  classical
  let q := p ^ u
  have hq : 0 < q := expChar_pow_pos K p u
  let jet := mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ
  let point := mixedEval φ v t
  change ∃ g : Mixed σ K, _ ∧ top (jet f) = (point g) ^ q
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [ambientCartier_zero], by simp [zero_pow hq.ne']⟩
  | add f h hf hh =>
    obtain ⟨g, hg, ht⟩ := hf
    obtain ⟨k, hk, hu⟩ := hh
    exact ⟨g + k, by rw [map_add, map_add, ambientCartier_add, hg, hk],
      by rw [map_add, map_add, ht, hu, map_add, add_pow_expChar_pow (p := p)]⟩
  | single e c =>
    let d : (σ → ℕ) × ℤ := (fun i => e.1 i / q, e.2 / q)
    let r : Option σ → ℕ := fun i => i.elim (e.2 % q).toNat (fun k => e.1 k % q)
    let m : (σ → ℕ) × ℤ := (fun i => r (some i), r none)
    let D : Mixed σ K := AddMonoidAlgebra.single d ((iterateFrobeniusEquiv K p u).symm c)
    let M : Mixed σ K := AddMonoidAlgebra.single m 1
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hrt : (r none : ℤ) = e.2 % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
    have hr (i : Option σ) : r i < q := by
      cases i with
      | none =>
        exact_mod_cast hrt.trans_lt (Int.emod_lt_of_pos _ hq')
      | some k => exact Nat.mod_lt _ hq
    have hfact : D ^ q * M = AddMonoidAlgebra.single e c := by
      rw [show D = AddMonoidAlgebra.single d _ by rfl, AddMonoidAlgebra.single_pow,
        show M = AddMonoidAlgebra.single m _ by rfl, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      · apply Prod.ext
        · funext i
          change q • (e.1 i / q) + e.1 i % q = e.1 i
          rw [nsmul_eq_mul, add_comm]
          exact Nat.mod_add_div (e.1 i) q
        · change q • (e.2 / (q : ℤ)) + (r none : ℤ) = e.2
          rw [nsmul_eq_mul, hrt, Int.mul_ediv_add_emod]
      · exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
    have hindex : mixedIndex m = fun i => (r i : ℤ) := by funext i; cases i <;> rfl
    have hM : ambientCartier p u (mixedToLaurent M) =
        if r = (fun _ => q - 1) then 1 else 0 := by
      change ambientCartier p u (mixedToLaurent (AddMonoidAlgebra.single m 1)) = _
      rw [mixedToLaurent_single, hindex]
      rw [ambientCartier_reduced_single p u r hr]
      dsimp only [q]
      split_ifs <;> rfl
    have htop : top (jet M) = if r = (fun _ => q - 1) then 1 else 0 := by
      have heval : jet M =
          ∏ i : Option σ, (algebraMap B A (i.elim (t : B) v) + ε i) ^ r i := by
        rw [Fintype.prod_option, show jet M = _ from mixedEval_single _ _ _ m (1 : K)]
        simp only [map_one, one_mul]
        change (↑(τ ^ (r none : ℤ)) : A) * _ = (algebraMap B A (t : B) + ε none) ^ r none * _
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hτ]
        rfl
      rw [heval, jet_top_translate _ top _ ε hbasis r (fun i => Nat.le_sub_one_of_lt (hr i))]
    rw [← hfact, map_mul, map_pow, ambientCartier_pow_mul, hM, map_mul, map_pow,
      mixedEval_jet_pow p u φ v t τ ε hτ hε D, ← Algebra.smul_def, map_smul, htop, smul_eq_mul]
    by_cases h : r = (fun _ => q - 1)
    · exact ⟨D, by simp [h], by simp [h, point, q]⟩
    · exact ⟨0, by simp [h], by simp [h, zero_pow hq.ne']⟩

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsBasis
section
/-!
# Coordinates of the finite test space

Each test coordinate consists of a ground-field basis element and an actual Laurent
monomial in the box of §10.2. A coefficient of (10.3) in this basis is one entry of
the matrix in (10.1). The matrix depends linearly on the scalar of the input monomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E k : Type*} [Field E] [Field k] [Algebra k E] [Fintype σ] [Fintype ι] [Fintype β]

/-- The basis labels in (10.1), consisting of a constant basis label and a box exponent. -/
abbrev Index (β σ : Type*) (H : ℕ) := β × {e : Exponent σ // InBox H e}

/-- The test with a given basis scalar and monomial exponent. -/
noncomputable def test (B : Basis β k E) {H : ℕ} (i : Index β σ H) : Laurent σ E :=
  AddMonoidAlgebra.single i.2.val (B i.1)

/-- A supported Laurent polynomial is the sum of its single monomials over the finite box. -/
theorem sum_box_single (H : ℕ) (f : Laurent σ E)
    (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    ∑ i : {e : Exponent σ // InBox H e}, AddMonoidAlgebra.single i.val (f.coeff i.val) = f := by
  classical
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext e
  simp only [AddMonoidAlgebra.coeffEquiv_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  by_cases he : InBox H e
  · rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp
    · intro j _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
    · simp
  · have hz : f.coeff e = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hs e h))
    rw [hz]
    apply Finset.sum_eq_zero
    intro j _
    exact Finsupp.single_eq_of_ne (fun h => he (h.symm ▸ j.property))

/-- The box-indexed pin vector of a linear functional. -/
noncomputable def pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k) : Index β σ H → k :=
  fun i => ℓ (test B i)

/-- The dual pairing of the prime-field coordinates with the pin vector recovers the
functional on any Laurent polynomial supported in the box. -/
theorem coordinates_pair (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    (∑ i : Index β σ H, B.repr (f.coeff i.2.val) i.1 * pin B H ℓ i) = ℓ f := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ e : {e : Exponent σ // InBox H e}, ℓ (AddMonoidAlgebra.single e.val (f.coeff e.val)) := by
      apply Finset.sum_congr rfl
      intro e _
      let L := ℓ.comp (AddMonoidAlgebra.lsingle (R := k) e.val)
      have h := congrArg L (B.sum_repr (f.coeff e.val))
      simpa only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
        AddMonoidAlgebra.lsingle_apply, pin, test] using h
    _ = _ := by rw [← map_sum, sum_box_single H f hs]

/-- Prime-field-linear dependence of the entire matrix on the monomial scalar.
Each row is the coefficient vector of (10.3). -/
noncomputable def weights (B : Basis β k E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (μ : Exponent σ) :
    E →ₗ[k] Matrix (Index β σ H) (Index β σ H) k where
  toFun a i j := B.repr ((rowPolynomial q hq g root a (B i.1) i.2.val μ).coeff j.2.val) j.1
  map_add' a b := by
    ext i j
    simp only [rowPolynomial_coeff, add_mul, map_add, Finsupp.add_apply]
    rfl
  map_smul' r a := by
    ext i j
    simp only [rowPolynomial_coeff, smul_mul_assoc, map_smul, Finsupp.smul_apply]
    rfl

/-- Multiplication by the concrete coefficient matrix evaluates each transformed basis test. -/
theorem weights_mul_pin (B : Basis β k E) (L q : ℕ) (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a : E)
    (μ : Exponent σ) (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (ℓ : Laurent σ E →ₗ[k] k) :
    let H := radius L (∑ t, (g t).totalDegree)
    weights B H q (by omega) g root μ a *ᵥ pin B H ℓ =
      fun i => ℓ (rowPolynomial q (by omega) g root a (B i.1) i.2.val μ) := by
  funext i
  apply coordinates_pair
  exact fun _ he => row_supported hq g root a (B i.1) i.2.val μ i.2.property hμt hμ he

/-- One nonzero test supported in the box suffices for nonvanishing of the concrete pin. -/
theorem exists_nonzero_pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) (hne : ℓ f ≠ 0) :
    ∃ i, pin B H ℓ i ≠ 0 := by
  by_contra! h
  apply hne
  rw [← coordinates_pair B H ℓ f hs]
  simp [h]

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsEval
section
/-!
# Branch evaluation of the finite test space

The coordinate functions may vanish on the branch. Only the parameter has an inverse.
Restriction from the full Laurent exponent array to the mixed chart therefore discards
terms with a negative polynomial-coordinate exponent. Every Laurent array used in the
pins lies in the chart, where evaluation is multiplicative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox
open scoped BigOperators Classical

variable {σ E A : Type*} [CommSemiring E]

/-- The Laurent coefficient array is polynomial in all the non-parameter coordinates. -/
def chartSupported (f : Laurent σ E) : Prop := ∀ d ∈ f.coeff.support, ∀ i, 0 ≤ d (some i)

private theorem mixedIndex_injective : Function.Injective (mixedIndex (σ := σ)) := by
  intro e d h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- Retain exactly the coefficients indexed by the mixed chart monomials. -/
noncomputable def restrictChart : Laurent σ E →+ Mixed σ E :=
  AddMonoidAlgebra.comapDomainAddMonoidHom mixedIndex mixedIndex_injective

/-- Restriction is a left inverse to the embedding of the mixed chart. -/
theorem restrictChart_embed (f : Mixed σ E) : restrictChart (mixedToLaurent f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  exact Finsupp.comapDomain_mapDomain mixedIndex mixedIndex_injective f.coeff

/-- Reembedding a chart-supported coefficient array recovers all of it. -/
theorem embed_restrictChart (f : Laurent σ E) (hf : chartSupported f) :
    mixedToLaurent (restrictChart f) = f := by
  apply AddMonoidAlgebra.mapDomain_comapDomain (hf := mixedIndex_injective)
  intro d hd
  refine ⟨(fun i => (d (some i)).toNat, d none), ?_⟩
  funext i
  cases i with
  | none => rfl
  | some i => exact Int.toNat_of_nonneg (hf d hd i)

/-- A single monomial with nonnegative polynomial coordinates belongs to the chart. -/
theorem chartSupported_single (d : Exponent σ) (a : E) (hd : ∀ i, 0 ≤ d (some i)) :
    chartSupported (AddMonoidAlgebra.single d a) := by
  intro e he
  have : e = d := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  rwa [this]

/-- The embedded chart has no negative exponents in its polynomial coordinates. -/
theorem chartSupported_embed (f : Mixed σ E) : chartSupported (mixedToLaurent f) := by
  intro d hd
  change d ∈ (f.coeff.mapDomain mixedIndex).support at hd
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
  exact fun i => Int.natCast_nonneg (e.1 i)

variable [Fintype σ]

/-- The additive extension of mixed-chart evaluation to signed exponent arrays. -/
noncomputable def evaluate {F : Type*} [CommRing F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) : Laurent σ F →+ A :=
  (mixedEval φ x t).toAddMonoidHom.comp restrictChart

/-- Evaluation of an embedded chart polynomial is its ordinary mixed evaluation. -/
theorem evaluate_embed {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f : Mixed σ F) :
    evaluate φ x t (mixedToLaurent f) = mixedEval φ x t f := by
  change mixedEval φ x t (restrictChart (mixedToLaurent f)) = _
  rw [restrictChart_embed]

/-- The monomial value of the basis test, allowing a negative time exponent. -/
theorem evaluate_test {k F β : Type*} [Field k] [Field F] [Algebra k F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) (B : Module.Basis β k F)
    {H : ℕ} (i : Index β σ H) :
    evaluate φ x t (test B i) = φ (B i.1) *
      ((↑(t ^ i.2.val none) : A) * ∏ s, x s ^ (i.2.val (some s)).toNat) := by
  let d : (σ → ℕ) × ℤ := (fun s => (i.2.val (some s)).toNat, i.2.val none)
  have hd : mixedIndex d = i.2.val := by
    funext j
    cases j with
    | none => rfl
    | some s => exact Int.toNat_of_nonneg (i.2.property.2 s).1
  change evaluate φ x t (AddMonoidAlgebra.single i.2.val (B i.1)) = _
  rw [← hd, ← mixedToLaurent_single, evaluate_embed, mixedEval_single]
  rfl

/-- The extended evaluation is multiplicative on the actual chart. -/
theorem evaluate_mul {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f g : Laurent σ F) (hf : chartSupported f) (hg : chartSupported g) :
    evaluate φ x t (f * g) = evaluate φ x t f * evaluate φ x t g := by
  conv_lhs => rw [← embed_restrictChart f hf, ← embed_restrictChart g hg, ← map_mul]
  rw [evaluate_embed, map_mul]
  rfl

omit [Fintype σ] in
/-- The output of the box test extraction has nonnegative polynomial coordinates. -/
theorem chartSupported_extracted_test {ι F : Type*} [Fintype ι] [CommSemiring F]
    (L q : ℕ) (hq : 2 ≤ q) (g : ι → MvPolynomial (Option σ) F) (root : F →+* F)
    (b : F) (e : Exponent σ) (he : InBox (radius L (∑ i, (g i).totalDegree)) e) :
    chartSupported (extract q (by omega) root (AddMonoidAlgebra.single e b * equationProduct q g)) := by
  intro d hd i
  have hrow : d ∈ (rowPolynomial q (by omega) g root 1 b e 0).coeff.support := by
    change d ∈ ((1 : Laurent σ F) * extract q (by omega) root
      (AddMonoidAlgebra.single e b * equationProduct q g)).coeff.support
    simpa only [one_mul] using hd
  exact ((row_supported hq g root 1 b e 0 he rfl (fun _ => ⟨le_rfl, Int.natCast_nonneg _⟩)
    hrow).2 i).1

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueLaurent
section
/-! # Cartier extraction at a branch

Section 10 of *An explicit VNP family requires superpolynomial border circuit size
over every field* works in a completion κ((s)). We represent a differential
η = f(s) ds by its Laurent coefficient series f(s).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

private theorem frobenius_shift (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) :
    D ^ p ^ u =
      single ((p ^ u : ℕ) * D.order : ℤ) 1 *
      ofPowerSeries ℤ K (PowerSeries.map (iterateFrobenius K p u)
        (PowerSeries.expand (p ^ u) (expChar_pow_pos K p u).ne' D.powerSeriesPart)) := by
  rw [PowerSeries.map_iterateFrobenius_expand p (expChar_pos K p).ne', map_pow,
    ← one_pow (p ^ u) (M := K), ← nsmul_eq_mul, ← single_pow, ← mul_pow]
  congr 1
  exact D.single_order_mul_powerSeriesPart.symm

/-- Frobenius raises the coefficient to the same power and multiplies its index by that power. -/
theorem coeff_pow_frobenius_mul (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ) :
    (D ^ p ^ u).coeff ((p ^ u : ℕ) * i) = D.coeff i ^ p ^ u := by
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  by_cases h : i < D.order
  · rw [coeff_eq_zero_of_lt_order h, zero_pow hq.ne', coeff_eq_zero_of_lt_order]
    rw [order_pow, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left h hq'
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = D.order + k := ⟨(i - D.order).toNat, by omega⟩
    rw [hk, frobenius_shift p u D, coeff_single_mul, one_mul,
      show ((p ^ u : ℕ) : ℤ) * (D.order + k) - (p ^ u : ℕ) * D.order =
        (↑((p ^ u) * k) : ℤ) by push_cast; ring, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, LaurentSeries.powerSeriesPart_coeff]
    rfl

/-- All other Laurent coefficients of a Frobenius power vanish. -/
theorem coeff_pow_frobenius_of_not_dvd (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ)
    (hi : ¬ ((p ^ u : ℕ) : ℤ) ∣ i) : (D ^ p ^ u).coeff i = 0 := by
  by_cases h : i < ((p ^ u : ℕ) : ℤ) * D.order
  · apply coeff_eq_zero_of_lt_order
    simpa [order_pow, nsmul_eq_mul] using h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i - ((p ^ u : ℕ) : ℤ) * D.order = k :=
      ⟨(i - ((p ^ u : ℕ) : ℤ) * D.order).toNat, by omega⟩
    have hd : ¬ p ^ u ∣ k := by
      intro hd
      apply hi
      rw [← sub_add_cancel i (((p ^ u : ℕ) : ℤ) * D.order), hk]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hd) (dvd_mul_right _ _)
    rw [frobenius_shift p u D, coeff_single_mul, one_mul, hk, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _ hd, map_zero]



variable (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Cartier operator on the coefficients of differentials in κ((s)) ds, for q = pᵘ. -/
noncomputable def cartier (η : LaurentSeries K) : LaurentSeries K :=
  ofSuppBddBelow (fun i : ℤ => (iterateFrobeniusEquiv K p u).symm
    (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1))) <| by
    refine ⟨min 0 η.order - 1, fun i hi => ?_⟩
    contrapose! hi
    rw [Function.notMem_support, coeff_eq_zero_of_lt_order, map_zero]
    have hq : (1 : ℤ) ≤ ((p ^ u : ℕ) : ℤ) := by exact_mod_cast expChar_pow_pos K p u
    have hi' : i + 1 ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) hi', min_le_right 0 η.order]

/-- The coefficient of sⁱ in the extracted differential. -/
theorem cartier_coeff (η : LaurentSeries K) (i : ℤ) :
    (cartier p u η).coeff i = (iterateFrobeniusEquiv K p u).symm
      (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1)) := rfl

/-- Residue of the differential η(s) ds at the chosen uniformizer. -/
def res (η : LaurentSeries K) : K := η.coeff (-1)

/-- Cartier extracts the inverse Frobenius of the residue. -/
theorem res_cartier (η : LaurentSeries K) :
    res (cartier p u η) = (iterateFrobeniusEquiv K p u).symm (res η) := by
  simp [res, cartier_coeff]

/-- Multiplication by a q-th power before Cartier becomes ordinary multiplication after it. -/
theorem cartier_pow_mul (D η : LaurentSeries K) :
    cartier p u (D ^ p ^ u * η) = D * cartier p u η := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  let j : ℤ := q * k + q - 1
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (expChar_pow_pos K p u).ne'
  let e := iterateFrobeniusEquiv K p u
  apply e.injective
  change e (e.symm ((D ^ p ^ u * η).coeff j)) = e ((D * cartier p u η).coeff k)
  rw [e.apply_symm_apply, coeff_mul, coeff_mul, map_sum]
  symm
  have indexEq {a b : ℤ} (hab : a + b = k) :
      j - q * a = q * b + q - 1 := by dsimp [j]; rw [← hab]; ring
  have leftDiv {a : ℤ} (h : (D ^ p ^ u).coeff a ≠ 0) : q ∣ a :=
    by_contra fun hn => h (coeff_pow_frobenius_of_not_dvd p u D a hn)
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (q * ab.1, j - q * ab.1))
    (fun ab : ℤ × ℤ => (ab.1 / q, k - ab.1 / q))
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, hk⟩ := hab
    rw [coeff_pow_frobenius_mul, indexEq hk]
    exact ⟨pow_ne_zero _ ha, fun hz => hb (by rw [cartier_coeff, hz, map_zero]), by
      dsimp [j]; rw [← hk]; ring⟩
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, h⟩ := hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ha)
    have hkb : q * (k - a / q) + q - 1 = b := by
      dsimp [j] at h
      rw [mul_sub, hqa]
      omega
    refine ⟨?_, ?_, by omega⟩
    · rw [← hqa, coeff_pow_frobenius_mul] at ha
      exact fun hz => ha (by rw [hz, zero_pow (expChar_pow_pos K p u).ne'])
    · rw [cartier_coeff, hkb]
      simpa only [map_zero] using e.symm.injective.ne hb
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    simp only [Int.mul_ediv_cancel_left _ hq, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, _, h⟩ := Finset.mem_antidiagonal.mp hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ((mem_support _ _).mp ha))
    simp only [hqa, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    rw [map_mul, coeff_pow_frobenius_mul, indexEq hk, cartier_coeff]
    change D.coeff a ^ p ^ u * e (e.symm _) = _
    rw [e.apply_symm_apply]

omit [PerfectRing K p] in
/-- If A is regular, its nonconstant part vanishes to positive order. Raising it to
q cancels every pole of the test of order at most q, even when the monomials
which sum to A individually have poles. -/
theorem res_pow_mul_of_regular (A η : LaurentSeries K) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    res (A ^ p ^ u * η) = A.coeff 0 ^ p ^ u * res η := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  let z := A.coeff 0
  let d := A - C z
  have hq := expChar_pow_pos K p u
  have cancel : res (d ^ p ^ u * η) = 0 := by
    by_cases hd : d = 0
    · simp [hd, res, zero_pow hq.ne']
    by_cases he : η = 0
    · simp [he, res]
    have hpos : 1 ≤ d.order := by
      apply (le_order_iff_forall hd).mpr
      intro j hj
      change (A - C z).coeff j = 0
      rw [coeff_sub, C_apply]
      rcases eq_or_lt_of_le (show j ≤ 0 by omega) with rfl | hj'
      · simp [z]
      · rw [coeff_eq_zero_of_lt_order (hj'.trans_le hA), coeff_single_of_ne hj'.ne, sub_zero]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul (pow_ne_zero _ hd) he, order_pow, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hpos
      (show 0 ≤ ((p ^ u : ℕ) : ℤ) from Int.natCast_nonneg _)
    linarith
  have hr := sub_pow_expChar_pow (p := p) A (C z) u
  change (d ^ p ^ u * η).coeff (-1) = 0 at cancel
  rw [show d ^ p ^ u = A ^ p ^ u - C (z ^ p ^ u) by simpa [d] using hr,
    sub_mul, coeff_sub, C_apply, coeff_single_mul] at cancel
  simpa only [res, sub_zero, z] using sub_eq_zero.mp cancel

/-- Absolute trace of the Laurent residue, the functional used for the pins. -/
noncomputable def tracedRes [Algebra (ZMod p) K] (η : LaurentSeries K) : ZMod p :=
  Algebra.trace (ZMod p) K (res η)

/-- Absolute trace is invariant under the inverse coefficient Frobenius. -/
theorem tracedRes_cartier [Algebra (ZMod p) K] (η : LaurentSeries K) :
    tracedRes p (cartier p u η) = tracedRes p η := by
  rw [tracedRes, res_cartier, tracedRes]
  let e := (iterateFrobeniusEquiv K p u).symm
  have he : ∀ x : ZMod p, e (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x :=
    DFunLike.congr_fun (RingHom.ext_zmod (e.toRingHom.comp (algebraMap _ _)) (algebraMap _ _))
  exact Algebra.trace_eq_of_algEquiv (AlgEquiv.ofRingEquiv he) (res η)

/-- In the prime field the complete regular sum acts on every traced residue test
by its special value. This is the scalar equality behind (10.1). -/
theorem tracedRes_mul_cartier_of_regular [Algebra (ZMod p) K] (A η : LaurentSeries K)
    (z : ZMod p) (hz : A.coeff 0 = algebraMap (ZMod p) K z) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    tracedRes p (A * cartier p u η) = z * tracedRes p η := by
  rw [← cartier_pow_mul, tracedRes_cartier, tracedRes, res_pow_mul_of_regular p u A η hA hη, hz]
  have hpow : (algebraMap (ZMod p) K z) ^ p ^ u = algebraMap (ZMod p) K z :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((iterateFrobenius K p u).comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)) z
  rw [hpow, ← Algebra.smul_def, map_smul, smul_eq_mul, tracedRes]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueLaurentJet
section
/-! # Frobenius coordinates and truncated Taylor evaluation

Grouping all integer exponents modulo q = pᵘ gives a basis of κ((s)) over
its q-th powers. The truncated Taylor evaluation sends s to s + δ and keeps
all q-th powers fixed, for δᵠ = 0. This includes series with poles at s = 0.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Laurent uniformizer s. -/
noncomputable def parameter (K : Type*) [Field K] : LaurentSeries K := single 1 1

private theorem parameter_pow (r : ℕ) : parameter K ^ r = single (r : ℤ) 1 := by
  simp [parameter, single_pow]

/-- The q-th roots of the coefficients in a fixed exponent class r modulo q. -/
noncomputable def sectionSeries (r : ℕ) (D : LaurentSeries K) : LaurentSeries K :=
  cartier p u (single (((p ^ u : ℕ) : ℤ) - 1 - r) 1 * D)

/-- Laurent coefficient formula for a Frobenius coordinate. -/
theorem sectionSeries_coeff (r : ℕ) (D : LaurentSeries K) (k : ℤ) :
    (sectionSeries p u r D).coeff k =
      (iterateFrobeniusEquiv K p u).symm (D.coeff ((p ^ u : ℕ) * k + r)) := by
  rw [sectionSeries, cartier_coeff, coeff_single_mul, one_mul]
  congr 2
  ring

private theorem sectionSeries_add (r : ℕ) (D E : LaurentSeries K) :
    sectionSeries p u r (D + E) = sectionSeries p u r D + sectionSeries p u r E := by
  ext k
  simp only [sectionSeries_coeff, coeff_add, map_add]

private theorem sectionSeries_zero (r : ℕ) : sectionSeries p u r (0 : LaurentSeries K) = 0 := by
  ext k
  simp only [sectionSeries_coeff, coeff_zero, map_zero]

omit [ExpChar K p] [PerfectRing K p] in
private theorem section_term_coeff (r : ℕ) (U : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * U ^ p ^ u).coeff k = (U ^ p ^ u).coeff (k - r) := by
  rw [parameter_pow, coeff_single_mul, one_mul]

omit [PerfectRing K p] in
private theorem section_term_other (r : ℕ) (U : LaurentSeries K) (k : ℤ)
    (hr : r < p ^ u) (hk : k % (p ^ u : ℕ) ≠ r) :
    (parameter K ^ r * U ^ p ^ u).coeff k = 0 := by
  rw [section_term_coeff]
  apply coeff_pow_frobenius_of_not_dvd
  rintro ⟨a, ha⟩
  apply hk
  rw [show k = r + (p ^ u : ℕ) * a by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr)]

/-- Unique reconstruction of a Laurent series from all its q Frobenius coordinates. -/
theorem sum_sections (D : LaurentSeries K) :
    ∑ r ∈ Finset.range (p ^ u), parameter K ^ r * sectionSeries p u r D ^ p ^ u = D := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast expChar_pow_pos K p u
  let r := (k % q).toNat
  have hr : (r : ℤ) = k % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hr' : r < p ^ u := by
    exact_mod_cast (show (r : ℤ) < ((p ^ u : ℕ) : ℤ) from hr.trans_lt (Int.emod_lt_of_pos _ hq))
  rw [coeff_sum, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr')]
  · rw [section_term_coeff, hr]
    have hkr : q * (k / q) + k % q = k := Int.mul_ediv_add_emod k q
    rw [show k - k % q = q * (k / q) by omega, coeff_pow_frobenius_mul, sectionSeries_coeff,
      hr, hkr]
    exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
  · intro b hb hbr
    apply section_term_other p u b _ k (Finset.mem_range.mp hb)
    rw [← hr]
    exact_mod_cast hbr.symm

private theorem section_coordinate (r i : ℕ) (hr : r < p ^ u) (hi : i < p ^ u)
    (U : LaurentSeries K) :
    sectionSeries p u i (parameter K ^ r * U ^ p ^ u) = if i = r then U else 0 := by
  ext k
  rw [sectionSeries_coeff]
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl, section_term_coeff, add_sub_cancel_right, coeff_pow_frobenius_mul]
    exact (iterateFrobeniusEquiv K p u).symm_apply_apply _
  · rw [ite_eq_right h, section_term_other p u r U _ hr, map_zero, coeff_zero]
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast hi)]
    exact_mod_cast h

/-- The last Frobenius coordinate is exactly the Cartier operator on differentials. -/
theorem section_last (D : LaurentSeries K) :
    sectionSeries p u (p ^ u - 1) D = cartier p u D := by
  ext k
  rw [sectionSeries_coeff, cartier_coeff, Nat.cast_sub (expChar_pow_pos K p u), Nat.cast_one]
  congr 2
  ring


variable {R : Type*} [CommRing R]

/-- Evaluation of the Frobenius expansion at v in a coefficient algebra. -/
noncomputable def jetAdd (f : LaurentSeries K →+* R) (v : R) : LaurentSeries K →+ R where
  toFun D := ∑ r ∈ Finset.range (p ^ u), v ^ r * f (sectionSeries p u r D ^ p ^ u)
  map_zero' := by simp [sectionSeries_zero, zero_pow (expChar_pow_pos K p u).ne']
  map_add' D E := by
    have : ExpChar (LaurentSeries K) p :=
      expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
    simp only [sectionSeries_add, add_pow_expChar_pow, map_add, mul_add, Finset.sum_add_distrib]

private theorem jetAdd_term (f : LaurentSeries K →+* R) (v : R)
    (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  change ∑ i ∈ Finset.range _, _ = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, mul_zero]

private theorem jetAdd_term_any (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  let q := p ^ u
  let a := r / q
  let b := r % q
  have hr : b + q * a = r := Nat.mod_add_div _ _
  have hrem : b < q := Nat.mod_lt _ (expChar_pow_pos K p u)
  have rewriteTerm : parameter K ^ r * U ^ q =
      parameter K ^ b * (parameter K ^ a * U) ^ q := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.mul_comm a q, hr]
  rw [rewriteTerm, jetAdd_term p u f v b hrem, mul_pow, map_mul, ← mul_assoc, ← pow_mul,
    Nat.mul_comm a q, pow_mul, map_pow, ← hv, ← pow_mul, ← pow_add, hr]

/-- Frobenius coordinates define a ring homomorphism whenever the new parameter has
the same q-th power as the original one. -/
noncomputable def jetHom (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) : LaurentSeries K →+* R where
  __ := jetAdd p u f v
  map_one' := by
    change jetAdd p u f v 1 = 1
    simpa only [pow_zero, one_mul, one_pow, map_one] using
      jetAdd_term p u f v 0 (expChar_pow_pos K p u) 1
  map_mul' D E := by
    change jetAdd p u f v (D * E) = jetAdd p u f v D * jetAdd p u f v E
    let q := p ^ u
    let term (i : ℕ) (U : LaurentSeries K) := parameter K ^ i * U ^ q
    have hterm (i j : ℕ) (U V : LaurentSeries K) :
        jetAdd p u f v (term i U * term j V) =
          jetAdd p u f v (term i U) * jetAdd p u f v (term j V) := by
      change jetAdd p u f v (parameter K ^ i * U ^ q * (parameter K ^ j * V ^ q)) = _
      rw [mul_mul_mul_comm, ← pow_add, ← mul_pow, jetAdd_term_any p u f v hv]
      change v ^ (i + j) * f ((U * V) ^ q) =
        jetAdd p u f v (parameter K ^ i * U ^ q) * jetAdd p u f v (parameter K ^ j * V ^ q)
      rw [jetAdd_term_any p u f v hv, jetAdd_term_any p u f v hv, pow_add, mul_pow,
        map_mul, mul_mul_mul_comm]
    conv => lhs; rw [← sum_sections p u D, ← sum_sections p u E]
    conv => rhs; rw [← sum_sections p u D, ← sum_sections p u E]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm j i _ _

/-- On a monomial times a q-th power, the jet substitutes v for s and leaves the
q-th power in the coefficient ring. -/
theorem jetHom_term (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetHom p u f v hv (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) :=
  jetAdd_term_any p u f v hv r U

/-- Evaluating s + δ for a nilpotent infinitesimal δ of order at most q. -/
noncomputable def taylorJet [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) : LaurentSeries K →+* R :=
  jetHom p u f (f (parameter K) + δ) <| by rw [add_pow_expChar_pow, hδ, add_zero, map_pow]


/-- Polynomial of degree less than q representing the truncated Taylor expansion. -/
noncomputable def jetPolynomial (D : LaurentSeries K) : Polynomial (LaurentSeries K) :=
  ∑ r ∈ Finset.range (p ^ u),
    Polynomial.C (sectionSeries p u r D ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r

/-- The Taylor representative of a single Frobenius-basis term. -/
theorem jetPolynomial_term (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetPolynomial p u (parameter K ^ r * U ^ p ^ u) =
      Polynomial.C (U ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r := by
  rw [jetPolynomial, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, zero_mul]

/-- Evaluating the representative at a nilpotent element gives the Taylor homomorphism. -/
theorem eval_jetPolynomial [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).eval₂ f δ = taylorJet p u f δ hδ D := by
  change (jetPolynomial p u D).eval₂ f δ =
    ∑ r ∈ Finset.range (p ^ u), (f (parameter K) + δ) ^ r * f (sectionSeries p u r D ^ p ^ u)
  simp only [jetPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, mul_comm]

/-- The coefficient of the last surviving Taylor term, u^(q−1), is the q-th power
of the Laurent coefficient series of the Cartier differential. -/
theorem jetPolynomial_top_coeff (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff (p ^ u - 1) = cartier p u D ^ p ^ u := by
  classical
  have hq := expChar_pow_pos K p u
  rw [jetPolynomial, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem (p ^ u - 1) (Finset.mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, section_last]
    simp
  · intro i hi hne
    have hlt : i < p ^ u - 1 := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hlt]
    simp

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePins
section
/-!
# The matrix eigenvector identity at a Laurent branch

The functional in Lemma 10.1 takes absolute trace of the residue after multiplying
by the test differential. The local input to the matrix construction is exactly
the curve-coordinate Cartier identity (10.2) and the bound on the poles of the tests.
The regularity requirement is on the complete polynomial sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]
variable (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
variable (η₀ : LaurentSeries κ)

/-- Absolute trace of residue as an additive map on the branch. -/
noncomputable def traceResidueHom : LaurentSeries κ →+ ZMod p :=
  (Algebra.trace (ZMod p) κ).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom (-1))

/-- The prime-field functional on the Laurent arrays used as finite tests. -/
noncomputable def testFunctional : Laurent σ E →ₗ[ZMod p] ZMod p :=
  ((traceResidueHom p).comp ((AddMonoidHom.mulRight η₀).comp (evaluate φ x t))).toZModLinearMap p

/-- Definition of the pin functional in the branch coordinate. -/
theorem testFunctional_apply (f : Laurent σ E) :
    testFunctional p φ x t η₀ f = tracedRes p (evaluate φ x t f * η₀) := rfl

variable [CharP κ p] [PerfectRing κ p]

/-- Compatibility (10.2) at one Frobenius power for the actual mixed coordinate algebra. -/
def CartierCompatibility (u : ℕ) (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) : Prop :=
  ∀ f : Mixed σ E,
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (mixedEval φ x t f * η₀)

omit [Algebra (ZMod p) E] [Algebra (ZMod p) κ] in
private theorem compatibility_of_supported (u : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (root : E →+* E) (h : CartierCompatibility p φ x t η₀ u g root)
    (f : Laurent σ E) (hf : chartSupported f) :
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (evaluate φ x t f * η₀) := by
  have h' := h (restrictChart f)
  rwa [embed_restrictChart f hf] at h'

/-- The rows of (10.3) act on the traced residue pin as multiplication by the residue of
the complete regular polynomial, proving the eigenvector calculation of (10.1). -/
theorem eigenvector (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : Laurent σ E) (z : ZMod p)
    (hμ : ∀ μ ∈ A.coeff.support, μ none = 0 ∧ ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (hregular : 0 ≤ (evaluate φ x t A).order)
    (hvalue : (evaluate φ x t A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.coeff.support, weights B H (p ^ u) (by omega) g root μ (A.coeff μ)) *ᵥ Ω =
      z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let ℓ := testFunctional p φ x t η₀
  funext i
  let η := evaluate φ x t (test B i) * η₀
  have hi : chartSupported (test B i) :=
    chartSupported_single i.2.val (B i.1) fun j => (i.2.property.2 j).1
  have row (μ : Exponent σ) (hmem : μ ∈ A.coeff.support) :
      (weights B H (p ^ u) (by omega) g root μ (A.coeff μ) *ᵥ pin B H ℓ) i =
        traceResidueHom p (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) := by
    obtain ⟨ht, hpos⟩ := hμ μ hmem
    rw [weights_mul_pin B L (p ^ u) hq g root (A.coeff μ) μ ht hpos ℓ]
    change tracedRes p (evaluate φ x t (AddMonoidAlgebra.single μ (A.coeff μ) *
      extract (p ^ u) (by omega) root (test B i * equationProduct (p ^ u) g)) * η₀) = _
    have hTest : chartSupported (extract (p ^ u) (by omega) root
        (test B i * equationProduct (p ^ u) g)) :=
      chartSupported_extracted_test L _ hq g root (B i.1) i.2.val i.2.property
    rw [evaluate_mul φ x t _ _ (chartSupported_single μ (A.coeff μ) (fun j => (hpos j).1))
      hTest, mul_assoc,
      compatibility_of_supported p φ x t η₀ u g root hCartier (test B i) hi]
    rfl
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  calc
    _ = ∑ μ ∈ A.coeff.support, traceResidueHom p
        (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) :=
      Finset.sum_congr rfl row
    _ = tracedRes p (evaluate φ x t A * cartier p u η) := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum]
      exact congrArg (fun f => traceResidueHom p (evaluate φ x t f * cartier p u η))
        (AddMonoidAlgebra.sum_coeff_single A)
    _ = _ := tracedRes_mul_cartier_of_regular p u _ η z hvalue hregular (hpole i)

/-- A trace-one polynomial test, of any initial degree, implies that a coordinate of
the fixed finite pin vector is nonzero. Only this proof chooses a larger Frobenius power. -/
theorem nonzero_of_trace_one (B : Basis β (ZMod p) E) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : ℕ → (E →+* E))
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g (root u))
    (f : Mixed σ E) (hf : tracedRes p (mixedEval φ x t f * η₀) = 1) :
    ∃ i, pin B (radius L (∑ j, (g j).totalDegree)) (testFunctional p φ x t η₀) i ≠ 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨u, hu, hbox⟩ := exists_large_extraction hp L g (mixedToLaurent f) (chartSupported_embed f)
  let f' := extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) (root u)
    (mixedToLaurent f * equationProduct (p ^ u) g)
  apply exists_nonzero_pin B _ _ f' (hbox (root u))
  rw [testFunctional_apply, show evaluate φ x t f' * η₀ = cartier p u (mixedEval φ x t f * η₀)
    from hCartier u hu f, tracedRes_cartier, hf]
  exact one_ne_zero

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueCartierIteration
section
/-!
# Iteration of the branch change-of-coordinates formula

Lemma 10.2 can be verified first for the characteristic power. At each successive
iteration, the pullout identity on the ambient chart adds the missing equation
powers. This gives exactly the exponent `p^u − 1` in every equation of the chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped LaurentSeries BigOperators

variable {σ ι E K : Type*} [Field E] [Field K]

/-- Two successive extractions on a branch have the product Frobenius power. -/
theorem branchCartier_comp (p u v : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p u (cartier p v D) = cartier p (u + v) D := by
  ext i
  simp only [cartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  simp only [pow_add, Nat.cast_mul]
  ring

/-- At the zeroth Frobenius iterate the Laurent polynomial coefficient operator is the identity. -/
theorem ambientCartier_iter_zero (p : ℕ) [ExpChar E p] [PerfectRing E p] (f : Laurent σ E) :
    ambientCartier p 0 f = f := by
  ext e
  rw [ambientCartier_coeff]
  apply (iterateFrobeniusEquiv E p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  congr 1
  funext i
  simp [sourceIndex]

/-- At the zeroth Frobenius iterate the Laurent series coefficient operator is the identity. -/
theorem branchCartier_iter_zero (p : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p 0 D = D := by
  ext i
  rw [cartier_coeff]
  apply (iterateFrobeniusEquiv K p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  simp

private theorem equationProduct_eq_pow [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) :
    equationProduct q g = (toLaurent (∏ i, g i)) ^ (q - 1) := by
  rw [equationProduct, Finset.prod_pow, map_pow]

/-- The two weights before two ambient extractions give precisely the equation product
for their combined exponent. -/
theorem ambientCartier_equations_comp [Fintype ι] (p u v : ℕ)
    [ExpChar E p] [PerfectRing E p] (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E) :
    ambientCartier p u (ambientCartier p v (f * equationProduct (p ^ v) g) *
      equationProduct (p ^ u) g) =
    ambientCartier p (u + v) (f * equationProduct (p ^ (u + v)) g) := by
  simp only [equationProduct_eq_pow]
  let G := toLaurent (∏ i, g i)
  let a := p ^ u - 1
  let b := p ^ v - 1
  change ambientCartier p u (ambientCartier p v (f * G^b) * G^a) =
    ambientCartier p (u + v) (f * G ^ (p ^ (u + v) - 1))
  have hexp : a * p ^ v + b = p ^ (u + v) - 1 := by
    have hu := expChar_pow_pos E p u
    have hv := expChar_pow_pos E p v
    have ha : a + 1 = p ^ u := Nat.sub_add_cancel hu
    have hb : b + 1 = p ^ v := Nat.sub_add_cancel hv
    rw [pow_add, ← ha, add_mul, one_mul]
    omega
  rw [mul_comm _ (G ^ a), ← ambientCartier_pow_mul, ambientCartier_comp, ← pow_mul, ← hexp,
    pow_add]
  ring_nf

/-- The characteristic-power case of (10.2) implies all positive iterates, for the same
branch differential, chart equations and coefficient embedding. -/
theorem branch_formula_iterate [Fintype σ] [Fintype ι] (p : ℕ)
    [ExpChar E p] [PerfectRing E p] [ExpChar K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) (f : Mixed σ E) : ∃ z : Mixed σ E,
      mixedToLaurent z = ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  induction u with
  | zero => exact ⟨f, by simp [equationProduct_eq_pow, ambientCartier_iter_zero],
      by rw [branchCartier_iter_zero]⟩
  | succ u ih =>
    obtain ⟨z, hpoly, hbranch⟩ := ih
    obtain ⟨w, hpol', hbranch'⟩ := step z
    refine ⟨w, ?_, ?_⟩
    · rw [hpol', hpoly, ambientCartier_equations_comp, Nat.add_comm 1 u]
    · rw [Nat.add_comm u 1, ← branchCartier_comp, hbranch, hbranch']

/-- The iterated formula supplies the change-of-coordinates input to the actual matrix pins. -/
theorem pin_compatibility_iterate [Fintype σ] [Fintype ι] (p : ℕ) [Fact p.Prime]
    [CharP E p] [PerfectRing E p] [CharP K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) : ResiduePins.CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom := by
  intro f
  obtain ⟨z, hpoly, hbranch⟩ := branch_formula_iterate p g φ x t η₀ step u f
  change ResiduePins.evaluate φ x t (ambientCartier p u
    (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ = _
  rw [← hpoly, ResiduePins.evaluate_embed, hbranch]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueCoefficientField
section
/-! # The coefficient field of a completed branch

Section 10.1 works in equal positive characteristic with a finite residue
field. The inverse Frobenius lifts in the residue field define compatible
lifts through every power of the maximal ideal. Their limit is a ring
section of reduction, which lifts precisely the roots of `T ^ |κ| - T`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

variable {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ) [Fact p.Prime]
  [CharP R p] [CharP (R ⧸ I) p] [IsAdicComplete I R]

private noncomputable def perfectionReduction : Perfection R p ≃+* Perfection (R ⧸ I) p :=
  RingEquiv.ofBijective (Perfection.map p (Ideal.Quotient.mk I))
    (Perfection.quotientMulEquiv p I).bijective

/-- Coherent Frobenius lifts in the complete ring give the coefficient-field section. -/
noncomputable def coefficientSection [PerfectRing (R ⧸ I) p] : (R ⧸ I) →+* R :=
  (Perfection.coeff R p 0).comp <| (perfectionReduction I p).symm.toRingHom.comp
    (Perfection.lift p _ _ (RingHom.id (R ⧸ I)))

/-- Reduction of a coefficient representative returns the prescribed residue. -/
theorem reduction_coefficientSection [PerfectRing (R ⧸ I) p] (a : R ⧸ I) :
    Ideal.Quotient.mk I (coefficientSection I p a) = a := by
  let x := Perfection.lift p (R ⧸ I) (R ⧸ I) (RingHom.id _) a
  exact congrArg (Perfection.coeff (R ⧸ I) p 0) ((perfectionReduction I p).apply_symm_apply x)

/-- In the finite residue field case these representatives are roots of the
same polynomial `T ^ |κ| - T` upstairs. -/
theorem coefficientSection_pow_card [I.IsMaximal] [Fintype (R ⧸ I)] (a : R ⧸ I) :
    coefficientSection I p a ^ Fintype.card (R ⧸ I) = coefficientSection I p a := by
  let := Ideal.Quotient.field I
  rw [← map_pow]
  exact congrArg (coefficientSection I p) (FiniteField.pow_card a)

end Residue

end BorderVNP
end Computability
end OAI
end
