-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing

-- SOURCE OAI.Computability.VPVNP.GradedComponents
section
/-! # Homogeneous components of the circuit grammar

In the grammar of Section 8.1 the degree-one states are arbitrary linear forms, and a
multiplication gate of degree `d` convolves the component lists of its input gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-`d` component of a product uses precisely the degree splits `i + j = d`. -/
theorem homogeneousComponent_mul (d : ℕ) (p q : MvPolynomial σ R) :
    homogeneousComponent d (p * q) = ∑ ij ∈ Finset.antidiagonal d,
      homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  classical
  let A := homogeneousSubmodule σ R
  have component (p : MvPolynomial σ R) (i : ℕ) :
      (DirectSum.decompose A p i : MvPolynomial σ R) = homogeneousComponent i p :=
    decomposition.decompose'_apply p i
  simp_rw [← component]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply]
  apply Finset.sum_subset
  · intro ij hij
    exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
  · intro ij hsum hout
    have h : ij.1 ∉ (DirectSum.decompose A p).support ∨
        ij.2 ∉ (DirectSum.decompose A q).support := by
      by_contra! hin
      exact hout (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hin,
        Finset.mem_antidiagonal.mp hsum⟩)
    rcases h with h | h <;> simp [DFinsupp.notMem_support_iff.mp h]

/-- The linear component is the linear combination of the individual variables with
coefficients given by their degree-one monomials. -/
theorem homogeneousComponent_one_eq_sum [Fintype σ] (p : MvPolynomial σ R) :
    homogeneousComponent 1 p = ∑ x, C (p.coeff (Finsupp.single x 1)) * X x := by
  classical
  ext1 m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases h : m.degree = 1
  · have hc : (Finsupp.toMultiset m).card = 1 := by rw [Finsupp.card_toMultiset]; exact h
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc
    have hm : m = Finsupp.single x 1 := by
      simpa using congrArg Multiset.toFinsupp hx
    subst m
    simp [coeff_X, Finsupp.single_left_inj one_ne_zero]
  · have hx (x : σ) : Finsupp.single x 1 ≠ m := by
      rintro rfl
      exact h (Finsupp.degree_single _ _)
    simp [h, coeff_X, hx]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GeneratorProducts
section
/-!
# Products of old and added generators in the exact extension proof

The monomials in Theorem 2.4 have arbitrarily many embedded old factors
and either one star generator or two split wires. Multiplicativity folds
all the old factors into one embedded product. The common-exponent
monomial retains both required wires with equal multiplicities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A B ι E : Type*} [CommMonoid A] [CommMonoid B]

/-- Separate the finite product into its old factors and its added factors.
The two groups can have different, individually prescribed exponents. -/
theorem fold_generatorProduct (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (p : ι ⊕ E → ℕ) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ p i =
      φ (∏ j ∈ s.toLeft, old j ^ p (.inl j)) * ∏ j ∈ s.toRight, extra j ^ p (.inr j) := by
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Function.comp_apply, Sum.elim_inr, map_prod, map_pow]

/-- A monomial of finite support contains every extra generator to its
prescribed power. Exponents outside its support contribute units. -/
theorem fold_generatorMonomial [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (d : (ι ⊕ E) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) extra i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * ∏ j, extra j ^ d (.inr j) := by
  classical
  rw [Finsupp.prod, fold_generatorProduct]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  have h : d (.inr j) = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hj (Finset.mem_toRight.mpr h))
  simp [h]

/-- If all extra generators are required, each appears exactly `e` times
in the reference monomial. -/
theorem fold_generatorBalanced [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (e : ℕ) (hs : ∀ j, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * ∏ j, extra j ^ e := by
  have hall : s.toRight = Finset.univ :=
    Finset.eq_univ_of_forall (fun j ↦ Finset.mem_toRight.mpr (hs j))
  simpa only [hall] using fold_generatorProduct φ old extra s (fun _ ↦ e)

/-- One star generator in an arbitrary monomial. -/
theorem fold_starMonomial (φ : A →* B) (old : ι → A) (S : B) (d : (ι ⊕ Unit) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) (fun _ ↦ S) i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * S ^ d (.inr ()) := by
  simpa only [Fintype.prod_unique] using fold_generatorMonomial φ old (fun _ ↦ S) d

/-- One required star generator in the reference monomial. -/
theorem fold_starBalanced (φ : A →* B) (old : ι → A) (S : B)
    (s : Finset (ι ⊕ Unit)) (e : ℕ) (hs : Sum.inr () ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) (fun _ ↦ S) i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * S ^ e := by
  simpa only [Fintype.prod_unique] using
    fold_generatorBalanced φ old (fun _ ↦ S) s e (fun _ ↦ hs)

/-- The two split-wire multiplicities in an arbitrary monomial. -/
theorem fold_splitMonomial (φ : A →* B) (old : ι → A) (wire : Bool → B)
    (d : (ι ⊕ Bool) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) wire i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) *
        (wire false ^ d (.inr false) * wire true ^ d (.inr true)) := by
  rw [fold_generatorMonomial, Fintype.prod_bool, mul_comm (wire true ^ _)]

/-- The two required split wires occur with equal multiplicity in the
reference monomial, so its center can contract to the full identity. -/
theorem fold_splitBalanced (φ : A →* B) (old : ι → A) (wire : Bool → B)
    (s : Finset (ι ⊕ Bool)) (e : ℕ) (hs : ∀ j : Bool, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) wire i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * (wire false ^ e * wire true ^ e) := by
  rw [fold_generatorBalanced φ old wire s e hs, Fintype.prod_bool, mul_comm (wire true ^ _)]

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.FlatteningKronecker
section
/-!
# Rank of a product flattening

The Kronecker product acts as the tensor product of the associated linear maps.
Its range identifies with the tensor product of the two ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks multiply under Kronecker products of rectangular matrices over any field. -/
theorem rank_kronecker {k m n i j : Type*} [Field k]
    [Fintype m] [Fintype n] [Fintype i] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.kronecker A B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun k m
  let bn := Pi.basisFun k n
  let bi := Pi.basisFun k i
  let bj := Pi.basisFun k j
  rw [Matrix.rank_eq_finrank_range_toLin _ (bm.tensorProduct bi) (bn.tensorProduct bj),
    Matrix.kronecker, Matrix.toLin_kronecker, Matrix.rank_eq_finrank_range_toLin A bm bn,
    Matrix.rank_eq_finrank_range_toLin B bi bj, TensorProduct.range_map,
    ← TensorProduct.range_mapIncl, LinearMap.finrank_range_of_inj, Module.finrank_tensorProduct]
  exact Module.Flat.tensorProduct_mapIncl_injective_of_right _ _

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.FractionalGeodesic
section
/-! # Geodesics from unique fractional points

In Corollary 2.5 of *VP and VNP differ over every field*, fractional points are
characterized by their distances to the two endpoints. Uniqueness for every pair of
endpoints makes these fractional points a constant-speed geodesic.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [MetricSpace X]

/-- Unique fractional points determine a constant-speed segment between each pair. -/
theorem exists_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃ g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  choose g hg using fun t => (h a b t).exists
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
      dist (g s) (g t) = ((t : ℝ) - s) * dist a b := by
    rcases lt_or_eq_of_le hst with hlt | heq
    · have ht : (t : ℝ) ≠ 0 := ne_of_gt (lt_of_le_of_lt s.property.1 hlt)
      let u : unitInterval := ⟨(s : ℝ) / t, unitInterval.div_mem s.property.1 t.property.1 hst⟩
      obtain ⟨z, hl, hr⟩ := (h a (g t) u).exists
      have hzleft : dist a z = (s : ℝ) * dist a b := by
        rw [hl, (hg t).1]
        change (s : ℝ) / t * ((t : ℝ) * _) = _
        field_simp
      have hzstep : dist z (g t) = ((t : ℝ) - s) * dist a b := by
        rw [hr, (hg t).1]
        change (1 - (s : ℝ) / t) * ((t : ℝ) * _) = _
        field_simp
      have hzright : dist z b = (1 - (s : ℝ)) * dist a b := by
        have upper := dist_triangle z (g t) b
        rw [hzstep, (hg t).2] at upper
        have lower := dist_triangle a z b
        rw [hzleft] at lower
        linarith only [upper, lower]
      rwa [(h a b s).unique ⟨hzleft, hzright⟩ (hg s)] at hzstep
    · have : s = t := Subtype.ext heq
      subst t
      simp
  refine ⟨g, ?_, ?_, fun s t => ?_⟩
  · exact (eq_of_dist_eq_zero (by simpa using (hg 0).1)).symm
  · exact eq_of_dist_eq_zero (by simpa using (hg 1).2)
  · rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [ordered s t hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    · rw [dist_comm, ordered t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]

/-- Any two constant-speed segments with these endpoints agree at every parameter. -/
theorem existsUnique_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  have atFraction (g : unitInterval → X) (hg₀ : g 0 = a) (hg₁ : g 1 = b)
      (hg : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) (t : unitInterval) :
      dist a (g t) = (t : ℝ) * dist a b ∧ dist (g t) b = (1 - (t : ℝ)) * dist a b := by
    constructor
    · simpa [hg₀, abs_of_nonneg t.property.1] using hg 0 t
    · simpa [hg₁, abs_sub_comm (t : ℝ) 1, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
        using hg t 1
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment h a b
  refine ⟨g, ⟨hg₀, hg₁, hg⟩, fun f ⟨hf₀, hf₁, hf⟩ => ?_⟩
  exact funext fun t => (h a b t).unique (atFraction f hf₀ hf₁ hf t) (atFraction g hg₀ hg₁ hg t)

/-- A constant-speed segment is Lipschitz, hence continuous. -/
theorem continuous_of_constantSpeed (a b : X) {g : unitInterval → X}
    (h : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) : Continuous g := by
  apply (LipschitzWith.continuous (K := nndist a b))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (g s) (g t) ≤ dist a b * dist (s : ℝ) (t : ℝ)
  rw [h, Real.dist_eq, mul_comm]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MidpointUnion
section
/-!
# Distances in the union of midpoint extensions

The finite stages in Corollary 2.5 preserve distances between parties
that have already appeared. The distance of two points in the union can
therefore be read at their first common stage. A single later stage suffices
to realize the entire distance matrix of a finite tuple.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*}

/-- Read a distance at the first stage containing both arguments. -/
def unionDist (birth : X → ℕ) (d : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  d (max (birth x) (birth y)) x y

/-- Each stage containing both points gives the distance in the union. -/
theorem unionDist_eq_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {n : ℕ} {x y : X} (hx : birth x ≤ n) (hy : birth y ≤ n) :
    unionDist birth d x y = d n x y := by
  have hn := max_le hx hy
  clear hx hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    exact ih.trans (stable _ x y (by omega) (by omega)).symm

/-- The stage distances give a pseudometric on the union. The triangle
inequality can be checked in any stage containing the three points. -/
@[instance_reducible] noncomputable def unionPseudoMetric (birth : X → ℕ) (d : ℕ → X → X → ℝ)
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    (self : ∀ n x, d n x x = 0) (comm : ∀ n x y, d n x y = d n y x)
    (triangle : ∀ n x y z, d n x z ≤ d n x y + d n y z) : PseudoMetricSpace X where
  dist := unionDist birth d
  dist_self x := self _ x
  dist_comm x y := by
    simp only [unionDist, max_comm (birth y) (birth x)]
    exact comm _ _ _
  dist_triangle x y z := by
    let n := max (birth x) (max (birth y) (birth z))
    have hx : birth x ≤ n := le_max_left _ _
    have hy : birth y ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hz : birth z ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [unionDist_eq_stage stable hx hz, unionDist_eq_stage stable hx hy, unionDist_eq_stage stable hy hz]
    exact triangle n x y z

/-- All distances of a finite configuration are read at one common stage,
including for an empty tuple. -/
theorem unionDist_finite_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {ι : Type*} [Fintype ι] (f : ι → X) :
    ∃ n, (∀ i, birth (f i) ≤ n) ∧ ∀ i j, unionDist birth d (f i) (f j) = d n (f i) (f j) := by
  let n := Finset.univ.sup (birth ∘ f)
  have h (i : ι) : birth (f i) ≤ n := Finset.le_sup (f := birth ∘ f) (Finset.mem_univ i)
  exact ⟨n, h, fun i j ↦ unionDist_eq_stage stable (h i) (h j)⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifSelector
section
/-!
# Synchronizing selectors on a wire motif

In Theorem 6.1 of *VP and VNP differ over every field* the same finite
selector list is carried on every supply edge. Each party checks only
its incident edges. Connectivity makes the surviving selector lists
global, with each list contributing once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open Relation

variable {J E S R : Type*}

/-- Endpoint data and connectedness of the supply wires, with an incident
edge chosen at each party for reading its selector. -/
structure Supply (J E : Type*) where
  /-- Party at the source of each directed supply edge. -/
  src : E → J
  /-- Party at the destination of each directed supply edge. -/
  dst : E → J
  /-- Incident edge at each party whose selector is compared with the selectors on all other
  incident edges. -/
  anchor : J → E
  anchor_incident : ∀ j, src (anchor j) = j ∨ dst (anchor j) = j
  connected : ∀ j k, ReflTransGen
    (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) j k

/-- Each selector incident to the party agrees with the selector at its anchor edge. -/
def Agrees (G : Supply J E) (x : E → S) (j : J) : Prop :=
  ∀ e, (G.src e = j ∨ G.dst e = j) → x e = x (G.anchor j)

/-- All local consistency checks succeed exactly on constant assignments. -/
theorem agrees_iff_constant [Nonempty J] (G : Supply J E) (x : E → S) :
    (∀ j, Agrees G x j) ↔ ∃ s, x = fun _ => s := by
  constructor
  · intro h
    let j₀ := Classical.choice ‹Nonempty J›
    have hloc (j k : J) : x (G.anchor j) = x (G.anchor k) := by
      induction G.connected j k with
      | refl => rfl
      | @tail j' k _ step ih =>
        obtain ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩ := step
        · exact ih.trans ((h j' e (Or.inl hs)).symm.trans (h k e (Or.inr hd)))
        · exact ih.trans ((h j' e (Or.inr hd)).symm.trans (h k e (Or.inl hs)))
    exact ⟨x (G.anchor j₀), funext fun e => (h (G.src e) e (Or.inl rfl)).trans (hloc _ _)⟩
  · rintro ⟨s, rfl⟩ j e _
    rfl

open scoped Classical in
/-- Summing over all edge selectors with the local checks gives a single
sum over global selectors. The factors may vanish or cancel in the ring. -/
theorem sum_local_checks [Nonempty J] [Fintype J] [Fintype E] [Fintype S] [CommSemiring R]
    (G : Supply J E) (L : J → S → R) :
    (∑ x : E → S, ∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
      ∑ s : S, ∏ j, L j s := by
  classical
  let e₀ := G.anchor (Classical.choice ‹Nonempty J›)
  have hconst {s t : S} (h : (fun _ : E => s) = fun _ => t) : s = t := congrFun h e₀
  have hf (x : E → S) :
      (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
        ∑ s : S, if x = (fun _ => s) then ∏ j, L j s else 0 := by
    by_cases h : ∀ j, Agrees G x j
    · obtain ⟨t, rfl⟩ := (agrees_iff_constant G x).mp h
      rw [Finset.sum_eq_single t]
      · simp [h]
      · intro s _ hs
        exact ite_eq_right (fun he => hs (hconst he).symm)
      · simp
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have hleft : (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      rw [hleft]
      apply Eq.symm (Finset.sum_eq_zero _)
      intro s _
      exact ite_eq_right (fun he => h ((agrees_iff_constant G x).mpr ⟨s, he⟩))
  simp_rw [hf]
  rw [Finset.sum_comm]
  simp

end MotifSelector

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MetricMidpoints
section
/-! # From exact midpoints to fractional points

In the geodesic-completion argument of Corollary 2.5, bisect a segment
repeatedly, keeping the half that contains the prescribed distance from its
left endpoint. The left endpoints are Cauchy and their limit has both
prescribed endpoint distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- In a complete metric space with exact midpoints, every segment admits
a point at each fraction of its length. -/
theorem exists_fractionalPoint_of_midpoints [CompleteSpace X]
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (a b : X) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ z, dist a z = t * dist a b ∧ dist z b = (1 - t) * dist a b := by
  classical
  choose mid mid_left mid_right using hm
  let step (p : X × X) : X × X :=
    if dist a p.1 + dist p.1 p.2 / 2 ≤ t * dist a b then (mid p.1 p.2, p.2)
    else (p.1, mid p.1 p.2)
  let p : ℕ → X × X := Nat.rec (a, b) fun _ prev => step prev
  have bracket (n : ℕ) :
      dist a (p n).1 ≤ t * dist a b ∧
      dist (p n).2 b ≤ (1 - t) * dist a b ∧
      dist a (p n).1 + dist (p n).1 (p n).2 + dist (p n).2 b ≤ dist a b ∧
      dist (p n).1 (p n).2 = dist a b * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      change dist a a ≤ _ ∧ dist b b ≤ _ ∧ dist a a + dist a b + dist b b ≤ _ ∧ dist a b = _
      simp only [dist_self, zero_add, add_zero, pow_zero, mul_one, le_refl, and_true]
      exact ⟨mul_nonneg ht₀ dist_nonneg, mul_nonneg (sub_nonneg.mpr ht₁) dist_nonneg⟩
    | succ n ih =>
      obtain ⟨hl, hr, hpath, hlen⟩ := ih
      let l := (p n).1
      let r := (p n).2
      have hL := dist_triangle a l (mid l r)
      have hR := dist_triangle (mid l r) r b
      rw [mid_left] at hL
      rw [mid_right] at hR
      change dist a (step (l, r)).1 ≤ _ ∧ dist (step (l, r)).2 b ≤ _ ∧
        dist a (step (l, r)).1 + dist (step (l, r)).1 (step (l, r)).2 +
          dist (step (l, r)).2 b ≤ _ ∧ dist (step (l, r)).1 (step (l, r)).2 = _
      change dist a l + dist l r + dist r b ≤ _ at hpath
      change dist l r = _ at hlen
      by_cases hc : dist a l + dist l r / 2 ≤ t * dist a b
      · simp only [step, ite_eq_left hc, mid_right, pow_succ]
        exact ⟨hL.trans hc, hr, by linarith only [hL, hpath], by rw [hlen]; ring⟩
      · simp only [step, ite_eq_right hc, mid_left, pow_succ]
        exact ⟨hl, by linarith only [hc, hR, hpath], by linarith only [hR, hpath],
          by rw [hlen]; ring⟩
  have hstep (n : ℕ) : dist (p n).1 (p (n + 1)).1 ≤ dist a b * (1 / 2 : ℝ) ^ n := by
    change dist (p n).1 (step (p n)).1 ≤ _
    rw [← (bracket n).2.2.2]
    unfold step
    split
    · rw [mid_left]
      linarith only [dist_nonneg (x := (p n).1) (y := (p n).2)]
    · simp
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) (dist a b) (by norm_num) hstep)
  have hleft : dist a z ≤ t * dist a b :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hz) tendsto_const_nhds
      (fun n => (bracket n).1)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hlen : Tendsto (fun n : ℕ => dist a b * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (dist a b)
  have hright : dist z b ≤ (1 - t) * dist a b := by
    have bound := hlen.add_const ((1 - t) * dist a b)
    rw [zero_add] at bound
    refine le_of_tendsto_of_tendsto' (hz.dist tendsto_const_nhds) bound fun n => ?_
    have tri := dist_triangle (p n).1 (p n).2 b
    rw [(bracket n).2.2.2] at tri
    exact tri.trans (add_le_add_right (bracket n).2.1 _)
  exact ⟨z, by linarith only [hleft, hright, dist_triangle a z b],
    by linarith only [hleft, hright, dist_triangle a z b]⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RadicalCertificate
section
/-!
# Clearing the Rabinowitsch certificate

In Appendix D.1 of *VP and VNP differ over every field*, the auxiliary equation
`1 - y f` converts a vanishing question into a certificate of inconsistency.
Index the original variables by `Fin t` and the extra variable by zero in
`Fin (t + 1)`. Substitution of `1/f` in the fraction field clears all denominators
with a single power `f ^ P` and controls the total degree of each new multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] {t : ℕ}

private theorem univariate_rename_succ (p : MvPolynomial (Fin t) K) :
    finSuccEquiv K t (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- The coefficient of `y ^ b` is multiplied by `f ^ (P - b)` to clear its denominator. -/
noncomputable def clearedMultiplier (P : ℕ) (f : MvPolynomial (Fin t) K)
    (A : MvPolynomial (Fin (t + 1)) K) : MvPolynomial (Fin t) K :=
  let a := finSuccEquiv K t A
  ∑ b ∈ a.support, a.coeff b * f ^ (P - b)

/-- Total-degree control for the multipliers indexing the rows of the Macaulay matrix. -/
theorem clearedMultiplier_totalDegree (P : ℕ) (f : MvPolynomial (Fin t) K)
    (A : MvPolynomial (Fin (t + 1)) K) :
    (clearedMultiplier P f A).totalDegree ≤ A.totalDegree + P * f.totalDegree := by
  apply totalDegree_finsetSum_le
  intro b hb
  have h := totalDegree_coeff_finSuccEquiv_add_le A b (Polynomial.mem_support_iff.mp hb)
  apply (totalDegree_mul _ _).trans
  exact Nat.add_le_add (by omega) ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le P b)))

private theorem map_clearedMultiplier (P : ℕ) {f : MvPolynomial (Fin t) K} (hf : f ≠ 0)
    (A : MvPolynomial (Fin (t + 1)) K) (hA : A.totalDegree ≤ P) :
    let φ := algebraMap (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    φ (clearedMultiplier P f A) =
      (φ f) ^ P * (finSuccEquiv K t A).eval₂ φ (φ f)⁻¹ := by
  intro φ
  have hφ : φ f ≠ 0 := by
    exact fun h ↦ hf (IsFractionRing.injective _ _ (h.trans φ.map_zero.symm))
  rw [clearedMultiplier, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have h := totalDegree_coeff_finSuccEquiv_add_le A b (Polynomial.mem_support_iff.mp hb)
  rw [map_mul, map_pow, pow_sub₀ _ hφ (by omega), inv_pow, mul_left_comm]

/-- Bounded Rabinowitsch denominator clearing. From the identity for `1` in the extended
ring, obtain an identity for `f ^ P` in the original polynomial ring. -/
theorem clear_certificate {ι : Type*} [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (hf : f ≠ 0) (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P : ℕ} (hHP : H ≤ P)
    (hA : ∀ i, (A i).totalDegree ≤ H)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    (∑ i, clearedMultiplier P f (A i) * F i = f ^ P) ∧
      ∀ i, (clearedMultiplier P f (A i)).totalDegree ≤ H + P * f.totalDegree := by
  constructor
  · let φ := algebraMap (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    have hφ : φ f ≠ 0 := fun h ↦ hf (IsFractionRing.injective _ _ (h.trans φ.map_zero.symm))
    let ψ := Polynomial.eval₂RingHom φ (φ f)⁻¹
    have h := congrArg (fun p ↦ ψ (finSuccEquiv K t p)) hcert
    simp only [map_add, map_sum, map_mul, map_sub, map_one, univariate_rename_succ,
      finSuccEquiv_X_zero] at h
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      inv_mul_cancel₀ hφ, sub_self, mul_zero, add_zero] at h
    apply IsFractionRing.injective (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    change φ _ = φ _
    rw [map_sum, map_pow]
    calc
      _ = ∑ i, φ f ^ P * ((finSuccEquiv K t (A i)).eval₂ φ (φ f)⁻¹ * φ (F i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul]
        have hi := map_clearedMultiplier P hf (A i) ((hA i).trans hHP)
        change φ (clearedMultiplier P f (A i)) = _ at hi
        rw [hi, mul_assoc]
      _ = φ f ^ P := by rw [← Finset.mul_sum, h, mul_one]
  · intro i
    exact (clearedMultiplier_totalDegree _ _ _).trans (Nat.add_le_add_right (hA i) _)

/-- The certificate witnesses membership in the radical of the ideal of the original equations. -/
theorem mem_radical_of_certificate {ι : Type*} [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P : ℕ} (hHP : H ≤ P)
    (hA : ∀ i, (A i).totalDegree ≤ H)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    f ∈ (Ideal.span (Set.range F)).radical := by
  by_cases hf : f = 0
  · exact hf ▸ Ideal.zero_mem _
  · exact Ideal.mem_radical_iff.mpr ⟨P, Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun i ↦ clearedMultiplier P f (A i), (clear_certificate F hf A B hHP hA hcert).1⟩⟩

end RadicalCertificate

end VPVNP
end Computability
end OAI
end
