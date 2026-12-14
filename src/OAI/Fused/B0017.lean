-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondence
section
/-!
# The Hecke correspondence on the frame quotient

Lemma 5.2 of the border lower-bound paper uses right cosets, written
`Γ ∖ G`. The branches at a representative `x` are indexed by the right
cosets of the intersection subgroup in `Γ`. Their **sum** descends
to the frame quotient. The branch indexed by the identity is left
translation by the particular element `z`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G : Type*} [Group G]

/-- The space of right cosets, with the subgroup acting on the left. -/
abbrev Cosets (Γ : Subgroup G) := Quotient (QuotientGroup.rightRel Γ)

/-- The right coset containing a representative. -/
abbrev coset (Γ : Subgroup G) (x : G) : Cosets Γ := Quotient.mk _ x

/-- The subgroup of `Γ` consisting of the elements conjugated back into `Γ` by `z`. -/
def intersection (Γ : Subgroup G) (z : G) : Subgroup Γ :=
  Γ.comap ((MulAut.conj z).toMonoidHom.comp Γ.subtype)

/-- Right multiplication acts on the right cosets by permutations. -/
def rightMul (Γ : Subgroup G) (y : G) : Cosets Γ ≃ Cosets Γ where
  toFun := Quotient.map (· * y) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  invFun := Quotient.map (· * y⁻¹) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  left_inv := by rintro ⟨x⟩; change coset _ (x * y * y⁻¹) = coset Γ x; simp
  right_inv := by rintro ⟨x⟩; change coset _ (x * y⁻¹ * y) = coset Γ x; simp

/-- The individual branches are independent of the representatives of their *indices*. -/
def branch (Γ : Subgroup G) (z x : G) : Cosets (intersection Γ z) → Cosets Γ :=
  Quotient.lift (fun a : Γ => coset Γ (z * a * x)) fun a b h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have hi := QuotientGroup.rightRel_apply.mp h
    change z * ((b : G) * (a : G)⁻¹) * z⁻¹ ∈ Γ at hi
    simpa [mul_assoc] using hi

/-- The identity-index branch recovers the action of `z`. -/
theorem branch_identity (Γ : Subgroup G) (z x : G) :
    branch Γ z x (coset (intersection Γ z) 1) = coset Γ (z * x) := by
  change coset Γ (z * 1 * x) = _
  rw [mul_one]

/-- Changing the frame representative permutes the branches. -/
theorem branch_translate (Γ : Subgroup G) (z x : G) (a : Γ)
    (i : Cosets (intersection Γ z)) :
    branch Γ z (a * x) i = branch Γ z x (rightMul (intersection Γ z) a i) := by
  rcases i with ⟨b⟩
  change coset Γ (z * b * (a * x)) = coset Γ (z * ((b * a : Γ) : G) * x)
  simp [mul_assoc]

/-- Any symmetric sum of branch values is invariant under changing the frame representative. -/
theorem sum_branches_translate {M : Type*} [AddCommMonoid M] (Γ : Subgroup G)
    (z x : G) [Fintype (Cosets (intersection Γ z))] (a : Γ) (f : Cosets Γ → M) :
    ∑ i, f (branch Γ z (a * x) i) = ∑ i, f (branch Γ z x i) := by
  simp_rw [branch_translate Γ z x a]
  exact Equiv.sum_comp (rightMul (intersection Γ z) a) (fun i => f (branch Γ z x i))

/-- The finite Hecke average on the actual quotient, with normalized weights. -/
noncomputable def average (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) : Cosets Γ → ℝ :=
  Quotient.lift (fun x => (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
    ∑ i, f (branch Γ z x i)) fun a b h => by
      congr 1
      let γ : Γ := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp h⟩
      have hγ : (γ : G) * a = b := by simp [γ]
      rw [← hγ]
      exact (sum_branches_translate Γ z a γ f).symm

/-- Evaluation of the descended average at a representative. -/
theorem average_coset (Γ : Subgroup G) (z x : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) :
    average Γ z f (coset Γ x) = (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
      ∑ i, f (branch Γ z x i) := rfl

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
section
/-!
# Finite rational motions from the Cesàro averages

Expand the Hecke correspondence of §5.2 into words of each length
strictly smaller than the averaging length. Distinct samples can give the
same group element. Each sample has a specified rational weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G I : Type*} [Group G]

/-- A word acts first by its first listed motion and last by its last listed motion. -/
def motion (step : I → G) : (n : ℕ) → (Fin n → I) → G
  | 0, _ => 1
  | n+1, w => motion step n (Fin.tail w) * step (w 0)

/-- All words remain in the subgroup containing their steps. -/
theorem motion_mem (U : Subgroup G) (step : I → G) (h : ∀ i, step i ∈ U)
    (n : ℕ) (w : Fin n → I) : motion step n w ∈ U := by
  induction n with
  | zero => exact U.one_mem
  | succ n ih => exact U.mul_mem (ih _) (h _)

variable (Γ : Subgroup G) (z : G)

/-- A representative motion for each of the Hecke branches. -/
noncomputable def step (i : Cosets (intersection Γ z)) : G := z * (i.out : G)

/-- Evaluating a branch by the motion selected for its index. -/
theorem branch_step (x : G) (i : Cosets (intersection Γ z)) :
    branch Γ z x i = coset Γ (step Γ z i * x) := by
  rw [← Quotient.out_eq i] at ⊢
  change coset Γ (z * i.out * x) = _
  rw [Quotient.out_eq]
  rfl

variable [Fintype (Cosets (intersection Γ z))]

/-- The j-fold Hecke iterate on a frame is the uniform average over all words of length j. -/
theorem iterate_words (f : Cosets Γ → ℝ) (j : ℕ) (x : G) :
    (average Γ z)^[j] f (coset Γ x) =
      ((Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹)^j *
        ∑ w : Fin j → Cosets (intersection Γ z), f (coset Γ (motion (step Γ z) j w * x)) := by
  induction j generalizing x with
  | zero => simp [motion]
  | succ j ih =>
    let I := Cosets (intersection Γ z)
    rw [Function.iterate_succ_apply', average_coset]
    simp_rw [branch_step, ih, ← mul_sum]
    rw [← mul_assoc, pow_succ']
    congr 1
    let e := Fin.consEquiv (n := j) (fun _ => I)
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    apply sum_congr rfl
    rintro ⟨a, w⟩ _
    simp [motion, e, Fin.consEquiv, mul_assoc]

/-- The finite sample space for a Cesàro average of positive length. -/
abbrev Samples (I : Type*) (n : ℕ) := (j : Fin (n+1)) × (Fin j.val → I)

/-- Exact rational weight of one sample: choose the length uniformly and then each letter uniformly. -/
def weight (I : Type*) [Fintype I] (n : ℕ) (s : Samples I n) : ℚ :=
  ((n : ℚ) + 1)⁻¹ * ((Fintype.card I : ℚ)⁻¹)^s.1.val

/-- These rational weights are positive. -/
theorem weight_pos [Fintype I] [Nonempty I] (n : ℕ) (s : Samples I n) :
    0 < weight I n s := by unfold weight; positivity

/-- The rational sample weights sum to one. -/
theorem sum_weight [Fintype I] [Nonempty I] (n : ℕ) :
    ∑ s : Samples I n, weight I n s = 1 := by
  rw [Fintype.sum_sigma]
  have hc : (Fintype.card I : ℚ) ≠ 0 := by positivity
  simp [weight, mul_comm, inv_pow, hc, ne_of_gt (by positivity : 0 < (n : ℚ) + 1)]

/-- The rational distribution acts on all frames by the same table of group elements. -/
theorem cesaro_words (f : Cosets Γ → ℝ) (n : ℕ) (x : G) :
    ((n : ℝ)+1)⁻¹ * ∑ j : Fin (n+1), (average Γ z)^[j.val] f (coset Γ x) =
      ∑ s : Samples (Cosets (intersection Γ z)) n,
        (weight _ n s : ℝ) * f (coset Γ (motion (step Γ z) s.1.val s.2 * x)) := by
  simp_rw [iterate_words, Fintype.sum_sigma, weight, Rat.cast_mul, Rat.cast_inv, Rat.cast_add,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, mul_sum, mul_assoc]
  push_cast
  rfl

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondenceDomain
section
/-!
# Fundamental domains for the two finite covering maps

Given a tile with boundary representatives already assigned as in §5.1, taking
one translated copy for each right coset gives a fundamental domain for the
smaller group. Conjugation gives the second domain in the Hecke correspondence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] (Γ : Subgroup G)

/-- Boundary ties are resolved so that every orbit meets the chosen domain exactly once. -/
def ExactTile (D : Set G) : Prop := ∀ x : G, ∃! a : Γ, (a : G) * x ∈ D

/-- The domain for a subgroup is assembled from translates indexed by its right cosets. -/
noncomputable def expandedTile (S : Subgroup Γ) (D : Set G) : Set G :=
  ⋃ i : Cosets S, (i.out : G) • D

private theorem mem_expanded (S : Subgroup Γ) (D : Set G) (x : G) :
    x ∈ expandedTile Γ S D ↔ ∃ i : Cosets S, (i.out : G)⁻¹ * x ∈ D := by
  simp [expandedTile, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- The translates making up the expanded domain are disjoint as sets. -/
theorem disjoint_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) :
    Pairwise (fun i j : Cosets S => Disjoint ((i.out : G) • D) ((j.out : G) • D)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hi hj
  have e : i.out⁻¹ = j.out⁻¹ := (hd x).unique hi hj
  exact hij (Quotient.out_injective (inv_inj.mp e))

/-- The expanded domain has a unique representative for the action of the smaller group. -/
theorem exact_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) (x : G) :
    ∃! h : S, ((h : Γ) : G) * x ∈ expandedTile Γ S D := by
  obtain ⟨a, ha, hu⟩ := hd x
  let i := coset S a⁻¹
  have hi : i.out * a ∈ S := by
    have e : coset S a⁻¹ = coset S i.out := (Quotient.out_eq i).symm
    simpa using QuotientGroup.rightRel_apply.mp (Quotient.exact e)
  let h : S := ⟨i.out * a, hi⟩
  refine ⟨h, (mem_expanded Γ S D _).mpr ⟨i, ?_⟩, ?_⟩
  · change (i.out : G)⁻¹ * (((i.out : G) * a) * x) ∈ D
    simpa [mul_assoc] using ha
  · intro k hk
    obtain ⟨j, hj⟩ := (mem_expanded Γ S D _).mp hk
    have he : j.out⁻¹ * (k : Γ) = a := hu _ (by simpa [mul_assoc] using hj)
    have hkj : (k : Γ) = j.out * a := by rw [← he]; simp
    have hji : j = i := by
      rw [← Quotient.out_eq j]
      apply Eq.symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [← hkj]
    apply Subtype.ext
    simpa [h, hji] using hkj

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- The expanded domain is Borel whenever the chosen tile is Borel. -/
theorem measurableSet_expandedTile (S : Subgroup Γ) [Countable (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) : MeasurableSet (expandedTile Γ S D) :=
  MeasurableSet.iUnion fun _ => hD.const_smul _

/-- The expanded domain is a measure-theoretic fundamental domain. -/
theorem fundamental_expandedTile (S : Subgroup Γ) [Countable (Cosets S)] {D : Set G}
    (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain S (expandedTile Γ S D) μ :=
  IsFundamentalDomain.mk' (measurableSet_expandedTile Γ S hD).nullMeasurableSet
    (exact_expandedTile Γ S hd)

/-- Conjugation identifies the two intersection subgroups. -/
def conjugateIndex (z : G) : intersection Γ z ≃* intersection Γ z⁻¹ where
  toFun h := ⟨⟨z * ((h : Γ) : G) * z⁻¹, h.property⟩, by
    change z⁻¹ * (z * ((h : Γ) : G) * z⁻¹) * z⁻¹⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  invFun h := ⟨⟨z⁻¹ * ((h : Γ) : G) * z, by
    have hp := h.property
    change z⁻¹ * ((h : Γ) : G) * z⁻¹⁻¹ ∈ Γ at hp
    rwa [inv_inv] at hp⟩, by
    change z * (z⁻¹ * ((h : Γ) : G) * z) * z⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  left_inv h := by ext; change z⁻¹ * (z * _ * z⁻¹) * z = _; simp [mul_assoc]
  right_inv h := by ext; change z * (z⁻¹ * _ * z) * z⁻¹ = _; simp [mul_assoc]
  map_mul' a b := by ext; change z * (_ * _) * z⁻¹ = (z * _ * z⁻¹) * (z * _ * z⁻¹); simp [mul_assoc]

/-- Translating the domain by `z` turns a domain for `H` into one for `z H z⁻¹`. -/
theorem fundamental_translatedTile (z : G) [Countable (Cosets (intersection Γ z))]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain (intersection Γ z⁻¹) (z • expandedTile Γ (intersection Γ z) D) μ := by
  apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ _ hD).const_smul z).nullMeasurableSet
  intro x
  obtain ⟨a, ha, hu⟩ := exact_expandedTile Γ (intersection Γ z) hd (z⁻¹ * x)
  let e := conjugateIndex Γ z
  have he (b : intersection Γ z) :
      e b • x ∈ z • expandedTile Γ (intersection Γ z) D ↔
        ((b : Γ) : G) * (z⁻¹ * x) ∈ expandedTile Γ (intersection Γ z) D := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change z⁻¹ * ((z * _ * z⁻¹) * x) ∈ _ ↔ _
    simp [mul_assoc]
  refine ⟨e a, (he a).mpr ha, ?_⟩
  intro b hb
  obtain ⟨b, rfl⟩ := e.surjective b
  exact congrArg e (hu b ((he b).mp hb))

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondenceHaar
section
/-!
# Haar stationarity of the finite Hecke correspondence

For a Borel tile with boundary choices, the normalized quotient Haar measure is
the image of ambient Haar restricted to the tile. The integral comparison uses
the two explicit domains for the subgroup conjugated by `z`; it does not
require measure preservation of any individual branch on the base quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Finset Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (μ : Measure G) [μ.IsMulLeftInvariant]

private theorem integral_expanded (S : Subgroup Γ) [Fintype (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (f : G → ℝ≥0∞) :
    ∫⁻ x in expandedTile Γ S D, f x ∂μ =
      ∑ i : Cosets S, ∫⁻ x in D, f ((i.out : G) * x) ∂μ := by
  rw [expandedTile, lintegral_iUnion (fun i : Cosets S => hD.const_smul (i.out : G))
    (disjoint_expandedTile Γ S hd), tsum_fintype]
  apply sum_congr rfl
  intro i _
  exact ((measurePreserving_smul (i.out : G) μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) f D).symm

variable (z : G) [Countable Γ] [Fintype (Cosets (intersection Γ z))]
    [Fintype (Cosets (intersection Γ z⁻¹))]

private theorem integral_correspondence {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (f : G → ℝ≥0∞) (hf : ∀ (a : Γ) x, f ((a : G) * x) = f x) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (step Γ z i * x) ∂μ =
      (Fintype.card (Cosets (intersection Γ z⁻¹)) : ℝ≥0∞) * ∫⁻ x in D, f x ∂μ := by
  let E := expandedTile Γ (intersection Γ z) D
  let E' := expandedTile Γ (intersection Γ z⁻¹) D
  have hi := integral_expanded Γ μ (intersection Γ z) hD hd (fun x => f (z * x))
  have ht : ∫⁻ x in E, f (z * x) ∂μ = ∫⁻ x in z • E, f x ∂μ :=
    (measurePreserving_smul z μ).setLIntegral_comp_emb (measurableEmbedding_const_smul _) f E
  have he : ∫⁻ x in z • E, f x ∂μ = ∫⁻ x in E', f x ∂μ :=
    (fundamental_translatedTile Γ z hD hd μ).setLIntegral_eq
      (fundamental_expandedTile Γ _ hD hd μ) f (fun a x => hf a.val x)
  have hj := integral_expanded Γ μ (intersection Γ z⁻¹) hD hd f
  simpa [step, mul_assoc, hf, E, E', nsmul_eq_mul] using hi.symm.trans (ht.trans (he.trans hj))

/-- Conjugate subgroups in the Hecke correspondence have equal indices in the lattice.
Here the ambient Haar measure is scaled to assign mass one to the base tile. -/
theorem card_intersection_inv {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) :
    Fintype.card (Cosets (intersection Γ z)) = Fintype.card (Cosets (intersection Γ z⁻¹)) := by
  have h := integral_correspondence Γ μ z hD hd (fun _ => 1) (fun _ _ => rfl)
  simpa [hn] using h

/-- Integrating the unnormalized Hecke sum over a fundamental domain multiplies the
integral of a nonnegative observable by the covering index. -/
theorem stationary_branch_integrals {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) (f : Cosets Γ → ℝ≥0∞) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (branch Γ z x i) ∂μ =
      (Fintype.card (Cosets (intersection Γ z)) : ℝ≥0∞) * ∫⁻ x in D, f (coset Γ x) ∂μ := by
  simp_rw [branch_step]
  rw [card_intersection_inv Γ μ z hD hd hn]
  apply integral_correspondence Γ μ z hD hd (fun x => f (coset Γ x))
  intro a x
  apply congrArg f
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp

/-- The Haar measure on the frame quotient obtained from a fundamental tile. -/
noncomputable def tileHaar (D : Set G) : Measure (Cosets Γ) :=
  (μ.restrict D).map (coset Γ)

/-- The finite branch images of a tile, counted with multiplicity, give exactly
the index times the quotient Haar measure. -/
theorem sum_map_branches {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) :
    ∑ i : Cosets (intersection Γ z), (μ.restrict D).map (fun x => branch Γ z x i) =
      Fintype.card (Cosets (intersection Γ z)) • tileHaar Γ μ D := by
  ext A hA
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hb (i : Cosets (intersection Γ z)) : Measurable (fun x => branch Γ z x i) := by
    simp_rw [branch_step]
    exact hc.comp (measurable_const_mul _)
  have hm := stationary_branch_integrals Γ μ z hD hd hn (A.indicator (fun _ => 1))
  have measure_preimage (g : G → Cosets Γ) (hg : Measurable g) :
      (∫⁻ x in D, A.indicator (fun _ => (1 : ℝ≥0∞)) (g x) ∂μ) =
        μ.restrict D (g ⁻¹' A) := by
    have eqfn : (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (g x)) =
        (g ⁻¹' A).indicator (fun _ => 1) := by
      ext x
      by_cases h : g x ∈ A <;> simp [Set.indicator, h]
    rw [eqfn, lintegral_indicator (hA.preimage hg)]
    simp
  rw [measure_preimage (coset Γ) hc] at hm
  simp_rw [measure_preimage (fun x => branch Γ z x _) (hb _)] at hm
  simpa [Measure.finsetSum_apply, Measure.map_apply, hb, hc, hA, tileHaar, Measure.smul_apply,
    nsmul_eq_mul] using hm

/-- Haar stationarity for the actual normalized real Hecke operator. -/
theorem integral_average {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) (f : Cosets Γ → ℝ) (hf : Measurable f)
    (hi : Integrable f (tileHaar Γ μ D)) :
    ∫ x, average Γ z f x ∂(tileHaar Γ μ D) = ∫ x, f x ∂(tileHaar Γ μ D) := by
  let I := Cosets (intersection Γ z)
  let ψ (i : I) (x : G) := branch Γ z x i
  let ν (i : I) := (μ.restrict D).map (ψ i)
  let m := tileHaar Γ μ D
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hψ (i : I) : Measurable (ψ i) := by
    simp only [ψ, branch_step]
    exact hc.comp (measurable_const_mul _)
  have hmeas : Measurable (average Γ z f) := by
    apply measurable_from_quotient.mpr
    change Measurable (fun x => (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x))
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => hf.comp (hψ i)))
  have hsum : ∑ i, ν i = (Fintype.card I : ℝ≥0∞) • m := by
    rw [Nat.cast_smul_eq_nsmul]
    exact sum_map_branches Γ μ z hD hd hn
  have hiν (i : I) : Integrable f (ν i) := by
    have h := hi.smul_measure (ENNReal.natCast_ne_top (Fintype.card I))
    change Integrable f ((Fintype.card I : ℝ≥0∞) • m) at h
    rw [← hsum, integrable_finsetSum_measure] at h
    exact h i (mem_univ i)
  have hind : Nonempty I := ⟨coset (intersection Γ z) 1⟩
  have hnI : (Fintype.card I : ℝ) ≠ 0 := by positivity
  change ∫ x, average Γ z f x ∂((μ.restrict D).map (coset Γ)) = ∫ x, f x ∂m
  rw [integral_map hc.aemeasurable hmeas.aestronglyMeasurable]
  change ∫ x in D, (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x) ∂μ = _
  rw [integral_const_mul, integral_finsetSum (f := fun i x => f (ψ i x)) univ (fun i _ => (hiν i).comp_measurable (hψ i))]
  have hmap (i : I) : ∫ x in D, f (ψ i x) ∂μ = ∫ x, f x ∂(ν i) :=
    (integral_map (hψ i).aemeasurable (hiν i).aestronglyMeasurable).symm
  simp_rw [hmap]
  rw [← integral_finsetSum_measure (fun i _ => hiν i), hsum, integral_smul_measure]
  simp [hnI]

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeck
section
/-!
# Conditioning a deck translation on its residue

For the congruence quotient in §5.3 of *An explicit VNP family requires
superpolynomial border circuit size over every field*, the finite group
calculation works for any surjection of finite groups. The correlation on
a chosen residue is obtained from the two residue histograms. In §6 the
residues are refined one level at a time by minimizing this rational score.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J : Type*} [Fintype G] [Fintype H] [DecidableEq H]

/-- The addresses with specified residue. -/
def fiber (π : G → H) (c : H) : Finset G :=
  univ.filter (fun x => π x = c)

/-- Sum of the entries whose addresses reduce to the given residue. -/
def histogram {R : Type*} [AddCommMonoid R] (π : G → H) (A : G → R) (c : H) : R :=
  ∑ x ∈ fiber π c, A x

/-- Uniform rational expectation conditional on one residue. -/
def residueMean (π : G → H) (f : G → ℚ) (c : H) : ℚ :=
  histogram π f c / (fiber π c).card

omit [Fintype H] in
private theorem nonempty_fiber (p : G → H) (hp : Function.Surjective p) (t : H) :
    (fiber p t).Nonempty := by
  obtain ⟨x, hx⟩ := hp t
  exact ⟨x, by simp [fiber, hx]⟩

section Group

variable [Group G] [Group H]

omit [Fintype H] in
private theorem sum_translate (π : G →* H) (A : G → ℚ) (c : H) (x : G) :
    (∑ h ∈ fiber π c, A (h * x)) = histogram π A (c * π x) := by
  apply sum_bij' (fun h _ => h * x) (fun y _ => y * x⁻¹)
  · intro h hh
    simp [fiber, map_mul, (mem_filter.mp hh).2]
  · intro y hy
    simp [fiber, map_mul, (mem_filter.mp hy).2]
  · intros; simp
  · intros; simp
  · intros; rfl

omit [Fintype H] in
/-- Each nonempty deck residue contains as many elements as the kernel. -/
theorem fiber_card_eq_kernel (π : G →* H) (hπ : Function.Surjective π) (c : H) :
    (fiber π c).card = (fiber π 1).card := by
  obtain ⟨x, rfl⟩ := hπ c
  have hc := sum_translate π (fun _ => 1) 1 x
  simpa [histogram, eq_comm] using hc

/-- Lemma 5.3. The expectation of the translated dot product on a fixed deck
residue is the dot product of two histograms divided by the kernel order. -/
theorem residueMean_correlation (π : G →* H) (hπ : Function.Surjective π)
    (A B : G → ℚ) (c : H) :
    residueMean π (fun h => ∑ x, A (h * x) * B x) c =
      (∑ v : H, histogram π A (c * v) * histogram π B v) / (fiber π 1).card := by
  unfold residueMean histogram
  rw [fiber_card_eq_kernel π hπ c]
  congr 1
  rw [sum_comm]
  simp_rw [← sum_mul, sum_translate π A c]
  rw [← sum_fiberwise univ π (fun x => histogram π A (c * π x) * B x)]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  rfl

end Group

variable [DecidableEq J]

private theorem sum_children {R : Type*} [AddCommMonoid R] (π : G → H) (ρ : H → J)
    (f : G → R) (c : J) :
    (∑ v ∈ fiber ρ c, histogram π f v) = histogram (ρ ∘ π) f c := by
  unfold histogram fiber
  exact sum_fiberwise_eq_sum_filter univ _ π f |>.trans (by simp)

/-- Refining the residue of a uniform translation. Among the children of a
given residue one minimizes the exact rational conditional expectation and
attains a score at most the parent's. This applies to every level of the
congruence tower, including the last level of individual translations. -/
theorem exists_minimizing_child (π : G → H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (f : G → ℚ) (c : J) :
    ∃ v ∈ fiber ρ c,
      (∀ w ∈ fiber ρ c, residueMean π f v ≤ residueMean π f w) ∧
        residueMean π f v ≤ residueMean (ρ ∘ π) f c := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (fiber ρ c) (residueMean π f) (nonempty_fiber ρ hρ c)
  refine ⟨v, hv, hmin, ?_⟩
  have hcard (w : H) : 0 < ((fiber π w).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber π hπ w)
  have htotal : 0 < ((fiber (ρ ∘ π) c).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber _ (hρ.comp hπ) c)
  have hsum (w : H) (hw : w ∈ fiber ρ c) :
      histogram π (fun _ => residueMean π f v) w ≤ histogram π f w := by
    simpa [histogram, nsmul_eq_mul, mul_comm] using
      (le_div_iff₀ (hcard w)).mp (hmin w hw)
  have hall := sum_le_sum hsum
  rw [sum_children, sum_children] at hall
  apply (le_div_iff₀ htotal).2
  simpa [histogram, nsmul_eq_mul, mul_comm] using hall

end CoverDeck

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckSelection
section
/-!
# Choosing deck digits by the exact squared-deviation score

For one finite candidate motion on p. 21, the centered norm is independent
of the subsequent deck translation. Only correlations between the previously
selected arrays and the translated candidate contribute to the varying term.
This module computes the exact conditional expected increment from residue
histograms and proves that a deterministic minimum on each list of children
preserves the parent's bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J B : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [DecidableEq H] [Fintype B]

/-- The increment of the squared deviation when the next pack is moved by
translation `h`. Its mean at a relative bin `b` is uniform in the tile. -/
def increment (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) : ℚ :=
  ∑ b, ∑ x,
    ((candidate b (h * x) - mean b)^2 +
      2 * prior b x * (candidate b (h * x) - mean b))

/-- The part of the increment invariant under the deck translation. -/
def offset (prior candidate : B → G → ℚ) (mean : B → ℚ) : ℚ :=
  ∑ b, ∑ x, ((candidate b x - mean b)^2 - 2 * prior b x * mean b)

omit [Fintype H] in
private theorem increment_expand (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) :
    increment prior candidate mean h = offset prior candidate mean +
      2 * ∑ b, ∑ x, candidate b (h * x) * prior b x := by
  simp only [increment, offset, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hinv :
      (∑ x, (candidate b (h * x) - mean b)^2) = ∑ x, (candidate b x - mean b)^2 :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun x => (candidate b x - mean b)^2)
  calc
    _ = (∑ x, (candidate b (h * x) - mean b)^2) -
        (∑ x, 2 * prior b x * mean b) +
        ∑ x, 2 * (candidate b (h * x) * prior b x) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hinv, ← sum_sub_distrib, ← sum_add_distrib]

/-- The rational score evaluated for a residue, using two histograms for each
relative bin and a common kernel denominator. -/
def conditionalScore (π : G →* H) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : H) : ℚ :=
  offset prior candidate mean + 2 *
    ∑ b, (∑ v, histogram π (candidate b) (c * v) * histogram π (prior b) v) /
      (fiber π 1).card

/-- The computed score is the actual conditional expected increase of the
squared deviation used to choose motions in §6. -/
theorem conditionalScore_eq (π : G →* H) (hπ : Function.Surjective π)
    (prior candidate : B → G → ℚ) (mean : B → ℚ) (c : H) :
    conditionalScore π prior candidate mean c =
      residueMean π (increment prior candidate mean) c := by
  unfold conditionalScore
  simp_rw [← residueMean_correlation π hπ]
  simp_rw [residueMean, histogram, increment_expand]
  rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm]
  have hk : (fiber π c).card ≠ 0 := by
    obtain ⟨x, hx⟩ := hπ c
    exact card_ne_zero.mpr ⟨x, by simp [fiber, hx]⟩
  have hn : ((fiber π c).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn, mul_div_assoc]
  simp only [div_eq_mul_inv, sum_mul]

/-- Choose the first minimum from an ordered list of children. -/
def chooseResidue (score : H → ℚ) (children : List H) : Option H :=
  children.argmin score

/-- The deterministic choice computed from the histograms is a child and its
expected squared-deviation increment is no greater than at the previous level. -/
theorem chooseResidue_le_parent [DecidableEq J] (π : G →* H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : J) (children : List H) (hchildren : ∀ v, v ∈ children ↔ ρ v = c) :
    ∃ v, chooseResidue (conditionalScore π prior candidate mean) children = some v ∧
      ρ v = c ∧ residueMean π (increment prior candidate mean) v ≤
        residueMean (ρ ∘ π) (increment prior candidate mean) c := by
  obtain ⟨w, hw, _, hwle⟩ :=
    exists_minimizing_child (⇑π) hπ ρ hρ (increment prior candidate mean) c
  have hw' : w ∈ children := (hchildren w).2 (mem_filter.mp hw).2
  cases hh : children.argmin (conditionalScore π prior candidate mean) with
  | none =>
    exact False.elim (List.not_mem_nil (List.argmin_eq_none.mp hh ▸ hw'))
  | some v =>
    refine ⟨v, hh, (hchildren v).mp (List.argmin_mem hh), ?_⟩
    have hle := List.le_of_mem_argmin hw' hh
    rw [conditionalScore_eq π hπ, conditionalScore_eq π hπ] at hle
    exact hle.trans hwle

end CoverDeck

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScoreMath
section
/-! # Comparing the natural dot products with the exact conditional variance score

The old centered array is its nonnegative physical count minus a binwise rational mean.
The omitted mean contributes the same amount for every possible translation. Thus
sorting by unsigned integer dot products orders the actual rational conditional scores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open CoverDeck Finset

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- The natural numerator formed from raw physical count arrays. -/
def numerator (π : G →* H) (A C : B → G → ℕ) (c : H) : ℕ :=
  ∑ b, ∑ v, histogram π (C b) (c*v) * histogram π (A b) v

omit [Fintype B] [Fintype H] in
private theorem shifted_hist (π : G →* H) (hπ : Function.Surjective π) (f : G → ℕ)
    (s : ℚ) (v : H) : histogram π (fun g => (f g : ℚ) - s) v =
      ((histogram π f v : ℕ) : ℚ) - (fiber π 1).card * s := by
  simp only [histogram, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum]
  rw [fiber_card_eq_kernel π hπ v]

omit [Fintype B] [Fintype H] in
private theorem cast_hist (π : G →* H) (f : G → ℕ) (v : H) :
    histogram π (fun g => (f g : ℚ)) v = ((histogram π f v : ℕ) : ℚ) := by
  simp [histogram]

private theorem dot_shift (π : G →* H) (hπ : Function.Surjective π) (A C : G → ℕ) (s : ℚ) (c : H) :
    (∑ v, histogram π (fun g => (C g : ℚ)) (c*v) * histogram π (fun g => (A g : ℚ) - s) v) =
      ((∑ v, histogram π C (c*v)*histogram π A v : ℕ) : ℚ) -
        (∑ v, ((histogram π C v : ℕ) : ℚ)) * ((fiber π 1).card * s) := by
  simp only [cast_hist, shifted_hist π hπ, mul_sub, sum_sub_distrib, ← sum_mul, Nat.cast_sum, Nat.cast_mul]
  have he : (∑ i, ((histogram π C (c*i) : ℕ) : ℚ)) = ∑ i, ((histogram π C i : ℕ) : ℚ) :=
    Equiv.sum_comp (Equiv.mulLeft c) (fun v => ((histogram π C v : ℕ) : ℚ))
  rw [he]

/-- For a fixed candidate the exact rational score equals a translation-independent
offset plus a positive multiple of the nonnegative integer numerator. -/
theorem score_affine (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) :
    ∃ K : ℚ, ∀ c, conditionalScore π (fun b g => (A b g : ℚ) - base b)
      (fun b g => (C b g : ℚ)) mean c = K + 2 * (numerator π A C c : ℚ) / (fiber π 1).card := by
  let den : ℚ := (fiber π 1).card
  refine ⟨offset (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean -
    2 * (∑ b, (∑ v, ((histogram π (C b) v : ℕ) : ℚ)) * (den * base b)) / den, ?_⟩
  intro c
  simp only [conditionalScore, dot_shift π hπ, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    numerator, Nat.cast_sum, Nat.cast_mul, den]
  ring

/-- The order computed from the unsigned dot products is exactly the order used by
the paper's conditional-expectation rule on centered arrays, ties included. -/
theorem score_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean c ≤
      conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean d ↔
      numerator π A C c ≤ numerator π A C d := by
  obtain ⟨K,h⟩ := score_affine π hπ A C base mean
  have hn : 0 < (fiber π 1).card := Finset.card_pos.mpr ⟨1, by simp [fiber]⟩
  rw [h c, h d, add_le_add_iff_left, div_le_div_iff_of_pos_right (show (0:ℚ) < (fiber π 1).card by exact_mod_cast hn),
    mul_le_mul_iff_right₀ (show (0:ℚ) < 2 by norm_num), Nat.cast_le]

/-- The same comparison orders the actual conditional expected squared deviations. -/
theorem expected_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) c ≤
      residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) d ↔
      numerator π A C c ≤ numerator π A C d := by
  rw [← conditionalScore_eq π hπ, ← conditionalScore_eq π hπ]
  exact score_le_iff π hπ A C base mean c d

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateMath
section
/-! # Exact finite-candidate comparison before deck refinement

For different candidates the centered norm in §6 varies. A full first-level
score retains the sum of squares, the translated correlation and the rational
mean correction. Positive and negative integer numerators are kept separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open CoverDeck Finset

variable {B G : Type*} [Fintype B] [Fintype G] [Group G]

/-- The positive terms in the cleared-denominator score for one finite candidate. -/
def positive (D : ℕ) (A C : B → G → ℕ) : ℕ :=
  ∑ t, (D * Fintype.card G * (∑ g, C t g * C t g) +
    2*D*(∑ g, A t g)*(∑ g, C t g))

/-- Cleared-denominator contribution of the previously centered mean plus the current mean. -/
def negative (T : B → ℕ) (C : B → G → ℕ) : ℕ :=
  ∑ t, 2*Fintype.card G * T t * ∑ g, C t g

/-- The exact score of a candidate before its deck digits are exposed. -/
def uniformScore (A C : B → G → ℕ) (base mean : B → ℚ) : ℚ :=
  (∑ h, increment (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean h) / Fintype.card G

private theorem unshifted (A C : B → G → ℕ) (base mean : B → ℚ) :
    uniformScore A C base mean =
      ∑ t, ((∑ g, (((C t g : ℚ) - mean t)^2 - 2*((A t g : ℚ) - base t)*mean t)) +
        2*((∑ g, (C t g : ℚ)) * ((∑ g, (A t g : ℚ)) - Fintype.card G * base t) / Fintype.card G)) := by
  let π : G →* PUnit.{1} := 1
  have hπ : Function.Surjective π := fun v => ⟨1, Subsingleton.elim ..⟩
  have h := conditionalScore_eq π hπ (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean PUnit.unit
  have hf (u : PUnit.{1}) : fiber π u = Finset.univ := by ext; simp [fiber]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [uniformScore, conditionalScore, offset, residueMean, histogram, hf, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fintype.card_unique, Nat.cast_one, one_mul] using h.symm

omit [Fintype B] [Group G] in
private theorem squareSum (A C : G → ℕ) (base mean : ℚ) :
    (∑ g, (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean)) =
      (∑ g, (C g : ℚ)*(C g : ℚ)) - 2*(∑ g, (C g : ℚ))*mean +
        (Fintype.card G : ℚ)*mean^2 - 2*((∑ g, (A g : ℚ)) - Fintype.card G * base)*mean := by
  have term (g) : (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean) =
      ((C g : ℚ)*(C g : ℚ) - (C g : ℚ)*(2*mean) + mean^2) - ((A g : ℚ)-base)*(2*mean) := by ring
  simp only [term, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The exact rational score after multiplication by the common positive denominator
differs from the signed integer numerator by a candidate-independent constant. -/
theorem scaled_eq (D : ℕ) (T : B → ℕ) (A : B → G → ℕ) (base mean : B → ℚ)
    (hT : ∀ t, (D : ℚ)*(base t + mean t) = (T t : ℚ)) :
    ∃ K : ℚ, ∀ C : B → G → ℕ,
      (D : ℚ)*Fintype.card G * uniformScore A C base mean =
        K + ((positive D A C : ℕ) : ℚ) - ((negative T C : ℕ) : ℚ) := by
  let n : ℚ := Fintype.card G
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := G)).ne'
  refine ⟨∑ t, (D : ℚ)*n*(n*mean t^2 - 2*((∑ g, (A t g : ℚ))-n*base t)*mean t), ?_⟩
  intro C
  rw [unshifted, positive, negative]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [squareSum, ← hT t]
  change (D : ℚ)*n * (((∑ g, (C t g : ℚ)*(C t g : ℚ)) - 2*(∑ g, (C t g : ℚ))*mean t +
    n*mean t^2 - 2*((∑ g, (A t g : ℚ)) - n*base t)*mean t) +
    2*((∑ g, (C t g : ℚ))*((∑ g, (A t g : ℚ)) - n*base t)/n)) = _
  dsimp only [n] at hn ⊢
  field_simp
  ring

/-- Cross-addition of the two unsigned channels compares the complete rational scores. -/
theorem score_le_iff (D : ℕ) (hD : 0 < D) (T : B → ℕ) (A C C' : B → G → ℕ)
    (base mean : B → ℚ) (hT : ∀ t, (D : ℚ)*(base t+mean t) = T t) :
    uniformScore A C base mean ≤ uniformScore A C' base mean ↔
      positive D A C + negative T C' ≤ positive D A C' + negative T C := by
  obtain ⟨K,hK⟩ := scaled_eq D T A base mean hT
  have hn : (0:ℚ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  rw [← mul_le_mul_iff_right₀ (mul_pos hd hn), hK C, hK C']
  constructor
  · intro h
    exact_mod_cast (show ((positive D A C : ℕ) : ℚ) + negative T C' ≤
      ((positive D A C' : ℕ) : ℚ) + negative T C by linarith)
  · intro h
    have h' : ((positive D A C : ℕ) : ℚ) + negative T C' ≤ ((positive D A C' : ℕ) : ℚ) + negative T C := by
      exact_mod_cast h
    linarith

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckMeanMath
section
/-! # Integer numerators for the pack means

A fixed finite rational candidate distribution admits integer weights with
one positive denominator. Uniform deck posttranslation makes its mean
independent of the destination tile. Consequently the running mean
numerator needs only one weighted sum of the candidate bin totals per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

variable {J B G : Type*} [Fintype J]

/-- Common natural numerators for a finite rational probability distribution,
including candidates of probability zero. Their sum is the denominator. -/
theorem common_probability_denominator (prob : J → ℚ) (hn : ∀ c, 0 ≤ prob c)
    (hs : ∑ c, prob c = 1) :
    ∃ (P : ℕ) (pnum : J → ℕ), 0 < P ∧ ∑ c, pnum c = P ∧
      (∀ c, prob c = (pnum c : ℚ)/P) ∧ ∀ c, pnum c ≤ P := by
  let P := ∏ c, (prob c).den
  let pnum (c : J) := (prob c).num.natAbs * (P / (prob c).den)
  have hp : 0 < P := Finset.prod_pos (fun c _ => (prob c).den_pos)
  have hcast (c : J) : (pnum c : ℚ) = P * prob c := by
    have hdiv : (prob c).den ∣ P :=
      Finset.dvd_prod_of_mem (fun j : J => (prob j).den) (Finset.mem_univ c)
    have habs : ((prob c).num.natAbs : ℚ) = ((prob c).num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ))
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hn c)))
    dsimp only [pnum]
    rw [Nat.cast_mul,Nat.cast_div_charZero hdiv,habs]
    calc
      _ = (P : ℚ) * (((prob c).num : ℚ) / (prob c).den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  have hsum : ∑ c, pnum c = P := by
    have he : (∑ c, (pnum c : ℚ)) = P := by simp_rw [hcast]; rw [← Finset.mul_sum,hs,mul_one]
    exact_mod_cast he
  refine ⟨P,pnum,hp,hsum,?_,?_⟩
  · intro c
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr
    rw [hcast,mul_comm]
  · intro c
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (pnum j)) (Finset.mem_univ c)).trans_eq hsum

variable [Fintype G]

/-- The integer weighted bin total over all candidate motions and deck tiles. -/
def weighted (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) : ℕ :=
  ∑ c, pnum c * ∑ g, counts c b g

/-- The weighted total is bounded by the common bin bound times the mass of
the integer candidate weights. -/
theorem weighted_le (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) {R : ℕ}
    (h : ∀ c, ∑ g, counts c b g ≤ R) : weighted pnum counts b ≤ (∑ c, pnum c) * R := by
  simpa only [weighted,Finset.sum_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ => Nat.mul_le_mul_left (pnum c) (h c))

variable [Group G]

/-- Expectation at tile `x` of an independently uniform deck translation of
the candidate chosen with rational probability `prob`. -/
def mean (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) : ℚ :=
  ∑ c, prob c * ((∑ h, (counts c b (h*x) : ℚ)) / Fintype.card G)

/-- Deck averaging removes the dependence on the destination tile. -/
theorem mean_eq (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) :
    mean prob counts b x = ∑ c, prob c * ((∑ g, (counts c b g : ℚ)) / Fintype.card G) := by
  apply Finset.sum_congr rfl
  intro c _
  have he : (∑ h, (counts c b (h*x) : ℚ)) = ∑ g, (counts c b g : ℚ) :=
    Equiv.sum_comp (Equiv.mulRight x) (fun g => (counts c b g : ℚ))
  rw [he]

/-- Multiplication by the candidate denominator times the deck order clears
the exact mean to its weighted natural numerator. -/
theorem scaled_mean {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * mean prob counts b x = (weighted pnum counts b : ℚ) := by
  have hP : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [mean_eq,weighted,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum,hprob]
  apply Finset.sum_congr rfl
  intro c _
  field_simp
  exact Finset.mul_sum ..

/-- Updating the prior numerator by one weighted table computes exactly the
scaled sum of the previous mean and the new pack mean. -/
theorem scaled_update {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ)
    (old : B → ℕ) (base : B → ℚ)
    (hbase : ∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = old b) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (base b + mean prob counts b x) =
      ((old b + weighted pnum counts b : ℕ) : ℚ) := by
  rw [mul_add,hbase,scaled_mean hp hprob,Nat.cast_add]

/-- Summing the weighted numerators of any prefix of packs gives the exact
scaled accumulated mean, even for different candidate weights sharing a denominator. -/
theorem scaled_prefix {A : Type*} (s : Finset A) {P : ℕ} (hp : 0 < P)
    {prob : A → J → ℚ} {pnum : A → J → ℕ}
    (hprob : ∀ a c, prob a c = (pnum a c : ℚ)/P) (counts : A → J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (∑ a ∈ s, mean (prob a) (counts a) b x) =
      ((∑ a ∈ s, weighted (pnum a) (counts a) b : ℕ) : ℚ) := by
  rw [Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => scaled_mean hp (hprob a) (counts a) b x

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameMixing
section
/-!
# The analytic steps in finite frame mixing

In the Hecke correspondence of Lemma 5.2, the individual branch values depend
on a choice of representative. Only the sum and the sum of squares need to be
continuous on the quotient. The variance identity forces every branch of a
stationary harmonic function to have the same value. Cesàro averaging then
converges in the uniform norm by compactness and telescoping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open Filter Finset MeasureTheory Set
open scoped Topology

/-- A stationary finite correspondence fixes a harmonic function on every branch.
The assumptions concern the two symmetric sums that descend to the quotient. -/
theorem branch_eq_of_stationary {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → ℝ) (branch : X → I → ℝ) (hf : Continuous f)
    (hmean : ∀ x, ∑ i, branch x i = (Fintype.card I : ℝ) * f x)
    (hsecond : Continuous (fun x => ∑ i, (branch x i)^2))
    (hstationary : (∫ x, ∑ i, (branch x i)^2 ∂μ) =
      ∫ x, (Fintype.card I : ℝ) * (f x)^2 ∂μ) (x : X) (i : I) :
    branch x i = f x := by
  let gap (t : X) := (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2
  have hgap (t : X) : gap t = ∑ j, (branch t j - f t)^2 := by
    simp only [gap, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hmean]
    ring
  have hn : 0 ≤ gap := fun t => by rw [hgap]; positivity
  have hc : Continuous gap := hsecond.sub (continuous_const.mul (hf.pow 2))
  have hInt : ∫ t, gap t ∂μ = 0 := by
    rw [show gap = (fun t => (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2) from rfl,
      integral_sub, hstationary, sub_self]
    · exact hsecond.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (hf.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hx : gap x = 0 := by
    by_contra hne
    exact (integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hne).ne'
      hInt
  have hi := single_le_sum (f := fun j => (branch x j - f x)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [← hgap, hx] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cesàro average of the first positive number of iterates, starting with the identity. -/
noncomputable def mean (P : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ j ∈ range (n + 1), P^[j] f

private theorem sum_displace (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (∑ j ∈ range n, P^[j] f) - ∑ j ∈ range n, P^[j] f = P^[n] f - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, map_add, Function.iterate_succ_apply' P]
    rw [show P (∑ j ∈ range n, P^[j] f) = (P^[n] f - f) + ∑ j ∈ range n, P^[j] f from
      sub_eq_iff_eq_add.mp ih]
    abel

/-- Telescoping gives the difference of the last and first iterates divided by length. -/
theorem mean_displacement (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (mean P f n) - mean P f n = ((n : ℝ) + 1)⁻¹ • (P^[n+1] f - f) := by
  rw [mean, map_smul, ← smul_sub, sum_displace]

private theorem iter_bound (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖P^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hP _).trans ih

/-- A contraction has asymptotically fixed Cesàro averages. -/
theorem mean_asymptotically_fixed (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) :
    Tendsto (fun n => P (mean P f n) - mean P f n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (‖f‖ + ‖f‖))
    (fun _ => norm_nonneg _)
  · intro n
    rw [mean_displacement, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (iter_bound P hP f (n+1)) le_rfl)) (by positivity)
  · simpa [mul_comm] using ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.const_mul (‖f‖ + ‖f‖)

/-- A continuous invariant statistic selects the limit of relatively compact
Cesàro averages. In the frame-space application the statistic is integration. -/
theorem mean_tendsto (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (A : E →L[ℝ] ℝ) (hA : ∀ x, A (P x) = A x) (f g : E)
    (hcompact : IsCompact (closure (range (mean P f))))
    (hfixed : ∀ x, P x = x → A x = A f → x = g) :
    Tendsto (mean P f) atTop (𝓝 g) := by
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro x _ hx
  obtain ⟨s, hs, hlim⟩ := hx.tendsto_subseq
  apply hfixed
  · have lim := ((P.continuous.continuousAt.tendsto.comp hlim).sub hlim)
    have lim0 := (mean_asymptotically_fixed P hP f).comp hs.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique lim lim0)
  · have hiter (j : ℕ) : A (P^[j] f) = A f := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', hA, ih]
    have hav (n : ℕ) : A (mean P f n) = A f := by
      simp [mean, map_smul, map_sum, hiter, smul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]
    apply tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hlim)
    simp [Function.comp_def, hav]

end CoverFrameMixing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameCompactness
section
/-!
# Compactness of the averages on a homogeneous frame space

Small right translations move a continuous function little in the sup norm,
uniformly on a compact frame space. For a translation-equivariant contraction
the same bound holds for every Cesàro average. Open orbit maps then give
equicontinuity, so Arzelà–Ascoli supplies compactness in the sup norm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open BoundedContinuousFunction Filter Finset Set
open scoped Topology

private theorem norm_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (j : ℕ) :
    ‖P^[j] f‖ ≤ ‖f‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hP _).trans ih

/-- Averages of iterates of a contraction preserve the sup-norm bound. -/
theorem norm_mean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖mean P f n‖ ≤ ‖f‖ := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ j ∈ range (n+1), ‖f‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_iter_le P hP f j))
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]

private theorem mean_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (f g : E) (n : ℕ) :
    mean P (f - g) n = mean P f n - mean P g n := by
  have h (i : ℕ) : P^[i] (f - g) = P^[i] f - P^[i] g := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply' P, ih, map_sub]
  simp only [mean, h, sum_sub_distrib, smul_sub]

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace G] [One G]

/-- Right translation of a bounded continuous function by a motion of the host. -/
noncomputable def translate (move : X → G → X) (hmove : Continuous (Function.uncurry move))
    (g : G) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  mkOfCompact ⟨fun x => f (move x g), f.continuous.comp (hmove.comp (continuous_id.prodMk
    continuous_const))⟩

omit [One G] in
private theorem mean_translate (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f))
    (g : G) (f : X →ᵇ ℝ) (n : ℕ) :
    mean P (translate move hm g f) n = translate move hm g (mean P f n) := by
  have h (j : ℕ) : P^[j] (translate move hm g f) = translate move hm g (P^[j] f) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply' P, ih, heq]
  ext x
  simp only [mean, h]
  simp [translate, BoundedContinuousFunction.sum_apply]

/-- Translation equivariance of the operator controls all translated Cesàro averages. -/
theorem averages_equicontinuous (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    Equicontinuous (fun (n : ℕ) (x : X) => mean P f n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let good : Set (X × G) := {p | dist (f p.1) (f (move p.1 p.2)) < ε}
  have ho : IsOpen good := isOpen_lt ((f.continuous.comp continuous_fst).dist
    (f.continuous.comp hm)) continuous_const
  obtain ⟨U, V, _, hv, hu, hone, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1:G))) ho (by
      rintro ⟨x,g⟩ ⟨_, rfl : g = 1⟩; simpa [good, h1] using hε)
  have hs : move x '' V ∈ 𝓝 x := (hop x V hv).mem_nhds ⟨1, hone rfl, h1 _⟩
  filter_upwards [hs] with y hy
  obtain ⟨g, hg, rfl⟩ := hy
  intro n
  have hdist : dist f (translate move hm g f) < ε :=
    (BoundedContinuousFunction.dist_lt_iff_of_compact hε).mpr
      (fun z => huv (show (z, g) ∈ U ×ˢ V from ⟨hu (mem_univ z), hg⟩))
  calc
    dist (mean P f n x) (mean P f n (move x g))
      ≤ dist (mean P f n) (translate move hm g (mean P f n)) :=
        BoundedContinuousFunction.dist_coe_le_dist (f := mean P f n) (g := translate move hm g (mean P f n)) x
    _ = ‖mean P (f - translate move hm g f) n‖ := by
      rw [← mean_translate move hm P heq, dist_eq_norm, mean_sub]
    _ ≤ ‖f - translate move hm g f‖ := norm_mean_le P hP _ _
    _ < ε := by rwa [← dist_eq_norm]

/-- Relative compactness in the uniform norm of all the frame averages. -/
theorem averages_compact (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    IsCompact (closure (Set.range (mean P f))) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-‖f‖) ‖f‖) isCompact_Icc
  · rintro _ x ⟨n, rfl⟩
    have h := (BoundedContinuousFunction.norm_coe_le_norm (mean P f n) x).trans
      (norm_mean_le P hP f n)
    exact abs_le.mp h
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(Metric.equicontinuousAt_iff_right.mp
      (averages_equicontinuous move hm h1 hop P hP heq f x)) ε hε] with y h
    rintro ⟨_,n,rfl⟩
    exact h n

end CoverFrameMixing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameOperator
section
/-!
# The Hecke operator on bounded continuous functions

The frame space is the right coset quotient, with its quotient topology.
The Hecke branches give a positive linear contraction on this space
and commute with its right translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Set Finset
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G)

private theorem coset_open : IsOpenMap (coset Γ) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have heq : coset Γ ⁻¹' (coset Γ '' U) = ⋃ a : Γ, (fun g : G => (a:G) * g) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have ha := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
      exact ⟨⟨x*y⁻¹, ha⟩, y, hy, by simp⟩
    · rintro ⟨a,y,hy,rfl⟩
      exact ⟨y,hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp))⟩
  change IsOpen (coset Γ ⁻¹' (coset Γ '' U))
  rw [heq]
  exact isOpen_iUnion fun a => isOpenMap_mul_left _ _ hU

/-- The quotient map to the right cosets is continuous, open and surjective. -/
theorem coset_openQuotient : IsOpenQuotientMap (coset Γ) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap (coset_open Γ) isQuotientMap_quotient_mk'

/-- Right translations vary continuously in both the frame and the translating group element. -/
theorem rightMul_continuous :
    Continuous (Function.uncurry (fun (x : Cosets Γ) (g : G) => rightMul Γ g x)) := by
  apply ((coset_openQuotient Γ).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  exact (coset_openQuotient Γ).continuous.comp continuous_mul

/-- Small right translations fill neighborhoods of each frame. -/
theorem rightMul_openOrbit (x : Cosets Γ) : IsOpenMap (fun g => rightMul Γ g x) := by
  obtain ⟨a,rfl⟩ := (coset_openQuotient Γ).surjective x
  exact (coset_open Γ).comp (isOpenMap_mul_left a)

variable [Fintype (Cosets (intersection Γ z))]

private theorem continuous_average (f : Cosets Γ →ᵇ ℝ) : Continuous (average Γ z f) := by
  apply (coset_openQuotient Γ).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : G => _ * ∑ i, f (branch Γ z x i))
  apply continuous_const.mul
  apply continuous_finsetSum
  rintro ⟨a⟩ _
  exact f.continuous.comp ((coset_openQuotient Γ).continuous.comp
    (continuous_const.mul continuous_id))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem card_pos : (0:ℝ) < Fintype.card (Cosets (intersection Γ z)) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact_mod_cast Fintype.card_pos

omit [IsTopologicalGroup G] in
private theorem sum_estimate (f : Cosets Γ →ᵇ ℝ) (x : G) :
    ‖average Γ z f (coset Γ x)‖ ≤ ‖f‖ := by
  have h := card_pos Γ z
  rw [average_coset, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  calc
    _ ≤ _ * (∑ _i : Cosets (intersection Γ z), ‖f‖) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => f.norm_coe_le_norm _))
        (by positivity)
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ h.ne']

/-- The finite Hecke average as a linear contraction on bounded continuous functions. -/
noncomputable def operator [CompactSpace (Cosets Γ)] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] (Cosets Γ →ᵇ ℝ) :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] (Cosets Γ →ᵇ ℝ) := {
    toFun := fun f => mkOfCompact ⟨average Γ z f, continuous_average Γ z f⟩
    map_add' := by
      intro f g
      ext ⟨x⟩
      change _ * (∑ i, (f + g) (branch Γ z x i)) = _ * (∑ i, f (branch Γ z x i)) +
        _ * (∑ i, g (branch Γ z x i))
      simp only [BoundedContinuousFunction.add_apply, sum_add_distrib, mul_add]
    map_smul' := by
      intro c f
      ext ⟨x⟩
      change _ * (∑ i, (c • f) (branch Γ z x i)) = c * (_ * ∑ i, f (branch Γ z x i))
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, ← mul_sum]
      ring }
  L.mkContinuous 1 (by
    intro f
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    rintro ⟨x⟩
    exact sum_estimate Γ z f x)

/-- Evaluation on an actual frame. -/
theorem operator_apply [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) (x : Cosets Γ) :
    operator Γ z f x = average Γ z f x := rfl

/-- The sup norm contracts. -/
theorem operator_norm_le [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    ‖operator Γ z f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  rintro ⟨x⟩
  exact sum_estimate Γ z f x

/-- The branches commute with a common right translation of the frame. -/
theorem operator_translate [CompactSpace (Cosets Γ)] (g : G) (f : Cosets Γ →ᵇ ℝ) :
    operator Γ z (CoverFrameMixing.translate _ (rightMul_continuous Γ) g f) =
    CoverFrameMixing.translate _ (rightMul_continuous Γ) g (operator Γ z f) := by
  ext ⟨x⟩
  change _ * (∑ i, f (rightMul Γ g (branch Γ z x i))) = _ * (∑ i, f (branch Γ z (x*g) i))
  congr 1
  apply sum_congr rfl
  rintro ⟨a⟩ _
  change f (coset Γ (z*a*x*g)) = f (coset Γ (z*a*(x*g)))
  rw [mul_assoc]

/-- The Cesàro averages of the Hecke operator are relatively compact in the uniform norm. -/
theorem average_compact [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    IsCompact (closure (Set.range (CoverFrameMixing.mean (operator Γ z) f))) := by
  apply CoverFrameMixing.averages_compact _ (rightMul_continuous Γ) _ (rightMul_openOrbit Γ)
    (operator Γ z) (operator_norm_le Γ z) (operator_translate Γ z)
  rintro ⟨x⟩
  change coset Γ (x*1) = coset Γ x
  rw [mul_one]

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameConvergence
section
/-!
# Ergodicity of the compact Hecke correspondence

For a compact frame quotient, preservation of full-support Haar measure and
density of the subgroup generated by the lattice and its commensurator element
force every harmonic continuous function to be constant. This identifies the
uniform limit of the actual Hecke Cesàro averages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction MeasureTheory Set Finset Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem branch_sum (f : Cosets Γ → ℝ) (x : G) :
    ∑ i, f (branch Γ z x i) = (Fintype.card (Cosets (intersection Γ z)) : ℝ) *
      average Γ z f (coset Γ x) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [average_coset, mul_inv_cancel_left₀ (by positivity)]

private def leftInvariants (f : Cosets Γ → ℝ) : Subgroup G where
  carrier := {a | ∀ x, f (coset Γ (a*x)) = f (coset Γ x)}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb x; rw [mul_assoc, ha, hb]
  inv_mem' := by intro a ha x; simpa using (ha (a⁻¹*x)).symm

private theorem invariants_closed (f : Cosets Γ →ᵇ ℝ) : IsClosed (leftInvariants Γ f : Set G) := by
  have h : (leftInvariants Γ f : Set G) = ⋂ x : G, {a | f (coset Γ (a*x)) = f (coset Γ x)} := by
    ext a; simp [leftInvariants]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (f.continuous.comp
    ((coset_openQuotient Γ).continuous.comp (continuous_id.mul continuous_const))) continuous_const

variable [CompactSpace (Cosets Γ)] [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]

/-- Harmonic functions of the finite Hecke correspondence are constant under density and stationarity. -/
theorem harmonic_const (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (f : Cosets Γ →ᵇ ℝ) (hfixed : operator Γ z f = f) :
    f = const (Cosets Γ) (f (coset Γ 1)) := by
  let value (x : Cosets Γ) i := f (branch Γ z x.out i)
  let card : ℝ := Fintype.card (Cosets (intersection Γ z))
  have hout (x : Cosets Γ) : coset Γ x.out = x := Quotient.out_eq x
  have hav (x : Cosets Γ) : ∑ i, value x i = card * f x := by
    rw [show (∑ i, value x i) = card * operator Γ z f (coset Γ x.out) from branch_sum Γ z _ _,
      hout, hfixed]
  have hs (x : Cosets Γ) : ∑ i, (value x i)^2 = card * operator Γ z (f*f) x := by
    calc
      _ = ∑ i, (f*f) (branch Γ z x.out i) := by simp [value, sq]
      _ = card * operator Γ z (f*f) (coset Γ x.out) := branch_sum Γ z _ _
      _ = _ := by rw [hout]
  have hv (x : Cosets Γ) (i) : value x i = f x := by
    apply CoverFrameMixing.branch_eq_of_stationary μ f value f.continuous hav
    · simp_rw [hs]
      exact continuous_const.mul (operator Γ z (f*f)).continuous
    · simp_rw [hs, integral_const_mul, hμ, sq, mul_apply]
      rfl
  have hzinv : z ∈ leftInvariants Γ f := by
    intro x
    have hx : coset Γ (coset Γ x).out = coset Γ x := Quotient.out_eq _
    obtain ⟨a,ha⟩ : ∃ a : Γ, x = (a:G) * (coset Γ x).out := by
      have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact hx)
      exact ⟨⟨x * (coset Γ x).out⁻¹, hmem⟩, by simp⟩
    have h := hv (coset Γ x) (coset (intersection Γ z) a)
    change f (coset Γ (z * a * (coset Γ x).out)) = f (coset Γ x) at h
    rwa [mul_assoc, ← ha] at h
  have hsub : Subgroup.closure ((Γ:Set G) ∪ {z}) ≤ leftInvariants Γ f := by
    rw [Subgroup.closure_le]
    rintro a (ha|rfl)
    · intro x
      apply congrArg f
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using Γ.inv_mem ha)
    · exact hzinv
  have hall : ∀ a : G, a ∈ leftInvariants Γ f := fun a =>
    closure_minimal hsub (invariants_closed Γ f) (hdense a)
  ext ⟨a⟩
  change f (coset Γ a) = f (coset Γ 1)
  simpa only [mul_one] using (hall a : ∀ x, f (coset Γ (a*x)) = f (coset Γ x)) 1

/-- Integration as a bounded linear observable on the compact quotient. -/
noncomputable def observable (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] ℝ :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := by
      intro f g
      exact integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    map_smul' := by intro c f; exact integral_const_mul c _ }
  L.mkContinuous (μ.real univ) (fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f.norm_coe_le_norm)))

omit [IsTopologicalGroup G] in
/-- The observable gives the ordinary real integral against the quotient measure. -/
theorem observable_apply (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] (f : Cosets Γ →ᵇ ℝ) :
    observable Γ μ f = ∫ x, f x ∂μ := rfl

/-- Uniform convergence of the finite Hecke means to the Haar integral. -/
theorem frame_means_tendsto (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) (f : Cosets Γ →ᵇ ℝ) :
    Tendsto (CoverFrameMixing.mean (operator Γ z) f) atTop
      (𝓝 (const (Cosets Γ) (∫ x, f x ∂μ))) := by
  apply CoverFrameMixing.mean_tendsto _ (operator_norm_le Γ z) (observable Γ μ)
    (fun u => by simpa [observable_apply] using hμ u) _ _ (average_compact Γ z f)
  intro g hg hi
  have hc := harmonic_const Γ z μ hμ hdense g hg
  rw [observable_apply, observable_apply, hc] at hi
  exact hc.trans (congrArg (const (Cosets Γ)) (by simpa using hi))

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameBins
section
/-!
# One rational distribution for all the frame bins

At every sufficiently large Cesàro length the finite rational distribution
on words approximates the Haar masses of every set in a prescribed finite
family of Borel continuity sets, uniformly in the starting frame. The upper
estimate uses a continuous thickening of the closure. The same estimate for
the complement gives the lower estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Finset Filter MeasureTheory Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

/-- Expectation over the actual finite rational word distribution. -/
noncomputable def wordMean (n : ℕ) (x : G) (f : Cosets Γ → ℝ) : ℝ :=
  ∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ) *
    f (coset Γ (motion (step Γ z) s.1 s.2 * x))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_mono {f h : Cosets Γ → ℝ} (le : f ≤ h) (n : ℕ) (x : G) :
    wordMean Γ z n x f ≤ wordMean Γ z n x h := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left (le _) (Rat.cast_nonneg.mpr (weight_pos _ s).le)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_compl (n : ℕ) (x : G) (B : Set (Cosets Γ)) :
    wordMean Γ z n x (Bᶜ.indicator (fun _ => 1)) + wordMean Γ z n x (B.indicator (fun _ => 1)) = 1 := by
  classical
  have hind (y : Cosets Γ) :
      Bᶜ.indicator (fun _ => (1 : ℝ)) y + B.indicator (fun _ => (1 : ℝ)) y = 1 := by
    by_cases h : y ∈ B <;> simp [Set.indicator, h]
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp only [wordMean, ← sum_add_distrib, ← mul_add, hind, mul_one]
  exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n

variable [CompactSpace (Cosets Γ)]

/-- The bounded-function average and the finite rational word expectation agree at every frame. -/
theorem mean_eq_wordMean (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    CoverFrameMixing.mean (operator Γ z) f n (coset Γ x) = wordMean Γ z n x f := by
  have it (i : ℕ) : (fun y => (operator Γ z)^[i] f y) = (average Γ z)^[i] f := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (average Γ z)]
      exact congrArg (average Γ z) ih
  rw [wordMean, ← cesaro_words]
  simp only [CoverFrameMixing.mean, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    BoundedContinuousFunction.sum_apply, sum_fin_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro j hj
  simpa only [dite_eq_left (mem_range.mp hj)] using congrFun (it j) (coset Γ x)

variable [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

private theorem eventually_upper [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : Set (Cosets Γ)) (hB : μ (frontier B) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : G, wordMean Γ z n x (B.indicator (fun _ => 1)) < μ.real B + ε := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Cosets Γ)
  have hpos (j : ℕ) : 0 < (1:ℝ) / (j+1) := by positivity
  let f (j : ℕ) : Cosets Γ →ᵇ ℝ := mkOfCompact
    ⟨fun y => (thickenedIndicator (hpos j) (closure B) y : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hpos j) (closure B)).continuous⟩
  have hconv : Tendsto (fun j => ∫ y, f j y ∂μ) atTop (𝓝 (μ.real B)) := by
    have h := tendsto_integral_thickenedIndicator_of_isClosed μ (isClosed_closure (s:=B))
      hpos tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Measure.real_def, measure_closure_of_null_frontier hB] at h
  obtain ⟨j,hj⟩ := (hconv.eventually_lt_const (by linarith : μ.real B < μ.real B + ε / 2)).exists
  have hdom : B.indicator (fun _ => (1:ℝ)) ≤ f j := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact NNReal.coe_le_coe.mpr (one_le_thickenedIndicator_apply _ (hpos j) (subset_closure hy))
    · rw [indicator_of_notMem hy]
      exact (thickenedIndicator (hpos j) (closure B) y).coe_nonneg
  have hnear := Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hdense (f j)) (ε/2) (by linarith)
  filter_upwards [hnear] with n hn x
  have h := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (coset Γ x)) hn
  change dist (CoverFrameMixing.mean (operator Γ z) (f j) n (coset Γ x)) (∫ y, f j y ∂μ) < ε/2 at h
  rw [mean_eq_wordMean, Real.dist_eq] at h
  linarith [(abs_lt.mp h).2, wordMean_mono Γ z hdom n x]

/-- Lemma 5.2's uniform bin estimate on a compact metrizable frame quotient.
The same finite rational sample distribution works for every starting frame and every listed bin. -/
theorem finite_frame_bins [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    {I : Type*} [Finite I] (B : I → Set (Cosets Γ)) (hB : ∀ i, MeasurableSet (B i))
    (hnull : ∀ i, μ (frontier (B i)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (i : I) (x : G),
      |wordMean Γ z n x ((B i).indicator (fun _ => 1)) - μ.real (B i)| < ε := by
  rw [Filter.eventually_all]
  intro i
  have hlo := eventually_upper Γ z μ hμ hdense (B i) (hnull i) hε
  have hhi := eventually_upper Γ z μ hμ hdense (B i)ᶜ (by simpa [frontier_compl] using hnull i) hε
  filter_upwards [hlo,hhi] with n lo hi x
  have hv := hi x
  rw [measureReal_compl (hB i), probReal_univ] at hv
  exact abs_lt.mpr ⟨by linarith [wordMean_compl Γ z n x (B i)], by linarith [lo x]⟩

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameProducts
section
/-!
# Independently moving the factors of the product host

The discrete law consists of genuine atoms at the images of a starting frame
under finite rational words. Its weak convergence is uniform in starting
frames. The product of independently sampled words converges weakly to the
product Haar law, which gives a simultaneous estimate on any finite collection
of continuity bins in the full product space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Filter Finset Set MeasureTheory
open scoped Topology ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)]

/-- The finite atomic measure of rational motions of one specified frame. -/
noncomputable def wordLaw (n : ℕ) (x : G) : ProbabilityMeasure (Cosets Γ) :=
  ⟨∑ s : Samples (Cosets (intersection Γ z)) n,
      ENNReal.ofReal (weight _ n s) • Measure.dirac (coset Γ (motion (step Γ z) s.1 s.2 * x)),
    ⟨by
      have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
      simp only [Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Rat.cast_nonneg.mpr (weight_pos n s).le)]
      have hs : (∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ)) = 1 := by
        exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n
      rw [hs, ENNReal.ofReal_one]⟩⟩

variable [OpensMeasurableSpace (Cosets Γ)]

omit [IsTopologicalGroup G] in
/-- Integrating a continuous observable against the word law gives its rational sample mean. -/
theorem integral_wordLaw (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    (∫ u, f u ∂(wordLaw Γ z n x).toMeasure) = wordMean Γ z n x f := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [wordLaw, ProbabilityMeasure.coe_mk, integral_finsetSum_measure]
  · simp only [wordMean, integral_smul_measure, integral_dirac' _ _ f.continuous.stronglyMeasurable,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (weight_pos n _).le), smul_eq_mul]
  · intro s _
    exact (integrable_dirac' f.continuous.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top

variable [CompactSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Weak convergence even if the starting frame varies arbitrarily with the sample length. -/
theorem wordLaw_tendsto {Y : Type*} {l : Filter Y} {N : Y → ℕ} (x : Y → G)
    (hN : Tendsto N l atTop)
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun y => wordLaw Γ z (N y) (x y)) l (𝓝 μ.toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [integral_wordLaw, ← mean_eq_wordMean]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN (Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hd f) ε hε)] with y hy
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := CoverFrameMixing.mean (operator Γ z) f (N y)) (g := const _ (∫ u, f u ∂μ))
    (coset Γ (x y))) hy

/-- Independent samples in all the factors of a product host. -/
noncomputable def productLaw {I : Type*} [Fintype I] (n : ℕ) (x : I → G) :
    ProbabilityMeasure (I → Cosets Γ) :=
  ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun i : I => wordLaw Γ z n (x i))

private theorem product_tendsto {I : Type*} [Fintype I]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun s : ℕ × (I → G) => productLaw Γ z s.1 s.2)
      ((atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G)))
      (𝓝 (ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure))) := by
  let F := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  have hcoord (i : I) : Tendsto (fun s : ℕ × (I → G) => wordLaw Γ z s.1 (s.2 i)) F
      (𝓝 μ.toProbabilityMeasure) :=
    wordLaw_tendsto Γ z μ (fun (s : ℕ × (I → G)) => s.2 i) tendsto_fst hμ hd
  have ht := tendsto_pi_nhds.mpr hcoord
  exact (ProbabilityMeasure.continuous_pi (α := fun _ : I => Cosets Γ)).continuousAt.tendsto.comp ht

/-- The joint error in any finite collection of product bins is uniformly small,
including bins that couple several coordinates. The product law corresponds
to independent choices for all the surface factors. -/
theorem product_bin_estimate {I J : Type*} [Fintype I] [Finite J]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : J → Set (I → Cosets Γ)) (hB : ∀ j, (Measure.pi (fun _ : I => μ)) (frontier (B j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (B j) -
        (Measure.pi (fun _ : I => μ)).real (B j)| < ε := by
  rw [Filter.eventually_all]
  intro j
  let L := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  let target := ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure)
  let law (s : ℕ × (I → G)) := productLaw Γ z s.1 s.2
  have ht : Tendsto law L (𝓝 target) :=
    product_tendsto Γ z μ hμ hd
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht (hB j)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp he
  have hab := Metric.tendsto_nhds.mp hr ε hε
  change {s : ℕ × (I → G) | dist ((law s).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε} ∈ L at hab
  exact (Filter.mem_prod_top.mp hab : ∀ᶠ n in atTop, ∀ x,
    dist ((law (n,x)).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε)

end Hecke

end BorderVNP
end Computability
end OAI
end
