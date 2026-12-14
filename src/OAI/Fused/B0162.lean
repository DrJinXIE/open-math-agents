-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0139
import OAI.Fused.B0140
import OAI.Fused.B0008

-- SOURCE OAI.Geometry.HyperbolicGroups.Cost
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace SparsePattern.Pattern
variable {F R : Type*} [Fintype F] [Fintype R] [DecidableEq F]
  (P : SparsePattern.Pattern F R)

lemma cost_subset (J : Finset R) :
    (∑ r ∈ J, P.cost r) ≤ ∑ r, if P.support r ⊆ J.biUnion P.support then P.cost r else 0 := by
  classical
  calc
    _ = ∑ r ∈ J, if P.support r ⊆ J.biUnion P.support then P.cost r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [ite_eq_left (Finset.subset_biUnion_of_mem P.support hr)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun r _ _ => by split_ifs <;> simp [P.nonneg])

/-- Pinning zero or one named field leaves a full unit on any active row overlap. -/
lemma pinned_overlap_margin (supports : ∀ r, 3 ≤ (P.support r).card)
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    {J : Finset R} (hJ : J.Nonempty) (I : Finset F) (hI : I.card ≤ 1) :
    1 ≤ ((J.biUnion P.support \ I).card : ℤ) - ∑ r ∈ J, P.cost r := by
  obtain ⟨r,hr⟩ := hJ
  have hc : 3 ≤ (J.biUnion P.support).card :=
    (supports r).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem P.support hr))
  have hb := budget (J.biUnion P.support)
  have hm : min 2 (J.biUnion P.support).card = 2 := by omega
  rw [hm] at hb
  unfold exponent at hb
  have hs := P.cost_subset J
  have hi : (J.biUnion P.support ∩ I).card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
  have he := Finset.card_sdiff_add_card_inter (J.biUnion P.support) I
  omega

end SparsePattern.Pattern

namespace IncidenceTemplate
/-- Exact increases from critical to actual array-entry costs. -/
def rowSurcharge (α β δ : ℝ) : Row → ℝ
  | Sum.inl _ => α
  | Sum.inr (Sum.inl _) => β - 7 * α
  | Sum.inr (Sum.inr _) => δ

/-- Source Equation (sample:eq-costs), with the critical integer cost displayed. -/
def actualRowCost (α β δ : ℝ) (r : Row) : ℝ := rowCost r + rowSurcharge α β δ r

lemma rowSurcharge_nonneg {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (r : Row) : 0 ≤ rowSurcharge α β δ r := by
  rcases r with i | (_ | τ)
  · exact ha
  · exact sub_nonneg.mpr hb
  · exact hd

lemma rowSurcharge_sum (α β δ : ℝ) : (∑ r, rowSurcharge α β δ r) = β + 90 * δ := by
  simp [rowSurcharge, Fintype.sum_sum_type, card_twoPaths]
  ring

lemma rowSurcharge_subset {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (J : Finset Row) : (∑ r ∈ J, rowSurcharge α β δ r) ≤ β + 90 * δ := by
  rw [← rowSurcharge_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun r _ _ => rowSurcharge_nonneg ha hb hd r)

lemma actualRowCost_nonneg {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (r : Row) : 0 ≤ actualRowCost α β δ r := by
  have hc : (0 : ℝ) ≤ rowCost r := by exact_mod_cast pattern.nonneg r
  exact add_nonneg hc (rowSurcharge_nonneg ha hb hd r)

lemma actual_pinned_overlap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    {J : Finset Row} (hJ : J.Nonempty) (I : Finset Field) (hI : I.card ≤ 1) :
    1 - (β + 90 * δ) ≤ ((J.biUnion rowSupport \ I).card : ℝ) -
      ∑ r ∈ J, actualRowCost α β δ r := by
  have hc := pattern.pinned_overlap_margin rowSupport_card
    (fun W => by rw [pattern_exponent]; exact criticalExponent_lower W) hJ I hI
  have hc' : (1 : ℝ) ≤ ((J.biUnion rowSupport \ I).card : ℝ) - ∑ r ∈ J, (rowCost r : ℝ) := by
    exact_mod_cast hc
  have hs := rowSurcharge_subset ha hb hd J
  simp only [actualRowCost, Finset.sum_add_distrib]
  linarith

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Concentration
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

lemma powerProbability_mem {N : ℝ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    N ^ (-c) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact (Real.rpow_pos_of_pos (by linarith) _).le
  · simpa using Real.rpow_le_rpow_of_exponent_le hN (show -c ≤ 0 by linarith)

lemma powerProbability_pos {N : ℝ} (hN : 1 ≤ N) (c : ℝ) : 0 < N ^ (-c) :=
  Real.rpow_pos_of_pos (by linarith) _

omit [Fintype R] [DecidableEq R] in
lemma inverse_cost_product {N : ℝ} (hN : 1 ≤ N) (c : R → ℝ) (hc : ∀ r, 0 ≤ c r)
    (J : Finset R) :
    (∏ r ∈ J, ((N ^ (-c r))⁻¹ - 1)) ≤ N ^ (∑ r ∈ J, c r) := by
  have hN0 : 0 < N := by linarith
  have he (r : R) : (N ^ (-c r))⁻¹ = N ^ (c r) := by
    rw [Real.rpow_neg hN0.le, inv_inv]
  simp_rw [he]
  rw [Real.rpow_sum_of_pos hN0]
  apply Finset.prod_le_prod₀
  · intro r _
    exact sub_nonneg.mpr (Real.one_le_rpow hN (hc r))
  · intro r _
    linarith

omit [Fintype R] [DecidableEq R] in
lemma cost_term_bound {N ε : ℝ} (hN : 1 ≤ N) (c : R → ℝ) (hc : ∀ r, 0 ≤ c r)
    (support : R → Finset F) (I : Finset F) (J : Finset R)
    (gap : ε ≤ ((J.biUnion support \ I).card : ℝ) - ∑ r ∈ J, c r) :
    N ^ (Fintype.card F - (J.biUnion support ∪ I).card) *
      (∏ r ∈ J, ((N ^ (-c r))⁻¹ - 1)) ≤
        N ^ (Fintype.card F - I.card) * N ^ (-ε) := by
  have hN0 : 0 < N := by linarith
  have hi := Finset.card_le_univ I
  have hu := Finset.card_le_univ (J.biUnion support ∪ I)
  have hcard := Finset.card_union_add_card_inter (J.biUnion support) I
  have hs := Finset.card_sdiff_add_card_inter (J.biUnion support) I
  have he : (Fintype.card F - (J.biUnion support ∪ I).card) +
      (J.biUnion support \ I).card = Fintype.card F - I.card := by omega
  have he' : ((Fintype.card F - (J.biUnion support ∪ I).card : ℕ) : ℝ) +
      (J.biUnion support \ I).card = (Fintype.card F - I.card : ℕ) := by exact_mod_cast he
  calc
    _ ≤ N ^ (Fintype.card F - (J.biUnion support ∪ I).card) * N ^ (∑ r ∈ J, c r) :=
      mul_le_mul_of_nonneg_left (inverse_cost_product hN c hc J) (by positivity)
    _ = N ^ (((Fintype.card F - (J.biUnion support ∪ I).card : ℕ) : ℝ) + ∑ r ∈ J, c r) := by
      rw [Real.rpow_add hN0, Real.rpow_natCast]
    _ ≤ N ^ (((Fintype.card F - I.card : ℕ) : ℝ) + -ε) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = _ := by rw [Real.rpow_add hN0, Real.rpow_natCast]

/-- A uniform, explicit finite relative-variance bound for pinned master matches.
No numerical values of the pinned letters occur in this bound. -/
theorem variance_pinned_power [Nonempty A] (support : R → Finset F) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (I : Finset F) (ξ : F → A) {ε : ℝ}
    (gap : ∀ J : Finset R, J.Nonempty →
      ε ≤ ((J.biUnion support \ I).card : ℝ) - ∑ r ∈ J, c r) :
    let N : ℝ := Fintype.card A
    let hp := fun r => powerProbability_mem (show 1 ≤ N by change (1 : ℝ) ≤ Fintype.card A; exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)) (hc r)
    let μ := law support (fun r => N ^ (-c r)) hp
    let X := fun w => (candidateCount support (pinCandidates I ξ) w : ℝ)
    μ.variance X ≤ Fintype.card (Finset R) * N ^ (-ε) * μ.expect X ^ 2 := by
  classical
  dsimp only
  have hn : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  let p (r : R) := (Fintype.card A : ℝ) ^ (-c r)
  let hp := fun r => powerProbability_mem hn (hc r)
  change (law support p hp).variance _ ≤ _
  rw [variance_pinCount support p hp (fun r => powerProbability_pos hn (c r)),
    expect_candidateCount, card_pinCandidates]
  have hs : (∑ J ∈ (Finset.univ : Finset (Finset R)).erase ∅,
      (Fintype.card A : ℝ) ^ (Fintype.card F - (J.biUnion support ∪ I).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1)) ≤
      Fintype.card (Finset R) * (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) *
        (Fintype.card A : ℝ) ^ (-ε) := by
    calc
      _ ≤ ∑ _J ∈ (Finset.univ : Finset (Finset R)).erase ∅,
          (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) * (Fintype.card A : ℝ) ^ (-ε) := by
        apply Finset.sum_le_sum
        intro J hJ
        exact cost_term_bound hn c hc support I J
          (gap J (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1))
      _ ≤ ∑ _J : Finset R,
          (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) * (Fintype.card A : ℝ) ^ (-ε) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = _ := by simp; ring
  calc
    _ ≤ (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) *
      (Fintype.card (Finset R) * (Fintype.card A : ℝ) ^ (Fintype.card F - I.card) *
        (Fintype.card A : ℝ) ^ (-ε)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by dsimp [p]; ring

end TableModel
namespace IncidenceTemplate

/-- Source single-copy concentration, also for every singleton-pinned count,
with a common actual-parameter half-unit margin. -/
theorem master_variance_bound {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : β + 90 * δ ≤ 1 / 2) (I : Finset Field) (hI : I.card ≤ 1) (ξ : Field → A) :
    let N : ℝ := Fintype.card A
    let c := actualRowCost α β δ
    let hp := fun r => TableModel.powerProbability_mem
      (show 1 ≤ N by change (1 : ℝ) ≤ Fintype.card A; exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => N ^ (-c r)) hp
    let X := fun w => (TableModel.candidateCount rowSupport (TableModel.pinCandidates I ξ) w : ℝ)
    μ.variance X ≤ Fintype.card (Finset Row) * N ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply TableModel.variance_pinned_power rowSupport (actualRowCost α β δ)
    (actualRowCost_nonneg ha hb hd) I ξ
  intro J hJ
  have hh := actual_pinned_overlap ha hb hd hJ I hI
  linarith

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GenericMoment
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V S I A : Type*} [Fintype V] [Fintype S] [Fintype I] [Fintype A]
  [DecidableEq V] [DecidableEq S] [DecidableEq I] [DecidableEq A]

omit [Fintype S] [DecidableEq S] in
lemma overlap_power_bound {N ε : ℝ} (hN : 1 ≤ N) (support : S → Finset V)
    (c : S → ℝ) (J : Finset S)
    (gap : ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    N ^ (Fintype.card V - (J.biUnion support).card) * (∏ s ∈ J, N ^ (-c s))⁻¹ ≤
      N ^ Fintype.card V * N ^ (-ε) := by
  have hN0 : 0 < N := by linarith
  have he : (∏ s ∈ J, N ^ (-c s))⁻¹ = N ^ (∑ s ∈ J, c s) := by
    rw [← Real.rpow_sum_of_pos hN0, Finset.sum_neg_distrib, Real.rpow_neg hN0.le, inv_inv]
  have hc := Finset.card_le_univ (J.biUnion support)
  rw [he, ← Real.rpow_natCast N (Fintype.card V - (J.biUnion support).card),
    ← Real.rpow_natCast N (Fintype.card V), ← Real.rpow_add hN0, ← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN
  rw [Nat.cast_sub hc]
  linarith

omit [Fintype I] in
lemma sum_inverse_overlap_power [Nonempty A] (row : (V → A) → S → I)
    (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (C : Finset (V → A)) (σ : V → A) (c : S → ℝ) {ε : ℝ}
    (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    (∑ τ ∈ C, ((∏ s ∈ shared row σ τ, (Fintype.card A : ℝ) ^ (-c s))⁻¹ - 1)) ≤
      Fintype.card (OverlapType S) * (Fintype.card A : ℝ) ^ Fintype.card V *
        (Fintype.card A : ℝ) ^ (-ε) := by
  classical
  have hn : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  calc
    _ ≤ ∑ τ ∈ C, ∑ o : OverlapType S, if OverlapEvent row σ τ o then
        (∏ s ∈ o.1.val, (Fintype.card A : ℝ) ^ (-c s))⁻¹ else 0 := by
      apply Finset.sum_le_sum
      intro τ _
      exact inverse_overlap_le row σ τ _ (fun s => TableModel.powerProbability_pos hn (c s))
    _ = ∑ o : OverlapType S, (∑ τ ∈ C, if OverlapEvent row σ τ o then (1 : ℝ) else 0) *
        (∏ s ∈ o.1.val, (Fintype.card A : ℝ) ^ (-c s))⁻¹ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro τ _
      split_ifs <;> simp
    _ ≤ ∑ o : OverlapType S,
        (Fintype.card A : ℝ) ^ (Fintype.card V - (o.1.val.biUnion support).card) *
        (∏ s ∈ o.1.val, (Fintype.card A : ℝ) ^ (-c s))⁻¹ := by
      apply Finset.sum_le_sum
      intro o _
      exact mul_le_mul_of_nonneg_right (overlap_assignment_count row support read C σ o) (by positivity)
    _ ≤ ∑ _o : OverlapType S, (Fintype.card A : ℝ) ^ Fintype.card V *
        (Fintype.card A : ℝ) ^ (-ε) := by
      apply Finset.sum_le_sum
      intro o _
      exact overlap_power_bound hn support c o.1.val (gap _ o.1.property)
    _ = _ := by simp; ring

/-- The complete overlap-counting rule for row positions in possibly repeated
arrays, before substituting a candidate-cardinality lower bound. -/
theorem variance_power [Nonempty A] (row : (V → A) → S → I)
    (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (c : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = (Fintype.card A : ℝ) ^ (-c s))
    {ε : ℝ} (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) ≤
      (∏ s, (Fintype.card A : ℝ) ^ (-c s)) ^ 2 * C.card *
      (Fintype.card (OverlapType S) * (Fintype.card A : ℝ) ^ Fintype.card V *
        (Fintype.card A : ℝ) ^ (-ε)) := by
  have hn : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  rw [variance_count row p hp C hi _ (fun s => TableModel.powerProbability_pos hn (c s)) hq]
  calc
    _ ≤ (∏ s, (Fintype.card A : ℝ) ^ (-c s)) ^ 2 *
        ∑ _σ ∈ C, (Fintype.card (OverlapType S) * (Fintype.card A : ℝ) ^ Fintype.card V *
          (Fintype.card A : ℝ) ^ (-ε)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun σ _ => sum_inverse_overlap_power row support read C σ c gap
    _ = _ := by simp; ring

/-- Explicit relative variance; the lower cardinality is proved below from
fieldwise injectivity, not assumed as a sampling conclusion. -/
theorem relative_variance_power [Nonempty A] (row : (V → A) → S → I)
    (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (c : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = (Fintype.card A : ℝ) ^ (-c s))
    (hC : ((Fintype.card A : ℝ) / 2) ^ Fintype.card V ≤ C.card)
    {ε : ℝ} (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ ((J.biUnion support).card : ℝ) - ∑ s ∈ J, c s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) ≤
      Fintype.card (OverlapType S) * 2 ^ Fintype.card V * (Fintype.card A : ℝ) ^ (-ε) *
      ((FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ))) ^ 2 := by
  have hpow : (Fintype.card A : ℝ) ^ Fintype.card V ≤ (2 : ℝ) ^ Fintype.card V * C.card := by
    calc
      _ = (2 : ℝ) ^ Fintype.card V * ((Fintype.card A : ℝ) / 2) ^ Fintype.card V := by
        rw [← mul_pow]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  rw [expect_count row p hp C hi _ hq]
  refine (variance_power row support read p hp C hi c hq gap).trans ?_
  calc
    _ ≤ (∏ s, (Fintype.card A : ℝ) ^ (-c s)) ^ 2 * C.card *
        (Fintype.card (OverlapType S) * ((2 : ℝ) ^ Fintype.card V * C.card) *
          (Fintype.card A : ℝ) ^ (-ε)) := by
      gcongr
    _ = _ := by ring

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SixCounts
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace SixTable
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

abbrev PairPositions := {rq : Fin 6 × Fin 6 // rq.1 ≠ rq.2}
instance : Fintype PairPositions :=
  inferInstanceAs (Fintype {positions : Fin 6 × Fin 6 // positions.1 ≠ positions.2})
lemma card_pairPositions : Fintype.card PairPositions = 30 := by decide

def pairTrials (r q : Fin 6) (u v : A) : Finset (Fin 6 → A) :=
  TableModel.pinCandidates {r,q} (fun i => if i = r then u else v)

omit [Nonempty A] in
lemma mem_pairTrials {r q : Fin 6} (h : r ≠ q) (u v : A) (x : Fin 6 → A) :
    x ∈ pairTrials r q u v ↔ x r = u ∧ x q = v := by
  simp [pairTrials,TableModel.pinCandidates,Ne.symm h]

omit [Nonempty A] in
lemma card_pairTrials {r q : Fin 6} (h : r ≠ q) (u v : A) :
    ((pairTrials r q u v).card : ℝ) = (Fintype.card A : ℝ)^4 := by
  rw [pairTrials,TableModel.card_pinCandidates]
  simp [h,Finset.card_insert_of_notMem]

def count (r q : Fin 6) (u v : A) (w : (Fin 6 → A) → Bool) : ℝ :=
  ∑ x ∈ pairTrials r q u v, if w x then 1 else 0

def probability (δ : ℝ) : ℝ := (Fintype.card A : ℝ)^(-3-δ)

omit [DecidableEq A] in
lemma probability_mem {δ : ℝ} (hδ : 0 ≤ δ) : probability (A := A) δ ∈ Set.Icc (0:ℝ) 1 := by
  unfold probability
  convert TableModel.powerProbability_mem
    (show (1:ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A))
    (show (0:ℝ) ≤ 3+δ by linarith) using 1
  congr 1
  ring

def law (δ : ℝ) (hδ : 0 ≤ δ) : FiniteLaw ((Fin 6 → A) → Bool) :=
  FiniteLaw.bernoulliProduct (fun _ => probability (A := A) δ) (fun _ => probability_mem hδ)

lemma pair_mean (δ : ℝ) {r q : Fin 6} (h : r ≠ q) (u v : A) :
    (∑ _ ∈ pairTrials r q u v, probability (A := A) δ) = (Fintype.card A : ℝ)^(1-δ) := by
  rw [Finset.sum_const,nsmul_eq_mul,card_pairTrials h]
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  rw [probability,← Real.rpow_natCast,← Real.rpow_add hn]
  congr 1
  ring

lemma centered_eq (δ : ℝ) {r q : Fin 6} (h : r ≠ q) (u v : A) (w : (Fin 6 → A) → Bool) :
    FiniteLaw.centeredCount (fun _ => probability (A := A) δ) (pairTrials r q u v) w =
      count r q u v w - (Fintype.card A : ℝ)^(1-δ) := by
  simp only [FiniteLaw.centeredCount,Finset.sum_sub_distrib,count,pair_mean δ h]

lemma count_chernoff {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε2 : ε ≤ 2)
    {r q : Fin 6} (h : r ≠ q) (u v : A) :
    (law (A := A) δ hδ).prob (fun w => ε*(Fintype.card A : ℝ)^(1-δ) ≤
      |count r q u v w - (Fintype.card A : ℝ)^(1-δ)|) ≤
      2*Real.exp (-ε^2*(Fintype.card A : ℝ)^(1-δ)/4) := by
  simpa only [law,centered_eq δ h,pair_mean δ h] using
    FiniteLaw.centeredCount_chernoff (fun _ : Fin 6 → A => probability (A := A) δ)
      (fun _ => probability_mem hδ) (pairTrials r q u v) hε hε2

abbrev BadPairs (δ ε : ℝ) (w : (Fin 6 → A) → Bool) : Prop :=
  ∃ rq : PairPositions, ∃ u v : A, ε*(Fintype.card A : ℝ)^(1-δ) ≤
    |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|

/-- Simultaneous control of all ordered pairs in the actual single six-letter
array. No independence of different pair counts is used. -/
theorem badPairs_bound {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (law (A := A) δ hδ).prob (BadPairs δ ε) ≤
      60*(Fintype.card A : ℝ)^2*Real.exp (-ε^2*(Fintype.card A : ℝ)^(1-δ)/4) := by
  classical
  apply (FiniteLaw.prob_exists_le (J := PairPositions) (law (A := A) δ hδ)
    (fun rq w => ∃ u v : A, ε*(Fintype.card A : ℝ)^(1-δ) ≤
      |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|)).trans
  calc
    _ ≤ ∑ rq : PairPositions, ∑ u : A, ∑ v : A,
        2*Real.exp (-ε^2*(Fintype.card A : ℝ)^(1-δ)/4) := by
      apply Finset.sum_le_sum
      intro rq _
      apply (FiniteLaw.prob_exists_le (J := A) (law (A := A) δ hδ)
        (fun u w => ∃ v : A, ε*(Fintype.card A : ℝ)^(1-δ) ≤
          |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|)).trans
      apply Finset.sum_le_sum
      intro u _
      apply (FiniteLaw.prob_exists_le (J := A) (law (A := A) δ hδ)
        (fun v w => ε*(Fintype.card A : ℝ)^(1-δ) ≤
          |count rq.val.1 rq.val.2 u v w - (Fintype.card A : ℝ)^(1-δ)|)).trans
      exact Finset.sum_le_sum fun v _ => count_chernoff hδ hε hε2 rq.property u v
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_pairPositions]; ring

lemma badPairs_rate_tendsto {δ ε : ℝ} (hδ : δ < 1) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => 60*(N:ℝ)^2*Real.exp (-ε^2*(N:ℝ)^(1-δ)/4)) atTop (𝓝 0) := by
  have ha : 0 < 1-δ := sub_pos.mpr hδ
  have hb : 0 < ε^2/4 := by positivity
  have hn := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/(1-δ)) (ε^2/4) hb).comp hn
  have he (N : ℕ) : (((N:ℝ)^(1-δ))^(2/(1-δ))) = (N:ℝ)^2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [show (1-δ)*(2/(1-δ)) = 2 by field_simp]
    norm_cast
  have hh' := hh.const_mul 60
  simp only [mul_zero] at hh'
  apply hh'.congr
  intro N
  dsimp only [Function.comp_def]
  rw [he]
  rw [show -(ε^2/4)*(N:ℝ)^(1-δ) = -ε^2*(N:ℝ)^(1-δ)/4 by ring]
  ring

end SixTable
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SixRows
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace SixTable
variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev Rows (w : (Fin 6 → A) → Bool) (u : A) :=
  {x : Fin 6 → A // x 0 = u ∧ w x = true}

instance (w : (Fin 6 → A) → Bool) (u : A) : Fintype (Rows w u) :=
  inferInstanceAs (Fintype {entry : Fin 6 → A // entry 0 = u ∧ w entry = true})

def row (w : (Fin 6 → A) → Bool) (u : A) (x : Rows w u) (j : Fin 5) : A := x.val j.succ

lemma card_row_fiber (w : (Fin 6 → A) → Bool) (u v : A) (j : Fin 5) :
    (Fintype.card {x : Rows w u // row w u x j = v} : ℝ) = count 0 j.succ u v w := by
  classical
  let e : {x : Rows w u // row w u x j = v} ≃
      {x : Fin 6 → A // x 0 = u ∧ x j.succ = v ∧ w x = true} :=
    { toFun x := ⟨x.val.val, x.val.property.1, x.property, x.val.property.2⟩
      invFun x := ⟨⟨x.val,x.property.1,x.property.2.2⟩,x.property.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  unfold count
  rw [← Finset.sum_filter]
  simp only [Nat.cast_sum,Nat.cast_one,Finset.card_eq_sum_ones]
  apply Finset.sum_congr
  · ext x
    simp [mem_pairTrials (Ne.symm (Fin.succ_ne_zero j)), and_assoc]
  · simp

lemma row_card_sum (w : (Fin 6 → A) → Bool) (u : A) (j : Fin 5) :
    (Fintype.card (Rows w u) : ℝ) = ∑ v : A, count 0 j.succ u v w := by
  simp_rw [← card_row_fiber]
  rw [← Nat.cast_sum,FiniteLaw.card_fibers]

lemma count_bounds {δ τ : ℝ} {w : (Fin 6 → A) → Bool} (h : ¬BadPairs δ τ w)
    {r q : Fin 6} (hr : r ≠ q) (u v : A) :
    (1-τ)*(Fintype.card A:ℝ)^(1-δ) < count r q u v w ∧
    count r q u v w < (1+τ)*(Fintype.card A:ℝ)^(1-δ) := by
  have hh : |count r q u v w - (Fintype.card A:ℝ)^(1-δ)| <
      τ*(Fintype.card A:ℝ)^(1-δ) := lt_of_not_ge (fun hh => h ⟨⟨(r,q),hr⟩,u,v,hh⟩)
  rcases abs_lt.mp hh with ⟨h₁,h₂⟩
  constructor <;> nlinarith

variable [Nonempty A]

lemma rows_nonempty {δ τ : ℝ} {w : (Fin 6 → A) → Bool}
    (hτ : τ < 1) (h : ¬BadPairs δ τ w) (u : A) : Nonempty (Rows w u) := by
  have hp : 0 < (Fintype.card A:ℝ)^(1-δ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos (α := A)) _
  have hh := (count_bounds h (show (0 : Fin 6) ≠ (0 : Fin 5).succ by decide)
    u (Classical.choice inferInstance)).1
  have hx : 0 < count 0 (0 : Fin 5).succ u (Classical.choice inferInstance) w :=
    (mul_pos (sub_pos.mpr hτ) hp).trans hh
  rw [← card_row_fiber] at hx
  have hn : Nonempty {x : Rows w u // row w u x 0 = (Classical.choice inferInstance : A)} :=
    Fintype.card_pos_iff.mp (by exact_mod_cast hx)
  exact hn.map Subtype.val

/-- The literal uniform law on the six-letter relators with first letter u has
all five remaining marginal densities at most twice uniform. -/
theorem marginal_bound {δ τ : ℝ} {w : (Fin 6 → A) → Bool}
    (hτ : τ ≤ 1/3) (h : ¬BadPairs δ τ w) (u : A) :
    letI := rows_nonempty (by linarith : τ < 1) h u
    ∀ j v, (((FiniteLaw.uniform : FiniteLaw (Rows w u)).map (fun x => row w u x j)).mass v)
      ≤ 2 / Fintype.card A := by
  let := rows_nonempty (by linarith : τ < 1) h u
  intro j v
  rw [FiniteLaw.uniform_map_mass,card_row_fiber]
  have hn : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hr : 0 < (Fintype.card (Rows w u):ℝ) := by exact_mod_cast Fintype.card_pos (α := Rows w u)
  have hp : 0 < (Fintype.card A:ℝ)^(1-δ) := Real.rpow_pos_of_pos hn _
  have hx := (count_bounds h (Ne.symm (Fin.succ_ne_zero j)) u v).2.le
  have hsum : (Fintype.card A:ℝ)*((1-τ)*(Fintype.card A:ℝ)^(1-δ)) ≤
      (Fintype.card (Rows w u):ℝ) := by
    rw [row_card_sum w u j]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
        (count_bounds h (Ne.symm (Fin.succ_ne_zero j)) u v).1.le)
  rw [div_le_div_iff₀ hr hn]
  have ha : (1+τ)*(Fintype.card A:ℝ)^(1-δ) ≤
      2*((1-τ)*(Fintype.card A:ℝ)^(1-δ)) := by nlinarith
  calc
    count 0 j.succ u v w * Fintype.card A ≤
        (2*((1-τ)*(Fintype.card A:ℝ)^(1-δ)))*Fintype.card A :=
      mul_le_mul_of_nonneg_right (hx.trans ha) hn.le
    _ = 2*((Fintype.card A:ℝ)*((1-τ)*(Fintype.card A:ℝ)^(1-δ))) := by ring
    _ ≤ 2*Fintype.card (Rows w u) := mul_le_mul_of_nonneg_left hsum (by norm_num)

end SixTable
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarActual
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [Nonempty B]

omit [Fintype F] [DecidableEq R] [DecidableEq B] in
lemma sum_array_le (support : R → Finset F) (U : Finset F) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (J : Finset (Pos (B := B) support U)) :
    (∑ s ∈ J, c (array support U s)) ≤ (Fintype.card B : ℝ) * ∑ r, c r := by
  calc
    _ ≤ ∑ s : Pos (B := B) support U, c (array support U s) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun s _ _ => hc _)
    _ ≤ _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      change (∑ r : {r : R // support r ⊆ U}, c r.val) +
        (∑ _j : B, ∑ r : {r : R // ¬support r ⊆ U}, c r.val) ≤ _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun r => support r ⊆ U) c]
      have hn : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
      have ha : 0 ≤ ∑ r : {r : R // support r ⊆ U}, c r.val := Finset.sum_nonneg (fun _ _ => hc _)
      nlinarith

end StarModel
namespace IncidenceTemplate
variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] in
lemma star_surcharge {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (J : Finset (StarModel.Pos (B := B) rowSupport U)) :
    (∑ s ∈ J, rowSurcharge α β δ (StarModel.array rowSupport U s)) ≤
      (Fintype.card B : ℝ) * (β + 90 * δ) := by
  rw [← rowSurcharge_sum]
  exact StarModel.sum_array_le rowSupport U _ (rowSurcharge_nonneg ha hb hd) J

lemma star_leaf_actual_gap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (J : Finset (StarModel.Pos (B := B) rowSupport U)) (hJ : J.Nonempty) :
    1 - (Fintype.card B : ℝ) * (β + 90 * δ) ≤
      (((J.biUnion (StarModel.rowSupport rowSupport U)) \ StarModel.leafPins U e).card : ℝ) -
        ∑ s ∈ J, actualRowCost α β δ (StarModel.array rowSupport U s) := by
  have hcrit := StarModel.leaf_critical_gap pattern U e he
    (fun W => by rw [pattern_exponent]; exact criticalExponent_lower W) rowSupport_card gap J hJ
  have hc : (1 : ℝ) ≤
      (((J.biUnion (StarModel.rowSupport rowSupport U)) \ StarModel.leafPins U e).card : ℝ) -
        ∑ s ∈ J, (rowCost (StarModel.array rowSupport U s) : ℝ) := by
    exact_mod_cast hcrit
  have hs := star_surcharge ha hb hd U J
  simp only [actualRowCost,Finset.sum_add_distrib]
  linarith

end IncidenceTemplate

namespace PinnedAssignments
variable {W F A S I : Type*} [Fintype W] [Fintype F] [Fintype A] [Fintype S] [Fintype I]
  [DecidableEq W] [DecidableEq F] [DecidableEq A] [DecidableEq S] [DecidableEq I] [Nonempty A]

omit [Fintype F] in
/-- The generic variance estimate after pinning named coordinates, with the
cardinality bound produced from fieldwise injectivity. -/
theorem relative_variance (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ) (hN : 4 * Fintype.card W ≤ Fintype.card A)
    (row : (W → A) → S → I) (E : S → Finset W)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ E s, σ v = τ v)
    (inj : ∀ σ, Fieldwise tag σ → Function.Injective (row σ))
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (c : S → ℝ)
    (prob : ∀ σ s, p (row σ s) = (Fintype.card A : ℝ) ^ (-c s))
    {ε : ℝ} (gap : ∀ J : Finset S, J.Nonempty →
      ε ≤ (((J.biUnion E) \ P).card : ℝ) - ∑ s ∈ J, c s) :
    (FiniteLaw.bernoulliProduct p hp).variance
      (fun w => (BernoulliCandidates.count (fun σ => row (extend P ξ σ)) (candidates tag P ξ) w : ℝ)) ≤
    Fintype.card (BernoulliCandidates.OverlapType S) * 2 ^ Fintype.card (Free P) *
      (Fintype.card A : ℝ) ^ (-ε) *
      ((FiniteLaw.bernoulliProduct p hp).expect
        (fun w => (BernoulliCandidates.count (fun σ => row (extend P ξ σ)) (candidates tag P ξ) w : ℝ))) ^ 2 := by
  apply BernoulliCandidates.relative_variance_power
    (fun σ => row (extend P ξ σ)) (fun s => support P (E s))
    _ p hp (candidates tag P ξ) _ c _ (candidates_lower tag P ξ hξ hN)
  · intro J hJ
    rw [support_biUnion,card_support]
    exact gap J hJ
  · intro σ τ s he v hv
    have hh := read (extend P ξ σ) (extend P ξ τ) s he v.val ((mem_support _ _ _).mp hv)
    simpa only [extend_free] using hh
  · intro σ hσ
    exact inj _ (Finset.mem_filter.mp hσ).2
  · intro σ _ s
    exact prob _ s

end PinnedAssignments
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarVariance
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

abbrev leafCount (support : R → Finset F) (U : Finset F) (e : F) (ξ : Var (B := B) U → A) :=
  BernoulliCandidates.count
    (fun σ => row support U (PinnedAssignments.extend (leafPins U e) ξ σ))
    (PinnedAssignments.candidates (field U) (leafPins U e) ξ)

abbrev extensionCount (support : R → Finset F) (U : Finset F) (j₀ : B) (ξ : Var (B := B) U → A) :=
  BernoulliCandidates.count
    (fun σ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s))
    (PinnedAssignments.candidates (field U) (branchPins U j₀) ξ)

omit [Fintype B] [Fintype A] [DecidableEq A] [Nonempty B] in
lemma branch_pin_fieldwise (U : Finset F) (j₀ : B) (ξ : Var (B := B) U → A) :
    PinnedAssignments.PinFieldwise (field U) (branchPins U j₀) ξ := by
  intro v hv w hw ht _
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hw
  simp only [field_coord] at ht
  exact congrArg (coord U j₀) ht

omit [Fintype F] [Fintype R] [Fintype B] [Fintype A]
    [DecidableEq R] [DecidableEq B] [DecidableEq A] in
lemma ext_injective (support : R → Finset F) (U : Finset F) (j₀ : B)
    (σ : Var (B := B) U → A) (hσ : PinnedAssignments.Fieldwise (field U) σ) :
    Function.Injective (fun s => row support U σ (extPos support U j₀ s)) :=
  (row_injective support U σ ((fieldwise_iff U σ).mp hσ)).comp (extPos_injective support U j₀)

omit [Fintype F] in
lemma ext_surcharge_le (support : R → Finset F) (U : Finset F) (j₀ : B) (c : R → ℝ)
    (hc : ∀ r, 0 ≤ c r) (J : Finset (ExtPos support U j₀)) :
    (∑ s ∈ J, c s.2.val) ≤ (Fintype.card B : ℝ) * ∑ r, c r := by
  have hsum : (∑ s ∈ J, c s.2.val) =
      ∑ s ∈ J.image (extPos support U j₀), c (array support U s) := by
    rw [Finset.sum_image (fun _ _ _ _ h => extPos_injective support U j₀ h)]
    rfl
  rw [hsum]
  exact sum_array_le support U c hc _

end StarModel
namespace IncidenceTemplate

/-- Named finite instances avoid repeatedly synthesizing the literal nested subtype. -/
instance instRowFintype : Fintype Row := inferInstance
instance instFieldFintype : Fintype Field := inferInstance

variable {B A : Type*} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
  [Nonempty B] [Nonempty A]

lemma star_extension_actual_gap {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (U : Finset Field) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (J : Finset (StarModel.ExtPos rowSupport U j₀)) (hJ : J.Nonempty) :
    1 - (Fintype.card B : ℝ) * (β + 90 * δ) ≤
      (((J.biUnion (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))) \ StarModel.branchPins U j₀).card : ℝ) -
        ∑ s ∈ J, actualRowCost α β δ s.2.val := by
  have hcrit := StarModel.extension_critical_gap pattern U j₀ gap J hJ
  have hc : (1 : ℝ) ≤
      (((J.biUnion (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))) \ StarModel.branchPins U j₀).card : ℝ) -
        ∑ s ∈ J, (rowCost s.2.val : ℝ) := by exact_mod_cast hcrit
  have hs := StarModel.ext_surcharge_le rowSupport U j₀ (rowSurcharge α β δ) (rowSurcharge_nonneg ha hb hd) J
  rw [rowSurcharge_sum] at hs
  simp only [actualRowCost,Finset.sum_add_distrib]
  linarith

/-- Relative variance for the literal fieldwise-injective leaf count. The
alphabet size threshold and constants are independent of pinned letter values. -/
theorem leaf_variance_bound {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β + 90 * δ) ≤ 1 / 2)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (ξ : StarModel.Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (StarModel.field U) (StarModel.leafPins U e) ξ)
    (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let hp := fun r => TableModel.powerProbability_mem
      (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)) hp
    let X := fun w => (StarModel.leafCount rowSupport U e ξ w : ℝ)
    μ.variance X ≤ Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) *
      2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e)) *
      (Fintype.card A : ℝ) ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply PinnedAssignments.relative_variance (StarModel.field U) (StarModel.leafPins U e) ξ hξ hN
    (StarModel.row rowSupport U) (StarModel.rowSupport rowSupport U) (StarModel.read_row rowSupport U)
    (fun σ hσ => StarModel.row_injective rowSupport U σ ((StarModel.fieldwise_iff U σ).mp hσ))
    _ _ (fun s => actualRowCost α β δ (StarModel.array rowSupport U s)) (fun _ _ => rfl)
  intro J hJ
  have hh := star_leaf_actual_gap ha hb hd U e he gap J hJ
  linarith

/-- Unconditioned variance for the residual trials of an extension. The next
conditioning identity identifies this with variance given the fixed match. -/
theorem extension_variance_bound {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7 * α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β + 90 * δ) ≤ 1 / 2)
    (U : Finset Field) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (ξ : StarModel.Var (B := B) U → A)
    (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let hp := fun r => TableModel.powerProbability_mem
      (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)
    let μ := TableModel.law rowSupport (fun r => (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)) hp
    let X := fun w => (StarModel.extensionCount rowSupport U j₀ ξ w : ℝ)
    μ.variance X ≤ Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j₀)) *
      2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j₀)) *
      (Fintype.card A : ℝ) ^ (-(1 / 2 : ℝ)) * μ.expect X ^ 2 := by
  apply PinnedAssignments.relative_variance (StarModel.field U) (StarModel.branchPins U j₀) ξ
    (StarModel.branch_pin_fieldwise U j₀ ξ) hN
    (fun σ s => StarModel.row rowSupport U σ (StarModel.extPos rowSupport U j₀ s))
    (fun s => StarModel.rowSupport rowSupport U (StarModel.extPos rowSupport U j₀ s))
    (fun σ τ s => StarModel.read_row rowSupport U σ τ (StarModel.extPos rowSupport U j₀ s))
    (StarModel.ext_injective rowSupport U j₀)
    _ _ (fun s => actualRowCost α β δ s.2.val) (fun _ _ => rfl)
  intro J hJ
  have hh := star_extension_actual_gap ha hb hd U j₀ gap J hJ
  linarith

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarFiber
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace PinnedAssignments
variable {W F A : Type*} [Fintype W] [Fintype F] [Fintype A]
  [DecidableEq W] [DecidableEq F] [DecidableEq A]

omit [Fintype W] [Fintype A] [DecidableEq A] in
lemma extend_restrict (P : Finset W) (ξ σ : W → A) (hσ : ∀ v ∈ P, σ v = ξ v) :
    extend P ξ (fun v : Free P => σ v.val) = σ := by
  funext v
  by_cases hv : v ∈ P
  · simp [extend,hv,hσ v hv]
  · simp [extend,hv]

/-- No incidence or probabilistic assumption is hidden in the pinned-fiber
bijection: free assignments extend uniquely, with the original fieldwise rule. -/
def fiberEquiv (tag : W → F) (P : Finset W) (ξ : W → A) (H : (W → A) → Prop) :
    {σ : W → A // Fieldwise tag σ ∧ (∀ v ∈ P, σ v = ξ v) ∧ H σ} ≃
      {τ : Free P → A // τ ∈ candidates tag P ξ ∧ H (extend P ξ τ)} where
  toFun σ := ⟨fun v => σ.val v.val,by
    have he := extend_restrict P ξ σ.val σ.property.2.1
    constructor
    · simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and,he]
      exact σ.property.1
    · rw [he]; exact σ.property.2.2⟩
  invFun τ := ⟨extend P ξ τ.val,by
    exact ⟨(Finset.mem_filter.mp τ.property.1).2,
      fun v hv => extend_pin P ξ τ.val v hv,τ.property.2⟩⟩
  left_inv σ := Subtype.ext (extend_restrict P ξ σ.val σ.property.2.1)
  right_inv τ := by
    apply Subtype.ext
    funext v
    exact extend_free P ξ τ.val v

end PinnedAssignments
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

omit [Fintype B] [Fintype A] [DecidableEq A] [Nonempty B] in
lemma branch_eq_iff (U : Finset F) (j₀ : B) (ξ σ : Var (B := B) U → A) :
    (∀ f, σ (coord U j₀ f) = ξ (coord U j₀ f)) ↔
      ∀ v ∈ branchPins U j₀, σ v = ξ v := by
  constructor
  · intro h v hv
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
    exact h f
  · intro h f
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))

omit [Fintype R] [Fintype B] [Fintype A] [DecidableEq R] [DecidableEq A] in
lemma fixed_branch_present (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (τ : PinnedAssignments.Free (branchPins U j₀) → A)
    (w : TableModel.Entry (A := A) support → Bool)
    (hm : TableModel.IsMatch support w (fun f => ξ (coord U j₀ f))) :
    BernoulliCandidates.Present (row support U) w (PinnedAssignments.extend (branchPins U j₀) ξ τ) ↔
      BernoulliCandidates.Present
        (fun τ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ τ) (extPos support U j₀ s)) w τ := by
  constructor
  · intro h s
    exact h _
  · intro h
    apply (present_iff support U _ w).mpr
    intro j r
    by_cases hr : support r ⊆ U
    · have he : TableModel.row support (fun f => PinnedAssignments.extend (branchPins U j₀) ξ τ (coord U j f)) r =
          TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
        unfold TableModel.row
        congr 1
        funext f
        have hf := hr f.property
        have hc : coord U j f.val = coord U j₀ f.val := by simp [coord,hf]
        dsimp only
        rw [hc]
        exact PinnedAssignments.extend_pin _ _ _ _ (by
          exact Finset.mem_image_of_mem (coord U j₀) (Finset.mem_univ f.val))
      rw [he]
      exact hm r
    · by_cases hj : j = j₀
      · subst j
        have he : TableModel.row support (fun f => PinnedAssignments.extend (branchPins U j₀) ξ τ (coord U j₀ f)) r =
            TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
          unfold TableModel.row
          congr 1
          funext f
          exact PinnedAssignments.extend_pin _ _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ f.val))
        rw [he]
        exact hm r
      · exact h (⟨j,hj⟩,⟨r,hr⟩)

abbrev Stars (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) :=
  {σ : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) σ ∧ BernoulliCandidates.Present (row support U) w σ}

abbrev Matches (support : R → Finset F) (w : TableModel.Entry (A := A) support → Bool) :=
  {σ : F → A // TableModel.IsMatch support w σ}

instance (support : R → Finset F) (U : Finset F) (w : TableModel.Entry (A := A) support → Bool) :
    Fintype (Stars (B := B) support U w) :=
  inferInstanceAs (Fintype {assignment : Var (B := B) U → A //
    PinnedAssignments.Fieldwise (field U) assignment ∧
      BernoulliCandidates.Present (row support U) w assignment})

instance (support : R → Finset F) (w : TableModel.Entry (A := A) support → Bool) :
    Fintype (Matches support w) :=
  inferInstanceAs (Fintype {assignment : F → A // TableModel.IsMatch support w assignment})

def starBranch (support : R → Finset F) (U : Finset F) (w : TableModel.Entry (A := A) support → Bool)
    (j : B) (σ : Stars (B := B) support U w) : Matches support w :=
  ⟨fun f => σ.val (coord U j f), (present_iff support U σ.val w).mp σ.property.2 j⟩

def branchValues (U : Finset F) (σ : F → A) : Var (B := B) U → A := fun v => σ (field U v)

omit [Fintype F] [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
@[simp] lemma branchValues_coord (U : Finset F) (σ : F → A) (j : B) (f : F) :
    branchValues U σ (coord U j f) = σ f := by simp [branchValues]

omit [DecidableEq R] in
/-- The fixed-match extension statistic is exactly the size of the branch fiber
of actual, present, fieldwise-injective stars. -/
theorem card_branch_fiber (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) (j₀ : B) (σ : Matches support w) :
    Fintype.card {z : Stars (B := B) support U w // starBranch support U w j₀ z = σ} =
      extensionCount support U j₀ (branchValues U σ.val) w := by
  classical
  let ξ := branchValues (B := B) U σ.val
  let H : (Var (B := B) U → A) → Prop := BernoulliCandidates.Present (row support U) w
  let E := {z : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) z ∧
    (∀ v ∈ branchPins U j₀, z v = ξ v) ∧ H z}
  let e₁ : {z : Stars (B := B) support U w // starBranch support U w j₀ z = σ} ≃ E :=
    { toFun := fun z => ⟨z.val.val,z.val.property.1,
        (branch_eq_iff U j₀ ξ z.val.val).mp (fun f => by
          have hh := congrFun (congrArg Subtype.val z.property) f
          simpa [starBranch,ξ] using hh),z.val.property.2⟩
      invFun := fun z => ⟨⟨z.val,z.property.1,z.property.2.2⟩,by
        apply Subtype.ext
        funext f
        simpa [starBranch,ξ] using (branch_eq_iff U j₀ ξ z.val).mpr z.property.2.1 f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) := by
    simpa [ξ] using σ.property
  let e₂ := PinnedAssignments.fiberEquiv (field U) (branchPins U j₀) ξ H
  let C := PinnedAssignments.candidates (field U) (branchPins U j₀) ξ
  let row' := fun τ s => row support U (PinnedAssignments.extend (branchPins U j₀) ξ τ) (extPos support U j₀ s)
  let e₃ : {τ : PinnedAssignments.Free (branchPins U j₀) → A // τ ∈ C ∧ H (PinnedAssignments.extend (branchPins U j₀) ξ τ)} ≃
      ↥(C.filter (BernoulliCandidates.Present row' w)) :=
    { toFun := fun τ => ⟨τ.val,Finset.mem_filter.mpr ⟨τ.property.1,
        (fixed_branch_present support U j₀ ξ τ.val w hm).mp τ.property.2⟩⟩
      invFun := fun τ => ⟨τ.val,(Finset.mem_filter.mp τ.property).1,
        (fixed_branch_present support U j₀ ξ τ.val w hm).mpr (Finset.mem_filter.mp τ.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,extensionCount,BernoulliCandidates.count,C,row',ξ] using Fintype.card_congr ((e₁.trans e₂).trans e₃)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ExtensionConditioning
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

omit [Fintype R] [DecidableEq R] in
lemma residual_ne_branch (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (σ : PinnedAssignments.Free (branchPins U j₀) → A)
    (hσ : σ ∈ PinnedAssignments.candidates (field U) (branchPins U j₀) ξ)
    (s : ExtPos support U j₀) (r : R) :
    row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s) ≠
      TableModel.row support (fun f => ξ (coord U j₀ f)) r := by
  intro he
  have hr : s.2.val = r := congrArg Sigma.fst he
  subst r
  have hf : ∃ f ∈ support s.2.val, f ∉ U := by
    simpa [Finset.subset_iff] using s.2.property
  obtain ⟨f,hf,hfu⟩ := hf
  have hex : (fun f : support s.2.val =>
      PinnedAssignments.extend (branchPins U j₀) ξ σ (coord U s.1.val f.val)) =
      (fun f : support s.2.val => ξ (coord U j₀ f.val)) := eq_of_heq (Sigma.mk.inj he).2
  have hread := congrFun hex ⟨f,hf⟩
  have hpin : coord U j₀ f ∈ branchPins U j₀ := Finset.mem_image_of_mem _ (Finset.mem_univ f)
  have hp := PinnedAssignments.extend_pin (branchPins U j₀) ξ σ _ hpin
  have hi := (Finset.mem_filter.mp hσ).2
  have hcoord := hi (coord U s.1.val f) (coord U j₀ f) (by simp) (hread.trans hp.symm)
  have hj : s.1.val = j₀ := by simpa [coord,hfu] using hcoord
  exact s.1.property hj

lemma extension_depends (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (w z : TableModel.Entry (A := A) support → Bool)
    (hwz : ∀ i, i ∉ Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))) → w i = z i) :
    extensionCount support U j₀ ξ w = extensionCount support U j₀ ξ z := by
  unfold extensionCount BernoulliCandidates.count
  congr 1
  apply Finset.filter_congr
  intro σ hσ
  have ht (s : ExtPos support U j₀) :
      w (row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s)) =
      z (row support U (PinnedAssignments.extend (branchPins U j₀) ξ σ) (extPos support U j₀ s)) := by
    apply hwz
    rintro hm
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hm
    exact residual_ne_branch support U j₀ ξ σ hσ s r hr.symm
  simp only [BernoulliCandidates.Present,ht]

/-- The entire law of the residual extension count is unchanged by conditioning
on the fixed branch being an actual match. -/
theorem extension_conditioning (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (g : ℕ → ℝ) :
    (TableModel.law support p hp).expect (fun w =>
      if TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) then
        g (extensionCount support U j₀ ξ w) else 0) =
      (∏ r, p r) * (TableModel.law support p hp).expect (fun w => g (extensionCount support U j₀ ξ w)) := by
  have hh := FiniteLaw.bernoulliProduct_event_mul (fun i : TableModel.Entry (A := A) support => p i.1)
    (fun i => hp i.1) (Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))))
    (fun w => g (extensionCount support U j₀ ξ w))
    (fun w z h => congrArg g (extension_depends support U j₀ ξ w z h))
  have he (w : TableModel.Entry (A := A) support → Bool) :
      (∀ i ∈ Finset.univ.image (TableModel.row support (fun f => ξ (coord U j₀ f))), w i = true) ↔
        TableModel.IsMatch support w (fun f => ξ (coord U j₀ f)) := by
    simp [TableModel.IsMatch]
  simp only [he,Finset.prod_image (fun _ _ _ _ h => TableModel.row_injective support _ h)] at hh
  exact hh

lemma leaf_expect (support : R → Finset F) (U : Finset F) (e : F)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (leafCount support U e ξ w : ℝ)) =
      (PinnedAssignments.candidates (field U) (leafPins U e) ξ).card *
        ∏ s : Pos (B := B) support U, p (array support U s) := by
  apply BernoulliCandidates.expect_count
  · intro σ hσ
    exact row_injective support U _ ((fieldwise_iff U _).mp (Finset.mem_filter.mp hσ).2)
  · intros; rfl

lemma extension_expect (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ξ w : ℝ)) =
      (PinnedAssignments.candidates (field U) (branchPins U j₀) ξ).card *
        ∏ s : ExtPos support U j₀, p s.2.val := by
  apply BernoulliCandidates.expect_count
  · intro σ hσ
    exact ext_injective support U j₀ _ (Finset.mem_filter.mp hσ).2
  · intros; rfl

lemma leaf_expect_eq (support : R → Finset F) (U : Finset F) (e : F)
    (ξ ζ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ)
    (hζ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ζ) :
    (TableModel.law support p hp).expect (fun w => (leafCount support U e ξ w : ℝ)) =
      (TableModel.law support p hp).expect (fun w => (leafCount support U e ζ w : ℝ)) := by
  rw [leaf_expect,leaf_expect,PinnedAssignments.card_candidates_eq _ _ ξ ζ hξ hζ]

lemma extension_expect_eq (support : R → Finset F) (U : Finset F) (j₀ : B)
    (ξ ζ : Var (B := B) U → A) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) :
    (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ξ w : ℝ)) =
      (TableModel.law support p hp).expect (fun w => (extensionCount support U j₀ ζ w : ℝ)) := by
  rw [extension_expect,extension_expect,PinnedAssignments.card_candidates_eq _ _ ξ ζ
    (branch_pin_fieldwise U j₀ ξ) (branch_pin_fieldwise U j₀ ζ)]

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LeafFiber
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

/-- A total extension of the specified distinct leaf values. The filler only
occupies other field names and plays no part in the pinned statistic. -/
def leafValues (U : Finset F) (b : B ↪ A) (a₀ : A) : Var (B := B) U → A
  | .inl _ => a₀
  | .inr jf => b jf.1

omit [Fintype F] [Fintype B] [Fintype A] [DecidableEq F] [DecidableEq B]
  [DecidableEq A] [Nonempty B] in
lemma leafValues_fieldwise (U : Finset F) (b : B ↪ A) (a₀ : A) :
    PinnedAssignments.Fieldwise (field U) (leafValues U b a₀) := by
  apply (fieldwise_iff U _).mpr
  intro f j k h
  exact b.injective h

omit [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
lemma leaf_pin_fieldwise (U : Finset F) (e : F) (b : B ↪ A) (a₀ : A) :
    PinnedAssignments.PinFieldwise (field U) (leafPins U e) (leafValues U b a₀) := by
  intro v _ w _
  exact leafValues_fieldwise U b a₀ v w

def starLeaves (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (z : Stars (B := B) support U w) : B ↪ A where
  toFun j := z.val (coord U j e)
  inj' := by
    intro j k h
    exact (fieldwise_iff U z.val).mp z.property.1 ⟨e,he⟩ (by simpa [coord,he] using h)

omit [Fintype A] [DecidableEq B] [DecidableEq A] [Nonempty B] in
lemma leaves_eq_iff (U : Finset F) (e : F) (he : e ∉ U) (b : B ↪ A) (a₀ : A)
    (σ : Var (B := B) U → A) :
    (∀ j, σ (coord U j e) = b j) ↔ ∀ v ∈ leafPins U e, σ v = leafValues U b a₀ v := by
  constructor
  · intro h v hv
    have ht := (mem_leafPins U e v).mp hv
    cases v with
    | inl f => exact False.elim (he ((show f.val = e from ht) ▸ f.property))
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      have hf : f = ⟨e,he⟩ := Subtype.ext ht
      subst f
      simpa [coord,he,leafValues] using h j
  · intro h j
    have hv : coord (B := B) U j e ∈ leafPins U e := by simp
    simpa [coord,he,leafValues] using h _ hv

omit [DecidableEq R] in
/-- The leaf count is the exact fiber size of the uniform present-star law,
not the count of a surrogate independently resampled star. -/
theorem card_leaf_fiber (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (b : B ↪ A) (a₀ : A) :
    Fintype.card {z : Stars (B := B) support U w // starLeaves support U e he w z = b} =
      leafCount support U e (leafValues U b a₀) w := by
  classical
  let ξ := leafValues U b a₀
  let H : (Var (B := B) U → A) → Prop := BernoulliCandidates.Present (row support U) w
  let E := {z : Var (B := B) U → A // PinnedAssignments.Fieldwise (field U) z ∧
    (∀ v ∈ leafPins U e, z v = ξ v) ∧ H z}
  let e₁ : {z : Stars (B := B) support U w // starLeaves support U e he w z = b} ≃ E :=
    { toFun := fun z => ⟨z.val.val,z.val.property.1,
        (leaves_eq_iff U e he b a₀ z.val.val).mp (fun j => by
          have hh := congrArg (fun f : B ↪ A => f j) z.property
          exact hh),z.val.property.2⟩
      invFun := fun z => ⟨⟨z.val,z.property.1,z.property.2.2⟩,by
        apply DFunLike.ext
        intro j
        exact (leaves_eq_iff U e he b a₀ z.val).mpr z.property.2.1 j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ := PinnedAssignments.fiberEquiv (field U) (leafPins U e) ξ H
  let C := PinnedAssignments.candidates (field U) (leafPins U e) ξ
  let row' := fun τ => row support U (PinnedAssignments.extend (leafPins U e) ξ τ)
  let e₃ : {τ : PinnedAssignments.Free (leafPins U e) → A // τ ∈ C ∧ H (PinnedAssignments.extend (leafPins U e) ξ τ)} ≃
      ↥(C.filter (BernoulliCandidates.Present row' w)) :=
    { toFun := fun τ => ⟨τ.val,Finset.mem_filter.mpr τ.property⟩
      invFun := fun τ => ⟨τ.val,Finset.mem_filter.mp τ.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,leafCount,BernoulliCandidates.count,C,row',ξ] using
    Fintype.card_congr ((e₁.trans e₂).trans e₃)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Deviation
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

def branchDeviation (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  ∑ σ : F → A, if TableModel.IsMatch support w σ then
    |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0

def leafDeviation (support : R → Finset F) (U : Finset F) (e : F) (a₀ : A) (b : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  ∑ a : B ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|

omit [DecidableEq R] in
lemma branchDeviation_nonneg (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : 0 ≤ branchDeviation support U j a w := by
  apply Finset.sum_nonneg
  intro σ _
  split_ifs <;> positivity

omit [DecidableEq R] in
lemma leafDeviation_nonneg (support : R → Finset F) (U : Finset F) (e : F) (a₀ : A) (b : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) : 0 ≤ leafDeviation (B := B) support U e a₀ b w := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Summing the conditional first-moment bounds costs the expected number of
master matches, *not* the number of all assignments without its match factor. -/
theorem expect_branchDeviation (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ σ : F → A,
      (TableModel.law support p hp).variance (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ≤
        r * (TableModel.law support p hp).expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ^ 2) :
    let μ := TableModel.law (A := A) support p hp
    let a := μ.expect (fun w => (extensionCount support U j ξ w : ℝ))
    μ.expect (branchDeviation support U j a) ≤
      ((Fintype.card (F → A) : ℝ) * ∏ r, p r) * Real.sqrt r * a := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  let a := μ.expect (fun w => (extensionCount support U j ξ w : ℝ))
  change μ.expect (branchDeviation support U j a) ≤ _
  have hs (σ : F → A) : μ.expect (fun w => if TableModel.IsMatch support w σ then
      |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0) ≤
        (∏ s, p s) * (Real.sqrt r * a) := by
    have hc := extension_conditioning support U j (branchValues (B := B) U σ) p hp (fun n => |(n : ℝ) - a|)
    simp only [branchValues_coord] at hc
    rw [show μ.expect (fun w => if TableModel.IsMatch support w σ then
      |(extensionCount support U j (branchValues U σ) w : ℝ) - a| else 0) =
      (∏ s, p s) * μ.expect (fun w => |(extensionCount support U j (branchValues U σ) w : ℝ) - a|) from hc]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => (hp s).1)
    have he : μ.expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) = a :=
      extension_expect_eq support U j _ ξ p hp
    have hh := μ.expect_abs_sub_le_relative (fun w => (extensionCount support U j (branchValues U σ) w : ℝ))
      hr (μ.expect_nonneg fun _ => Nat.cast_nonneg _) (hv σ)
    simpa only [he] using hh
  unfold branchDeviation
  rw [μ.expect_sum]
  calc
    _ ≤ ∑ _σ : F → A, (∏ s, p s) * (Real.sqrt r * a) := Finset.sum_le_sum fun σ _ => hs σ
    _ = _ := by simp [a,μ]; ring

/-- The corresponding unconditional L1 bound for ordered-distinct leaf lists. -/
theorem expect_leafDeviation (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ) (a₀ : A)
    {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ a : B ↪ A,
      (TableModel.law support p hp).variance (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) ≤
        r * (TableModel.law support p hp).expect (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) ^ 2) :
    let μ := TableModel.law (A := A) support p hp
    let b := μ.expect (fun w => (leafCount support U e ξ w : ℝ))
    μ.expect (leafDeviation (B := B) support U e a₀ b) ≤
      (Fintype.card (B ↪ A) : ℝ) * Real.sqrt r * b := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  let b := μ.expect (fun w => (leafCount support U e ξ w : ℝ))
  change μ.expect (leafDeviation support U e a₀ b) ≤ _
  unfold leafDeviation
  rw [μ.expect_sum]
  calc
    _ ≤ ∑ _a : B ↪ A, Real.sqrt r * b := by
      apply Finset.sum_le_sum
      intro a _
      have he : μ.expect (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ)) = b :=
        leaf_expect_eq support U e _ ξ p hp (leaf_pin_fieldwise U e a a₀) hξ
      have hh := μ.expect_abs_sub_le_relative (fun w => (leafCount support U e (leafValues U a a₀) w : ℝ))
        hr (μ.expect_nonneg fun _ => Nat.cast_nonneg _) (hv a)
      simpa only [he] using hh
    _ = _ := by simp [b,μ]; ring

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarMean
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction

lemma sum_subtype_eq_ite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ a : {a // P a}, f a.val) = ∑ a, if P a then f a else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) f).symm

namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

abbrev starCount (support : R → Finset F) (U : Finset F)
    (w : TableModel.Entry (A := A) support → Bool) := Fintype.card (Stars (B := B) support U w)

omit [DecidableEq R] in
lemma starCount_branch (support : R → Finset F) (U : Finset F) (j : B)
    (w : TableModel.Entry (A := A) support → Bool) :
    (starCount (B := B) support U w : ℝ) = ∑ σ : F → A, if TableModel.IsMatch support w σ then
      (extensionCount support U j (branchValues U σ) w : ℝ) else 0 := by
  classical
  calc
    _ = ∑ σ : Matches support w, (Fintype.card {z : Stars (B := B) support U w // starBranch support U w j z = σ} : ℝ) := by
      rw [← Nat.cast_sum,FiniteLaw.card_fibers]
    _ = ∑ σ : Matches support w, (extensionCount support U j (branchValues U σ.val) w : ℝ) := by
      simp only [card_branch_fiber]
    _ = _ := sum_subtype_eq_ite (TableModel.IsMatch support w)
      (fun σ : F → A => (extensionCount support U j (branchValues U σ) w : ℝ))

omit [DecidableEq R] in
lemma starCount_leaf (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (w : TableModel.Entry (A := A) support → Bool) (a₀ : A) :
    (starCount (B := B) support U w : ℝ) = ∑ b : B ↪ A, (leafCount support U e (leafValues U b a₀) w : ℝ) := by
  classical
  calc
    _ = ∑ b : B ↪ A, (Fintype.card {z : Stars (B := B) support U w // starLeaves support U e he w z = b} : ℝ) := by
      rw [← Nat.cast_sum,FiniteLaw.card_fibers]
    _ = _ := by simp only [card_leaf_fiber (a₀ := a₀)]

omit [DecidableEq R] in
lemma branchDeviation_subtype (support : R → Finset F) (U : Finset F) (j : B) (a : ℝ)
    (w : TableModel.Entry (A := A) support → Bool) :
    branchDeviation support U j a w =
      ∑ σ : Matches support w, |(extensionCount support U j (branchValues U σ.val) w : ℝ) - a| :=
  (sum_subtype_eq_ite _ _).symm

lemma expect_starCount_branch (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A) :
    let μ := TableModel.law (A := A) support p hp
    μ.expect (fun w => (starCount (B := B) support U w : ℝ)) =
      ((Fintype.card (F → A) : ℝ) * ∏ r, p r) *
        μ.expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  simp_rw [starCount_branch support U j]
  rw [μ.expect_sum]
  have he (σ : F → A) : μ.expect (fun w => if TableModel.IsMatch support w σ then
      (extensionCount support U j (branchValues U σ) w : ℝ) else 0) =
      (∏ r, p r) * μ.expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
    have hh := extension_conditioning support U j (branchValues (B := B) U σ) p hp (fun n => (n : ℝ))
    simp only [branchValues_coord] at hh
    exact hh.trans (congrArg ((∏ r, p r) * ·) (extension_expect_eq support U j _ ξ p hp))
  simp_rw [he]
  simp
  ring

lemma expect_starCount_leaf (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (ξ : Var (B := B) U → A)
    (hξ : PinnedAssignments.PinFieldwise (field U) (leafPins U e) ξ) (a₀ : A) :
    let μ := TableModel.law (A := A) support p hp
    μ.expect (fun w => (starCount (B := B) support U w : ℝ)) =
      (Fintype.card (B ↪ A) : ℝ) * μ.expect (fun w => (leafCount support U e ξ w : ℝ)) := by
  dsimp only
  let μ := TableModel.law (A := A) support p hp
  simp_rw [starCount_leaf support U e he _ a₀]
  rw [μ.expect_sum]
  have hh (b : B ↪ A) : μ.expect (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) =
      μ.expect (fun w => (leafCount support U e ξ w : ℝ)) :=
    leaf_expect_eq support U e _ ξ p hp (leaf_pin_fieldwise U e b a₀) hξ
  simp_rw [hh]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

lemma extensionMean_pos [Nonempty A] (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (ξ : Var (B := B) U → A) (hN : 4 * Fintype.card (Var (B := B) U) ≤ Fintype.card A) :
    0 < (TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j ξ w : ℝ)) := by
  rw [extension_expect]
  apply mul_pos
  · have hh := PinnedAssignments.candidates_lower (field U) (branchPins U j) ξ (branch_pin_fieldwise U j ξ) hN
    have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    exact lt_of_lt_of_le (pow_pos (half_pos hn) _) hh
  · exact Finset.prod_pos fun s _ => hpos s.2.val

lemma starMean_pos [Nonempty A] (support : R → Finset F) (U : Finset F) (j : B)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (ξ : Var (B := B) U → A) (hN : 4 * Fintype.card (Var (B := B) U) ≤ Fintype.card A) :
    0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) := by
  rw [expect_starCount_branch (A := A) support U j p hp ξ]
  apply mul_pos
  · exact mul_pos (by exact_mod_cast Fintype.card_pos (α := F → A)) (Finset.prod_pos fun r _ => hpos r)
  · exact extensionMean_pos support U j p hp hpos ξ hN

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarError
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]
lemma expect_div (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.expect (fun a => f a / c) = μ.expect f / c := by
  simp only [expect, mul_div_assoc, Finset.sum_div]

lemma exists_lt_of_expect_lt (μ : FiniteLaw α) (f : α → ℝ) (t : ℝ)
    (h : μ.expect f < t) : ∃ a, f a < t := by
  by_contra! hn
  have hh := μ.expect_mono hn
  rw [μ.expect_const] at hh
  exact (not_lt_of_ge hh) h
end FiniteLaw

namespace StarModel
variable {F R B A : Type*} [Fintype F] [Fintype R] [Fintype B] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Nonempty B]

/-- A single error statistic for the actual table, scaled by its nonrandom
expected star count. The leaf mean, not a fresh independent table, supplies the
normalizing-total estimate. -/
def normalizedError (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) : ℝ :=
  let μ := TableModel.law (A := A) support p hp
  ((∑ j : B, branchDeviation support U j
    (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w) +
    leafDeviation (B := B) support U e a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w) /
    μ.expect (fun w => (starCount (B := B) support U w : ℝ))

lemma normalizedError_nonneg (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) :
    0 ≤ normalizedError support U e p hp a₀ b₀ w := by
  unfold normalizedError
  apply div_nonneg
  · exact add_nonneg (Finset.sum_nonneg fun j _ => branchDeviation_nonneg _ _ _ _ _)
      (leafDeviation_nonneg _ _ _ _ _ _)
  · exact FiniteLaw.expect_nonneg _ (fun _ => Nat.cast_nonneg _)

lemma expect_normalizedError_le (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (rE : B → ℝ) (rL : ℝ) (hrE : ∀ j, 0 ≤ rE j) (hrL : 0 ≤ rL)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hvE : ∀ j (σ : F → A),
      (TableModel.law (A := A) support p hp).variance (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ≤
        rE j * (TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (branchValues U σ) w : ℝ)) ^ 2)
    (hvL : ∀ b : B ↪ A,
      (TableModel.law (A := A) support p hp).variance (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) ≤
        rL * (TableModel.law (A := A) support p hp).expect (fun w => (leafCount support U e (leafValues U b a₀) w : ℝ)) ^ 2) :
    (TableModel.law (A := A) support p hp).expect (normalizedError support U e p hp a₀ b₀) ≤
      (∑ j, Real.sqrt (rE j)) + Real.sqrt rL := by
  let μ := TableModel.law (A := A) support p hp
  let M := μ.expect (fun w => (starCount (B := B) support U w : ℝ))
  have hE (j : B) : μ.expect (branchDeviation support U j
      (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ)))) ≤ Real.sqrt (rE j) * M := by
    have hh := expect_branchDeviation support U j p hp (fun _ => a₀) (hrE j) (hvE j)
    have hm := expect_starCount_branch support U j p hp (fun _ => a₀)
    dsimp only at hh hm
    change M = _ at hm
    rw [hm]
    convert hh using 1
    ring
  have hL : μ.expect (leafDeviation (B := B) support U e a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))) ≤ Real.sqrt rL * M := by
    have hh := expect_leafDeviation (B := B) support U e p hp (leafValues U b₀ a₀)
      (leaf_pin_fieldwise U e b₀ a₀) a₀ hrL hvL
    have hm := expect_starCount_leaf support U e he p hp (leafValues U b₀ a₀)
      (leaf_pin_fieldwise U e b₀ a₀) a₀
    dsimp only at hh hm
    change M = _ at hm
    rw [hm]
    convert hh using 1
    ring
  unfold normalizedError
  rw [μ.expect_div, μ.expect_add, μ.expect_sum]
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ (∑ j, Real.sqrt (rE j) * M) + Real.sqrt rL * M :=
      add_le_add (Finset.sum_le_sum fun j _ => hE j) hL
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma starCount_lower (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) :
    (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) -
      leafDeviation (B := B) support U e a₀ ((TableModel.law (A := A) support p hp).expect
        (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w ≤
      (starCount (B := B) support U w : ℝ) := by
  rw [expect_starCount_leaf support U e he p hp (leafValues U b₀ a₀)
    (leaf_pin_fieldwise U e b₀ a₀) a₀, starCount_leaf support U e he w a₀]
  have hh := FiniteLaw.abs_sum_sub_const
    (fun b : B ↪ A => (leafCount support U e (leafValues U b a₀) w : ℝ))
    ((TableModel.law (A := A) support p hp).expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))
  have hlo := (abs_le.mp hh).1
  unfold leafDeviation
  linarith

lemma deviations_le_of_error (support : R → Finset F) (U : Finset F) (e : F)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) {ε : ℝ}
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    (∀ j : B, branchDeviation support U j
      ((TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w ≤
      ε * (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ))) ∧
    leafDeviation (B := B) support U e a₀ ((TableModel.law (A := A) support p hp).expect
      (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ))) w ≤
      ε * (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)) := by
  have hh := (div_le_iff₀ hM).mp hε
  constructor
  · intro j
    have hsum := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      branchDeviation_nonneg support U j
        ((TableModel.law (A := A) support p hp).expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ))) w)
      (Finset.mem_univ j)
    exact hsum.trans ((le_add_of_nonneg_right (leafDeviation_nonneg _ _ _ _ _ _)).trans hh)
  · exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => branchDeviation_nonneg _ _ _ _ _)).trans hh

lemma starCount_pos_of_error (support : R → Finset F) (U : Finset F) (e : F) (he : e ∉ U)
    (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (a₀ : A) (b₀ : B ↪ A)
    (w : TableModel.Entry (A := A) support → Bool) {ε : ℝ} (hε1 : ε < 1)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect (fun w => (starCount (B := B) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    0 < starCount (B := B) support U w := by
  have hl := starCount_lower support U e he p hp a₀ b₀ w
  have hd := (deviations_le_of_error support U e p hp a₀ b₀ w hM hε).2
  have hs : 0 < (starCount (B := B) support U w : ℝ) := by nlinarith
  exact_mod_cast hs

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarRate
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
variable {B A : Type*} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
  [Nonempty B] [Nonempty A]

abbrev actualProbability (α β δ : ℝ) (A : Type*) [Fintype A] (r : Row) : ℝ :=
  (Fintype.card A : ℝ) ^ (-actualRowCost α β δ r)

omit [DecidableEq A] in
lemma actualProbability_mem {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (r : Row) :
    actualProbability α β δ A r ∈ Set.Icc (0:ℝ) 1 :=
  TableModel.powerProbability_mem
    (by exact_mod_cast Fintype.card_pos (α := A)) (actualRowCost_nonneg ha hb hd r)

omit [DecidableEq A] in
lemma actualProbability_pos (α β δ : ℝ) (r : Row) : 0 < actualProbability α β δ A r :=
  Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos (α := A)) _

def extensionRate (U : Finset Field) (j : B) (N : ℕ) : ℝ :=
  Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j)) *
    2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j)) * (N : ℝ) ^ (-(1/2:ℝ))

def leafRate (U : Finset Field) (e : Field) (N : ℕ) : ℝ :=
  Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) *
    2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e)) * (N : ℝ) ^ (-(1/2:ℝ))

def errorRate (U : Finset Field) (e : Field) (N : ℕ) : ℝ :=
  (∑ j : B, Real.sqrt (extensionRate U j N)) + Real.sqrt (leafRate (B := B) U e N)

omit [Nonempty B] in
lemma errorRate_tendsto (U : Finset Field) (e : Field) :
    Tendsto (errorRate (B := B) U e) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have he (j : B) : Tendsto (fun N => Real.sqrt (extensionRate U j N)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hn.const_mul
      ((Fintype.card (BernoulliCandidates.OverlapType (StarModel.ExtPos rowSupport U j)) : ℝ) *
        2 ^ Fintype.card (PinnedAssignments.Free (StarModel.branchPins U j))))
    simpa only [mul_zero,Real.sqrt_zero,Function.comp_def,extensionRate] using hh
  have hl : Tendsto (fun N => Real.sqrt (leafRate (B := B) U e N)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hn.const_mul
      ((Fintype.card (BernoulliCandidates.OverlapType (StarModel.Pos (B := B) rowSupport U)) : ℝ) *
        2 ^ Fintype.card (PinnedAssignments.Free (StarModel.leafPins (B := B) U e))))
    simpa only [mul_zero,Real.sqrt_zero,Function.comp_def,leafRate] using hh
  unfold errorRate
  simpa only [Finset.sum_const_zero,zero_add] using
    (tendsto_finsetSum Finset.univ (fun j _ => he j)).add hl

/-- All constants in the error estimate are independent of the alphabet,
parameters and the pinned values. Only the fixed finite star template remains. -/
theorem expectedError_le {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (Fintype.card B : ℝ) * (β+90*δ) ≤ 1/2)
    (U : Finset Field) (e : Field) (he : e ∉ U)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ pattern.exponent (U ∪ W) - pattern.exponent U)
    (a₀ : A) (b₀ : B ↪ A) (hN : 4 * Fintype.card (StarModel.Var (B := B) U) ≤ Fintype.card A) :
    let p := actualProbability α β δ A
    let hp := actualProbability_mem (A := A) ha hb hd
    (TableModel.law rowSupport p hp).expect (StarModel.normalizedError rowSupport U e p hp a₀ b₀) ≤
      errorRate (B := B) U e (Fintype.card A) := by
  apply StarModel.expect_normalizedError_le rowSupport U e he
    (actualProbability α β δ A) (actualProbability_mem (A := A) ha hb hd) a₀ b₀
    (fun j => extensionRate U j (Fintype.card A)) (leafRate (B := B) U e (Fintype.card A))
  · intro j; unfold extensionRate; positivity
  · unfold leafRate; positivity
  · exact StarModel.starMean_pos rowSupport U (Classical.choice inferInstance) _ _
      (actualProbability_pos α β δ) (fun _ => a₀) hN
  · intro j σ
    exact extension_variance_bound ha hb hd hsmall U j gap (StarModel.branchValues U σ) hN
  · intro b
    exact leaf_variance_bound ha hb hd hsmall U e he gap (StarModel.leafValues U b a₀)
      (StarModel.leaf_pin_fieldwise U e b a₀) hN

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end
