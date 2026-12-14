-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0111
import OAI.Fused.B0008
import OAI.Fused.B0112
import OAI.Fused.B0113

-- SOURCE OAI.Geometry.HyperbolicGroups.Moment
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

def variance (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  μ.expect (fun a => (f a - μ.expect f) ^ 2)

lemma variance_nonneg (μ : FiniteLaw α) (f : α → ℝ) : 0 ≤ μ.variance f :=
  μ.expect_nonneg (fun _ => sq_nonneg _)

lemma variance_eq (μ : FiniteLaw α) (f : α → ℝ) :
    μ.variance f = μ.expect (fun a => f a ^ 2) - μ.expect f ^ 2 := by
  unfold variance
  simp_rw [sub_sq, show ∀ a, 2 * f a * μ.expect f = (2 * μ.expect f) * f a by intro a; ring]
  rw [μ.expect_add, μ.expect_sub, μ.expect_mul, μ.expect_const]
  ring

lemma expect_abs_sub_le (μ : FiniteLaw α) (f : α → ℝ) :
    μ.expect (fun a => |f a - μ.expect f|) ≤ Real.sqrt (μ.variance f) := by
  simpa only [sq_abs, variance] using μ.expect_le_sqrt (fun a => |f a - μ.expect f|)

lemma markov (μ : FiniteLaw α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) {c : ℝ}
    (hc : 0 < c) : μ.prob (fun a => c ≤ f a) ≤ μ.expect f / c := by
  classical
  apply (le_div_iff₀ hc).mpr
  rw [prob]
  calc
    _ = μ.expect (fun a => c * if c ≤ f a then 1 else 0) := by
      rw [μ.expect_mul]; ring
    _ ≤ μ.expect f := μ.expect_mono fun a => by
      split_ifs with h <;> simp_all

lemma chebyshev (μ : FiniteLaw α) (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    μ.prob (fun a => c ≤ |f a - μ.expect f|) ≤ μ.variance f / c ^ 2 := by
  classical
  have he (a : α) : c ≤ |f a - μ.expect f| ↔ c ^ 2 ≤ (f a - μ.expect f) ^ 2 := by
    rw [← sq_abs (f a - μ.expect f)]
    exact (sq_le_sq₀ hc.le (abs_nonneg _)).symm
  simp_rw [he]
  exact μ.markov _ (fun _ => sq_nonneg _) (sq_pos_of_pos hc)

end FiniteLaw

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

def candidateCount (support : R → Finset F) (C : Finset (F → A))
    (w : Entry (A := A) support → Bool) : ℕ := (C.filter (IsMatch support w)).card

omit [Fintype F] in
lemma expect_candidateCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (C : Finset (F → A)) :
    (law support p hp).expect (fun w => (candidateCount support C w : ℝ)) =
      C.card * ∏ r, p r := by
  classical
  have he (w : Entry (A := A) support → Bool) :
      (candidateCount support C w : ℝ) = ∑ σ ∈ C, if IsMatch support w σ then 1 else 0 := by
    simp [candidateCount]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ ∈ C, (∏ r, p r) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact prob_isMatch support p hp σ
    _ = _ := by simp

omit [Fintype F] in
lemma expect_candidateCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (C : Finset (F → A)) :
    (law support p hp).expect (fun w => (candidateCount support C w : ℝ) ^ 2) =
      ∑ σ ∈ C, ∑ τ ∈ C,
        (law support p hp).prob (fun w => IsMatch support w σ ∧ IsMatch support w τ) := by
  classical
  have hc (w : Entry (A := A) support → Bool) :
      (candidateCount support C w : ℝ) ^ 2 =
      ∑ σ ∈ C, ∑ τ ∈ C, if IsMatch support w σ ∧ IsMatch support w τ then 1 else 0 := by
    have hcount : (candidateCount support C w : ℝ) =
        ∑ σ ∈ C, if IsMatch support w σ then 1 else 0 := by simp [candidateCount]
    rw [hcount, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : IsMatch support w σ <;> by_cases hτ : IsMatch support w τ <;> simp [hσ, hτ]
  simp_rw [hc]
  unfold FiniteLaw.prob FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]

/-- Arbitrary fixed named fields, not pairwise-distinct numerical letters. -/
def pinCandidates (P : Finset F) (ξ : F → A) : Finset (F → A) :=
  Finset.univ.filter (fun σ => ∀ i ∈ P, σ i = ξ i)

lemma card_pinCandidates (P : Finset F) (ξ : F → A) :
    ((pinCandidates P ξ).card : ℝ) = (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) := by
  rw [← sum_coincidence ξ P]
  simp [pinCandidates]

lemma sum_pin_coincidence (P W : Finset F) {σ ξ : F → A}
    (hσ : σ ∈ pinCandidates P ξ) :
    (∑ τ ∈ pinCandidates P ξ, if ∀ i ∈ W, σ i = τ i then (1 : ℝ) else 0) =
      (Fintype.card A : ℝ) ^ (Fintype.card F - (W ∪ P).card) := by
  classical
  have hp := (Finset.mem_filter.mp hσ).2
  rw [← sum_coincidence σ (W ∪ P)]
  unfold pinCandidates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro τ _
  have he : (∀ i ∈ P, τ i = ξ i) ∧ (∀ i ∈ W, σ i = τ i) ↔
      ∀ i ∈ W ∪ P, τ i = σ i := by
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (h2 i hi).symm
      · exact (h1 i hi).trans (hp i hi).symm
    · intro h
      exact ⟨fun i hi => (h i (Finset.mem_union_right W hi)).trans (hp i hi),
        fun i hi => (h i (Finset.mem_union_left P hi)).symm⟩
  rw [← ite_and]
  simp only [he]

lemma sum_pin_inverse_overlap (support : R → Finset F) (p : R → ℝ)
    (P : Finset F) {σ ξ : F → A} (hσ : σ ∈ pinCandidates P ξ) :
    (∑ τ ∈ pinCandidates P ξ, (∏ r ∈ overlapRows support σ τ, p r)⁻¹) =
      ∑ J : Finset R, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  simp_rw [inverse_overlap_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← sum_pin_coincidence P (J.biUnion support) hσ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  split_ifs <;> simp_all

/-- Exact second moment, uniform in all pinned values. -/
lemma expect_pinCount_sq (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (P : Finset F) (ξ : F → A) :
    (law support p hp).expect (fun w => (candidateCount support (pinCandidates P ξ) w : ℝ) ^ 2) =
      (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) *
      ∑ J : Finset R, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  classical
  rw [expect_candidateCount_sq]
  simp_rw [prob_pair support p hp hpos, div_eq_mul_inv, ← Finset.mul_sum]
  calc
    _ = (∏ r, p r) ^ 2 * ∑ σ ∈ pinCandidates P ξ,
        ∑ J : Finset R, (Fintype.card A : ℝ) ^
          (Fintype.card F - (J.biUnion support ∪ P).card) *
          ∏ r ∈ J, ((p r)⁻¹ - 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ hσ
      exact sum_pin_inverse_overlap support p P hσ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_pinCandidates]; ring

/-- Every nonempty row overlap, and only those overlaps, contributes to variance. -/
lemma variance_pinCount (support : R → Finset F) (p : R → ℝ)
    (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1) (hpos : ∀ r, 0 < p r)
    (P : Finset F) (ξ : F → A) :
    (law support p hp).variance (fun w => (candidateCount support (pinCandidates P ξ) w : ℝ)) =
      (∏ r, p r) ^ 2 * (Fintype.card A : ℝ) ^ (Fintype.card F - P.card) *
      ∑ J ∈ (Finset.univ : Finset (Finset R)).erase ∅, (Fintype.card A : ℝ) ^
        (Fintype.card F - (J.biUnion support ∪ P).card) *
        ∏ r ∈ J, ((p r)⁻¹ - 1) := by
  rw [FiniteLaw.variance_eq, expect_pinCount_sq support p hp hpos,
    expect_candidateCount, card_pinCandidates]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset R))]
  simp only [Finset.biUnion_empty, Finset.empty_union, Finset.prod_empty, mul_one]
  ring

end TableModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Chernoff
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α : Type*} [Fintype α]

lemma prob_mono (μ : FiniteLaw α) {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a → F a) : μ.prob E ≤ μ.prob F := by
  apply μ.expect_mono
  intro a
  by_cases he : E a
  · simp [he,h a he]
  · simp [he]
    split_ifs <;> norm_num

lemma prob_or_le (μ : FiniteLaw α) (E F : α → Prop) [DecidablePred E] [DecidablePred F] :
    μ.prob (fun a => E a ∨ F a) ≤ μ.prob E + μ.prob F := by
  rw [prob, prob, prob, ← μ.expect_add]
  apply μ.expect_mono
  intro a
  by_cases he : E a <;> by_cases hf : F a <;> simp [he,hf]

lemma bernoulli_centered_exp_le {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    (1-p)*Real.exp (t*(0-p)) + p*Real.exp (t*(1-p)) ≤ Real.exp (p*t^2) := by
  have he : Real.exp t - 1 - t ≤ t^2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
  calc
    _ = Real.exp (-t*p) * (1+p*(Real.exp t-1)) := by
      rw [show t*(1-p) = -t*p+t by ring, show t*(0-p) = -t*p by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-t*p) * Real.exp (p*(Real.exp t-1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := Real.add_one_le_exp (p*(Real.exp t-1))
      linarith
    _ = Real.exp (p*(Real.exp t-1-t)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hp.1)

/-- The centered Bernoulli count in a specified trial set. Trials belonging to
other table entries are integrated out, not made dependent. -/
def centeredCount {I : Type*} [Fintype I] (p : I → ℝ) (S : Finset I) (w : I → Bool) : ℝ :=
  ∑ i ∈ S, ((if w i then (1:ℝ) else 0) - p i)

lemma centeredCount_mgf {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I) {t : ℝ} (ht : |t| ≤ 1) :
    (bernoulliProduct p hp).expect (fun w => Real.exp (t*centeredCount p S w)) ≤
      Real.exp ((∑ i ∈ S, p i)*t^2) := by
  classical
  have hx (w : I → Bool) : Real.exp (t*centeredCount p S w) =
      ∏ i, Real.exp (t*(if i ∈ S then (if w i then (1:ℝ) else 0)-p i else 0)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [centeredCount,Finset.mul_sum,mul_ite,mul_zero]
    simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [hx]
  rw [bernoulliProduct_expect_product p hp
    (fun i (b : Bool) => Real.exp (t*(if i ∈ S then (if b then (1:ℝ) else 0)-p i else 0)))]
  calc
    _ ≤ ∏ i, Real.exp (if i ∈ S then p i*t^2 else 0) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp i).2) (Real.exp_pos _).le)
          (mul_nonneg (hp i).1 (Real.exp_pos _).le)
      · intro i _
        by_cases hi : i ∈ S
        · simpa [hi] using bernoulli_centered_exp_le (hp i) ht
        · simp [hi]
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp [Finset.sum_mul]

/-- Two-sided multiplicative Chernoff estimate, with an explicit constant 4.
It suffices for the simultaneous six-letter pair counts. -/
theorem centeredCount_chernoff {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset I)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (bernoulliProduct p hp).prob (fun w => ε*(∑ i ∈ S, p i) ≤ |centeredCount p S w|) ≤
      2*Real.exp (-ε^2*(∑ i ∈ S, p i)/4) := by
  classical
  let μ := bernoulliProduct p hp
  let m := ∑ i ∈ S, p i
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have htail (s : ℝ) (hs : |s| = t) :
      μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) ≤ Real.exp (-ε^2*m/4) := by
    have hh := μ.markov (fun w => Real.exp (s*centeredCount p S w))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (t*ε*m))
    have hm := centeredCount_mgf p hp S (show |s| ≤ 1 by rw [hs]; exact ht1)
    have hsq : s^2 = t^2 := by rw [← sq_abs,hs]
    have he : μ.prob (fun w => t*ε*m ≤ s*centeredCount p S w) =
        μ.prob (fun w => Real.exp (t*ε*m) ≤ Real.exp (s*centeredCount p S w)) := by
      congr 1; funext w; exact propext Real.exp_le_exp.symm
    rw [he]
    apply hh.trans
    apply (div_le_div_of_nonneg_right hm (Real.exp_pos _).le).trans
    rw [← Real.exp_sub,hsq]
    apply le_of_eq
    congr 1
    dsimp [t,m]
    ring
  have hu := htail t (abs_of_pos ht)
  have hl := htail (-t) (by rw [abs_neg,abs_of_pos ht])
  have hh : μ.prob (fun w => ε*m ≤ |centeredCount p S w|) ≤
      μ.prob (fun w => t*ε*m ≤ t*centeredCount p S w ∨ t*ε*m ≤ -t*centeredCount p S w) := by
    apply μ.prob_mono
    intro w hw
    rcases le_abs.mp hw with h | h
    · left; nlinarith
    · right; nlinarith
  exact hh.trans ((μ.prob_or_le _ _).trans (by linarith))

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GenericTable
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

/-- Row positions of a candidate may belong to the same array. Actual trials,
not row positions, are the independent Bernoulli variables. -/
def Present (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) : Prop :=
  ∀ s, w (row σ s) = true

instance (row : (V → A) → S → I) (w : I → Bool) (σ : V → A) :
    Decidable (Present row w σ) := inferInstanceAs (Decidable (∀ position, w (row σ position) = true))

def count (row : (V → A) → S → I) (C : Finset (V → A)) (w : I → Bool) : ℕ :=
  (C.filter (Present row w)).card

def shared (row : (V → A) → S → I) (σ τ : V → A) : Finset S :=
  Finset.univ.filter (fun s => ∃ r, row τ s = row σ r)

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma shared_image (row : (V → A) → S → I) (σ τ : V → A) :
    (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)) =
      (shared row σ τ).image (row τ) := by
  classical
  ext i
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    shared, Finset.mem_filter]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    exact ⟨s, ⟨r, hs.trans hr.symm⟩, hs⟩
  · rintro ⟨s, ⟨r,he⟩,hs⟩
    exact ⟨⟨r, he.symm.trans hs⟩,⟨s,hs⟩⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_present (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ : V → A)
    (hi : Function.Injective (row σ)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ) =
      ∏ s, p (row σ s) := by
  classical
  have he (w : I → Bool) : Present row w σ ↔
      ∀ i ∈ Finset.univ.image (row σ), w i = true := by
    simp [Present]
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all,
    Finset.prod_image (fun _ _ _ _ h => hi h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma prob_pair (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (σ τ : V → A)
    (hσ : Function.Injective (row σ)) (hτ : Function.Injective (row τ))
    (hpos : ∀ s, 0 < p (row τ s)) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => Present row w σ ∧ Present row w τ) =
      (∏ s, p (row σ s)) * (∏ s, p (row τ s)) *
        (∏ s ∈ shared row σ τ, p (row τ s))⁻¹ := by
  classical
  have he (w : I → Bool) : Present row w σ ∧ Present row w τ ↔
      ∀ i ∈ Finset.univ.image (row σ) ∪ Finset.univ.image (row τ), w i = true := by
    simp only [Present, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσ, hτ⟩ i (⟨r, hr⟩ | ⟨r, hr⟩)
      · simpa only [← hr] using hσ r
      · simpa only [← hr] using hτ r
    · intro hh
      exact ⟨fun r => hh _ (Or.inl ⟨r, rfl⟩), fun r => hh _ (Or.inr ⟨r, rfl⟩)⟩
  have hov : (∏ i ∈ (Finset.univ.image (row σ)) ∩ (Finset.univ.image (row τ)), p i) =
      ∏ s ∈ shared row σ τ, p (row τ s) := by
    rw [shared_image, Finset.prod_image (fun _ _ _ _ h => hτ h)]
  have hne : (∏ s ∈ shared row σ τ, p (row τ s)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun s _ => hpos s))
  apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
  simp only [FiniteLaw.prob, he]
  rw [FiniteLaw.bernoulliProduct_all, ← hov, Finset.prod_union_inter,
    Finset.prod_image (fun _ _ _ _ h => hσ h),
    Finset.prod_image (fun _ _ _ _ h => hτ h)]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma expect_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ)) =
      C.card * ∏ s, q s := by
  classical
  have he (w : I → Bool) : (count row C w : ℝ) =
      ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
  simp_rw [he]
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ ∈ C, ∏ s, q s := by
      apply Finset.sum_congr rfl
      intro σ hσ
      change (FiniteLaw.bernoulliProduct p hp).prob _ = _
      rw [prob_present row p hp σ (hi σ hσ)]
      simp_rw [hq σ hσ]
    _ = _ := by simp

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq S] [DecidableEq A] in
lemma variance_count (row : (V → A) → S → I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (C : Finset (V → A))
    (hi : ∀ σ ∈ C, Function.Injective (row σ)) (q : S → ℝ) (hpos : ∀ s, 0 < q s)
    (hq : ∀ σ ∈ C, ∀ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).variance (fun w => (count row C w : ℝ)) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, ((∏ s ∈ shared row σ τ, q s)⁻¹ - 1) := by
  classical
  have hc (w : I → Bool) : (count row C w : ℝ) ^ 2 =
      ∑ σ ∈ C, ∑ τ ∈ C, if Present row w σ ∧ Present row w τ then 1 else 0 := by
    have hc : (count row C w : ℝ) = ∑ σ ∈ C, if Present row w σ then 1 else 0 := by simp [count]
    rw [hc, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hσ : Present row w σ <;> by_cases hτ : Present row w τ <;> simp [hσ,hτ]
  have hs : (FiniteLaw.bernoulliProduct p hp).expect (fun w => (count row C w : ℝ) ^ 2) =
      (∏ s, q s) ^ 2 * ∑ σ ∈ C, ∑ τ ∈ C, (∏ s ∈ shared row σ τ, q s)⁻¹ := by
    simp_rw [hc]
    unfold FiniteLaw.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ hτ
    change (FiniteLaw.bernoulliProduct p hp).prob _ = _
    rw [prob_pair row p hp σ τ (hi σ hσ) (hi τ hτ)
      (fun s => by rw [hq τ hτ]; exact hpos s)]
    simp_rw [hq σ hσ, hq τ hτ]
    ring
  rw [FiniteLaw.variance_eq, hs, expect_count row p hp C hi q hq]
  simp_rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- A fixed, finite overcount of all nonempty matching types. Types with
incompatible coordinate constraints simply have zero realizations. -/
abbrev OverlapType (S : Type*) [Fintype S] := {J : Finset S // J.Nonempty} × (S → S)

def OverlapEvent (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) : Prop :=
  ∀ s ∈ o.1.val, row τ s = row σ (o.2 s)

instance (row : (V → A) → S → I) (σ τ : V → A) (o : OverlapType S) :
    Decidable (OverlapEvent row σ τ o) := inferInstanceAs (Decidable (∀ s ∈ o.1.val, _))

omit [Fintype V] [Fintype I] [Fintype A] [DecidableEq V] [DecidableEq A] in
lemma inverse_overlap_le (row : (V → A) → S → I) (σ τ : V → A)
    (q : S → ℝ) (hq : ∀ s, 0 < q s) :
    (∏ s ∈ shared row σ τ, q s)⁻¹ - 1 ≤
      ∑ o : OverlapType S, if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
  classical
  have hn (o : OverlapType S) :
      0 ≤ if OverlapEvent row σ τ o then (∏ s ∈ o.1.val, q s)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (Finset.prod_nonneg fun s _ => (hq s).le)
    · norm_num
  by_cases he : (shared row σ τ).Nonempty
  · let f (s : S) : S := if hs : ∃ r, row τ s = row σ r then Classical.choose hs else s
    let o : OverlapType S := (⟨shared row σ τ, he⟩, f)
    have ho : OverlapEvent row σ τ o := by
      intro s hs
      have hh : ∃ r, row τ s = row σ r := (Finset.mem_filter.mp hs).2
      exact by simpa [o,f,hh] using Classical.choose_spec hh
    have hsingle := Finset.single_le_sum (fun o _ => hn o) (Finset.mem_univ o)
    simp only [ho, ↓reduceIte] at hsingle
    exact (sub_le_self _ zero_le_one).trans hsingle
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.prod_empty, inv_one, sub_self]
    exact Finset.sum_nonneg fun o _ => hn o

omit [Fintype I] in
/-- Once one admissible second assignment is fixed, every other realization of
an overlap type agrees with it on the union of the selected row supports. This
is a counting fact, not an independence claim about different coordinate fields. -/
lemma overlap_assignment_count (row : (V → A) → S → I) (support : S → Finset V)
    (read : ∀ σ τ s, row σ s = row τ s → ∀ v ∈ support s, σ v = τ v)
    (C : Finset (V → A)) (σ : V → A) (o : OverlapType S) :
    (∑ τ ∈ C, if OverlapEvent row σ τ o then (1 : ℝ) else 0) ≤
      (Fintype.card A : ℝ) ^ (Fintype.card V - (o.1.val.biUnion support).card) := by
  classical
  by_cases he : ∃ τ ∈ C, OverlapEvent row σ τ o
  · obtain ⟨τ₀,hτ₀,he₀⟩ := he
    rw [← TableModel.sum_coincidence τ₀ (o.1.val.biUnion support)]
    calc
      _ ≤ ∑ τ ∈ C, if ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro τ _
        by_cases hh : OverlapEvent row σ τ o
        · have hread : ∀ v ∈ o.1.val.biUnion support, τ v = τ₀ v := by
            intro v hv
            obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hv
            exact read τ τ₀ s ((hh s hs).trans (he₀ s hs).symm) v hv
          rw [ite_eq_left hh, ite_eq_left hread]
        · simp only [hh, ↓reduceIte]
          split_ifs <;> norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun _ _ _ => by split_ifs <;> norm_num)
  · have hz : ∀ τ ∈ C, ¬OverlapEvent row σ τ o := by simpa using he
    simp only [Finset.sum_eq_zero (fun τ hτ => ite_eq_right (hz τ hτ))]
    positivity

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Normalization
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

@[ext] lemma ext {μ ν : FiniteLaw α} (h : μ.mass = ν.mass) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Normalization of nonnegative counts. Positivity is proved before this
construction is used to form the uniform present-star law. -/
def normalize (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hz : 0 < ∑ a, f a) : FiniteLaw α where
  mass a := f a / ∑ a, f a
  nonneg a := div_nonneg (hf a) hz.le
  sum_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hz)

lemma abs_sum_sub_const (f : α → ℝ) (c : ℝ) :
    |(∑ a, f a) - Fintype.card α * c| ≤ ∑ a, |f a - c| := by
  simpa [Finset.sum_sub_distrib] using Finset.abs_sum_le_sum_abs (fun a => f a - c) Finset.univ

/-- The exact deterministic normalization estimate
for branch fibers and for ordered-distinct leaf fibers. -/
theorem normalize_uniform_bound [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hz : 0 < ∑ a, f a) (c : ℝ) :
    (normalize f hf hz).totalVariation uniform ≤ (∑ a, |f a - c|) / ∑ a, f a := by
  let Z : ℝ := ∑ a, f a
  let n : ℝ := Fintype.card α
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := α)
  have hZ : 0 < Z := hz
  have hpoint (a : α) : |f a / Z - 1 / n| ≤ |f a - c| / Z + |c / Z - 1 / n| := by
    calc
      _ = |(f a - c) / Z + (c / Z - 1 / n)| := by congr 1; ring
      _ ≤ |(f a - c) / Z| + |c / Z - 1 / n| := abs_add_le _ _
      _ = _ := by rw [abs_div,abs_of_pos hZ]
  have hc : n * |c / Z - 1 / n| = |Z - n * c| / Z := by
    have he : n * (c / Z - 1 / n) = -(Z - n * c) / Z := by field_simp; ring
    calc
      _ = |n * (c / Z - 1 / n)| := by rw [abs_mul,abs_of_pos hn]
      _ = _ := by rw [he,abs_div,abs_of_pos hZ,abs_neg]
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpoint a)
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change (∑ a, |f a / Z - 1 / n|) ≤ (∑ a, |f a - c|) / Z + n * |c / Z - 1 / n| at hs
  rw [hc] at hs
  have he := (div_le_div_of_nonneg_right (abs_sum_sub_const f c) hZ.le)
  change |Z - n * c| / Z ≤ (∑ a, |f a - c|) / Z at he
  unfold totalVariation normalize uniform
  change (∑ a, |f a / Z - 1 / n|) / 2 ≤ _
  linarith

lemma totalVariation_triangle (μ ν κ : FiniteLaw α) :
    μ.totalVariation κ ≤ μ.totalVariation ν + ν.totalVariation κ := by
  unfold totalVariation
  rw [← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _

lemma totalVariation_map_le (μ ν : FiniteLaw α) (f : α → β) :
    (μ.map f).totalVariation (ν.map f) ≤ μ.totalVariation ν := by
  classical
  unfold totalVariation map
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b, ∑ a, |(if f a = b then μ.mass a else 0) - (if f a = b then ν.mass a else 0)| := by
      exact Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp

lemma map_map {γ : Type*} [Fintype γ] (μ : FiniteLaw α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  classical
  apply FiniteLaw.ext
  funext c
  unfold map
  simp only
  have hi (b : β) : (if g b = c then ∑ a, if f a = b then μ.mass a else 0 else 0) =
      ∑ a, if g b = c then (if f a = b then μ.mass a else 0) else 0 := by
    by_cases h : g b = c <;> simp [h]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hj (b : β) : (if g b = c then (if f a = b then μ.mass a else 0) else 0) =
      (if f a = b then (if g (f a) = c then μ.mass a else 0) else 0) := by
    by_cases h : f a = b
    · subst b; simp
    · simp [h]
  simp_rw [hj]
  simp

lemma expect_abs_sub_le_relative (μ : FiniteLaw α) (f : α → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hm : 0 ≤ μ.expect f) (hv : μ.variance f ≤ r * μ.expect f ^ 2) :
    μ.expect (fun a => |f a - μ.expect f|) ≤ Real.sqrt r * μ.expect f := by
  calc
    _ ≤ Real.sqrt (μ.variance f) := μ.expect_abs_sub_le f
    _ ≤ Real.sqrt (r * μ.expect f ^ 2) := Real.sqrt_le_sqrt hv
    _ = _ := by rw [Real.sqrt_mul hr,Real.sqrt_sq hm]

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarModel
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B A : Type*} [DecidableEq F]

/-- Actual amalgamated fields: one copy in U, one copy per branch outside U. -/
abbrev Var (U : Finset F) := U ⊕ (B × {f : F // f ∉ U})

/-- Actual amalgamated row positions; all positions still refer to the original
arrays, not to newly independent copies of an array. -/
abbrev Pos (support : R → Finset F) (U : Finset F) :=
  {r : R // support r ⊆ U} ⊕ (B × {r : R // ¬support r ⊆ U})

def coord (U : Finset F) (j : B) (f : F) : Var (B := B) U :=
  if h : f ∈ U then Sum.inl ⟨f,h⟩ else Sum.inr (j,⟨f,h⟩)

def field (U : Finset F) : Var (B := B) U → F
  | .inl f => f.val
  | .inr jf => jf.2.val

@[simp] lemma field_coord (U : Finset F) (j : B) (f : F) : field U (coord U j f) = f := by
  unfold coord
  split_ifs <;> rfl

lemma coord_injective (U : Finset F) (j : B) : Function.Injective (coord U j) := by
  intro f g h
  simpa using congrArg (field U) h

@[simp] lemma coord_in (U : Finset F) (j : B) (f : U) :
    coord U j f.val = Sum.inl f := by simp [coord, f.property]

@[simp] lemma coord_out (U : Finset F) (j : B) (f : {f : F // f ∉ U}) :
    coord U j f.val = Sum.inr (j,f) := by simp [coord, f.property]

def array (support : R → Finset F) (U : Finset F) : Pos (B := B) support U → R
  | .inl r => r.val
  | .inr jr => jr.2.val

def branch [Nonempty B] (support : R → Finset F) (U : Finset F) : Pos (B := B) support U → B
  | .inl _ => Classical.choice inferInstance
  | .inr jr => jr.1

def row [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (s : Pos (B := B) support U) : TableModel.Entry (A := A) support :=
  ⟨array support U s, fun f => σ (coord U (branch support U s) f.val)⟩

def rowSupport [Nonempty B] [DecidableEq B] (support : R → Finset F) (U : Finset F)
    (s : Pos (B := B) support U) : Finset (Var (B := B) U) :=
  (support (array support U s)).image (coord U (branch support U s))

lemma read_row [Nonempty B] [DecidableEq B] (support : R → Finset F) (U : Finset F)
    (σ τ : Var (B := B) U → A) (s : Pos (B := B) support U)
    (h : row support U σ s = row support U τ s) :
    ∀ v ∈ rowSupport support U s, σ v = τ v := by
  intro v hv
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
  have he : (fun f : support (array support U s) => σ (coord U (branch support U s) f.val)) =
      (fun f : support (array support U s) => τ (coord U (branch support U s) f.val)) := by
    exact eq_of_heq (Sigma.mk.inj h).2
  exact congrFun he ⟨f,hf⟩

/-- The only injectivity imposed is within one field across branches. -/
def InjectiveFields (U : Finset F) (σ : Var (B := B) U → A) : Prop :=
  ∀ f : {f : F // f ∉ U}, Function.Injective (fun j => σ (Sum.inr (j,f)))

instance [Fintype F] [Fintype B] [DecidableEq B] [DecidableEq A]
    (U : Finset F) (σ : Var (B := B) U → A) : Decidable (InjectiveFields U σ) :=
  inferInstanceAs (Decidable (∀ field : {f : F // f ∉ U}, ∀ branch other,
    σ (Sum.inr (branch, field)) = σ (Sum.inr (other, field)) → branch = other))

lemma row_injective [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (hσ : InjectiveFields U σ) :
    Function.Injective (row support U σ) := by
  intro s t he
  have ha : array support U s = array support U t := congrArg Sigma.fst he
  cases s with
  | inl r =>
    cases t with
    | inl q => exact congrArg Sum.inl (Subtype.ext ha)
    | inr jq => exact False.elim (jq.2.property ((show r.val = jq.2.val from ha) ▸ r.property))
  | inr jr =>
    cases t with
    | inl q => exact False.elim (jr.2.property ((show q.val = jr.2.val from ha.symm) ▸ q.property))
    | inr kq =>
      obtain ⟨j,r⟩ := jr
      obtain ⟨k,q⟩ := kq
      have hrq : r = q := Subtype.ext ha
      subst q
      have hf : ∃ f ∈ support r.val, f ∉ U := by simpa [Finset.subset_iff] using r.property
      obtain ⟨f,hf,hfu⟩ := hf
      have he' : (fun f : support r.val => σ (coord U j f.val)) =
          (fun f : support r.val => σ (coord U k f.val)) := eq_of_heq (Sigma.mk.inj he).2
      have hk := congrFun he' ⟨f,hf⟩
      have hjk : j = k := hσ ⟨f,hfu⟩ (by simpa [coord,hfu] using hk)
      subst k
      rfl

/-- Every actual branch is a master match exactly when every amalgamated row
trial is present. This identity permits the later coupling on actual matches. -/
lemma present_iff [Nonempty B] (support : R → Finset F) (U : Finset F)
    (σ : Var (B := B) U → A) (w : TableModel.Entry (A := A) support → Bool) :
    BernoulliCandidates.Present (row support U) w σ ↔
      ∀ j : B, TableModel.IsMatch support w (fun f => σ (coord U j f)) := by
  constructor
  · intro h j r
    by_cases hr : support r ⊆ U
    · have he : row support U σ (Sum.inl ⟨r,hr⟩) =
          TableModel.row support (fun f => σ (coord U j f)) r := by
        dsimp [row,TableModel.row,array,branch]
        congr 1
        funext f
        simp [coord,hr f.property]
      rw [← he]
      exact h _
    · exact h (Sum.inr (j,⟨r,hr⟩))
  · intro h s
    exact h (branch support U s) (array support U s)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarModelFurther
section
namespace OAI

section
section
noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction

namespace StarModel
variable {F B A : Type*}

lemma fieldwise_iff (U : Finset F) (σ : Var (B := B) U → A) :
    PinnedAssignments.Fieldwise (field U) σ ↔ InjectiveFields U σ := by
  constructor
  · intro h f j k he
    have hh := h (.inr (j,f)) (.inr (k,f)) rfl he
    exact congrArg (fun v : B × {f : F // f ∉ U} => v.1) (Sum.inr.inj hh)
  · intro h v w ht he
    cases v with
    | inl f =>
      cases w with
      | inl g => exact congrArg Sum.inl (Subtype.ext ht)
      | inr kg => exact False.elim (kg.2.property ((show f.val = kg.2.val from ht) ▸ f.property))
    | inr jf =>
      cases w with
      | inl g => exact False.elim (jf.2.property ((show g.val = jf.2.val from ht.symm) ▸ g.property))
      | inr kg =>
        obtain ⟨j,f⟩ := jf
        obtain ⟨k,g⟩ := kg
        have hfg : f = g := Subtype.ext ht
        subst g
        exact congrArg (fun j => Sum.inr (j,f)) (h f he)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarIncidence
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R B : Type*} [DecidableEq F] [DecidableEq B]

def center (U : Finset F) (W : Finset (Var (B := B) U)) : Finset F :=
  W.toLeft.image Subtype.val

def wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) : Finset F :=
  (W.toRight.filter (fun jf => jf.1 = j)).image (fun jf => jf.2.val)

omit [DecidableEq B] in
lemma center_subset (U : Finset F) (W : Finset (Var (B := B) U)) : center U W ⊆ U := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hf
  exact v.property

lemma wing_disjoint (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) :
    Disjoint U (wing U W j) := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨⟨k,g⟩,_,hgf⟩ := Finset.mem_image.mp hg
  exact g.property (hgf ▸ hf)

omit [DecidableEq B] in
lemma mem_center (U : Finset F) (W : Finset (Var (B := B) U)) (f : U) :
    f.val ∈ center U W ↔ Sum.inl f ∈ W := by
  simp only [center, Finset.mem_image,Finset.mem_toLeft]
  constructor
  · rintro ⟨g,hg,he⟩
    simpa only [Subtype.ext he] using hg
  · exact fun h => ⟨f,h,rfl⟩

lemma mem_wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) (f : {f : F // f ∉ U}) :
    f.val ∈ wing U W j ↔ Sum.inr (j,f) ∈ W := by
  simp only [wing,Finset.mem_image,Finset.mem_filter,Finset.mem_toRight]
  constructor
  · rintro ⟨⟨k,g⟩,⟨hg,hkj⟩,hgf⟩
    dsimp only at hkj hgf
    subst k
    simpa only [Subtype.ext hgf] using hg
  · exact fun h => ⟨(j,f),⟨h,rfl⟩,rfl⟩

lemma coord_mem (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) (f : F) :
    coord U j f ∈ W ↔ f ∈ center U W ∪ wing U W j := by
  by_cases hf : f ∈ U
  · have hn : f ∉ wing U W j := fun h => Finset.disjoint_left.mp (wing_disjoint U W j) hf h
    simp only [coord,hf,↓reduceDIte,Finset.mem_union,hn,or_false]
    exact (mem_center U W ⟨f,hf⟩).symm
  · have hn : f ∉ center U W := fun h => hf (center_subset U W h)
    simp only [coord,hf,↓reduceDIte,Finset.mem_union,hn,false_or]
    exact (mem_wing U W j ⟨f,hf⟩).symm

omit [DecidableEq B] in
lemma card_center (U : Finset F) (W : Finset (Var (B := B) U)) :
    (center U W).card = W.toLeft.card := Finset.card_image_of_injective _ Subtype.val_injective

lemma card_wing (U : Finset F) (W : Finset (Var (B := B) U)) (j : B) :
    (wing U W j).card = (W.toRight.filter fun jf => jf.1 = j).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  apply Prod.ext
  · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  · exact Subtype.ext he

lemma card_decomposition [Fintype B] (U : Finset F) (W : Finset (Var (B := B) U)) :
    W.card = (center U W).card + ∑ j, (wing U W j).card := by
  rw [card_center]
  simp_rw [card_wing]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_univ,Finset.filter_true]
  exact Finset.card_toLeft_add_card_toRight.symm

variable [Nonempty B]

lemma support_subset (support : R → Finset F) (U : Finset F)
    (W : Finset (Var (B := B) U)) (s : Pos (B := B) support U) :
    rowSupport support U s ⊆ W ↔
      support (array support U s) ⊆ center U W ∪ wing U W (branch support U s) := by
  rw [rowSupport,Finset.image_subset_iff]
  simp only [coord_mem]
  rfl

lemma center_support_subset (support : R → Finset F) (U : Finset F)
    (W : Finset (Var (B := B) U)) (r : {r : R // support r ⊆ U}) :
    rowSupport support U (Sum.inl r) ⊆ W ↔ support r.val ⊆ center U W := by
  rw [support_subset]
  constructor
  · intro h f hf
    rcases Finset.mem_union.mp (h hf) with hh | hh
    · exact hh
    · exact False.elim (Finset.disjoint_left.mp (wing_disjoint U W _) (r.property hf) hh)
  · exact fun h => h.trans Finset.subset_union_left

/-- A finite sum over an explicitly selected subtype, allowing the row array
cost to be expressed without introducing independent branch arrays. -/
lemma sum_subtype_ite {T : Type*} [Fintype T] (p : T → Prop) [DecidablePred p]
    (f : T → ℤ) : (∑ x : {x : T // p x}, f x.val) = ∑ x, if p x then f x else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by intro x; simp) f,
    Finset.sum_filter]

variable [Fintype F] [Fintype R] [Fintype B]

lemma saturated_cost (P : SparsePattern.Pattern F R) (U : Finset F)
    (W : Finset (Var (B := B) U)) :
    (∑ s : Pos (B := B) P.support U,
      if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0) =
      (∑ r, if P.support r ⊆ center U W then P.cost r else 0) +
      ∑ j, P.branchCost U (center U W) (wing U W j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · simp_rw [center_support_subset]
    change (∑ r : {r : R // P.support r ⊆ U}, if P.support r.val ⊆ center U W then P.cost r.val else 0) = _
    rw [sum_subtype_ite (fun r => P.support r ⊆ U)
      (fun r => if P.support r ⊆ center U W then P.cost r else 0)]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : P.support r ⊆ center U W
    · simp [h,h.trans (center_subset U W)]
    · simp [h]
  · apply Finset.sum_congr rfl
    intro j _
    simp_rw [support_subset]
    change (∑ r : {r : R // ¬P.support r ⊆ U},
      if P.support r.val ⊆ center U W ∪ wing U W j then P.cost r.val else 0) = _
    rw [sum_subtype_ite (fun r => ¬P.support r ⊆ U)
      (fun r => if P.support r ⊆ center U W ∪ wing U W j then P.cost r else 0)]
    unfold SparsePattern.Pattern.branchCost
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : P.support r ⊆ U <;>
      by_cases h' : P.support r ⊆ center U W ∪ wing U W j <;> simp [h,h']

lemma star_exponent_eq (P : SparsePattern.Pattern F R) (U : Finset F)
    (W : Finset (Var (B := B) U)) :
    P.starExponent U (center U W) (wing U W) = (W.card : ℤ) -
      ∑ s : Pos (B := B) P.support U,
        if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
  rw [saturated_cost,card_decomposition]
  simp only [Nat.cast_add,Nat.cast_sum,SparsePattern.Pattern.starExponent,
    SparsePattern.Pattern.exponent,Finset.sum_sub_distrib]
  ring

lemma selected_cost (P : SparsePattern.Pattern F R) (U : Finset F)
    (J : Finset (Pos (B := B) P.support U))
    (W : Finset (Var (B := B) U)) (hW : ∀ s ∈ J, rowSupport P.support U s ⊆ W) :
    (∑ s ∈ J, P.cost (array P.support U s)) ≤
      ∑ s : Pos (B := B) P.support U,
        if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
  calc
    _ = ∑ s ∈ J, if rowSupport P.support U s ⊆ W then P.cost (array P.support U s) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [hW s hs,↓reduceIte]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => by split_ifs; exact P.nonneg _; rfl)

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LeafMargin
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

omit [Fintype F] [Fintype B] [DecidableEq B] [Nonempty B] in
lemma coord_eq_inr (U : Finset F) {j k : B} {g : F} {f : {f : F // f ∉ U}}
    (h : coord U k g = Sum.inr (j,f)) : k = j ∧ g = f.val := by
  by_cases hg : g ∈ U
  · simp [coord,hg] at h
  · have hh : (k,(⟨g,hg⟩ : {f : F // f ∉ U})) = (j,f) := by
      exact Sum.inr.inj (by simpa only [coord,hg,↓reduceDIte] using h)
    exact ⟨congrArg Prod.fst hh,congrArg (fun q : B × {f : F // f ∉ U} => q.2.val) hh⟩

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma rowSupport_nonempty (support : R → Finset F) (U : Finset F)
    (hn : ∀ r, (support r).Nonempty) (s : Pos (B := B) support U) :
    (rowSupport support U s).Nonempty := (hn _).image _

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma selected_active (support : R → Finset F) (U : Finset F)
    (hsupp : ∀ r, 3 ≤ (support r).card)
    (J : Finset (Pos (B := B) support U)) (hJ : J.Nonempty) :
    let W := J.biUnion (rowSupport support U)
    center U W = ∅ →
      (∃ j, (wing U W j).Nonempty) ∧ ∀ j, (wing U W j).Nonempty → 3 ≤ (wing U W j).card := by
  dsimp only
  intro hctr
  have hW : ∀ s ∈ J, rowSupport support U s ⊆ J.biUnion (rowSupport support U) := by
    intro s hs
    exact Finset.subset_biUnion_of_mem (rowSupport support U) hs
  have hin (s : Pos (B := B) support U) (hs : s ∈ J) :
      support (array support U s) ⊆ wing U (J.biUnion (rowSupport support U)) (branch support U s) := by
    have hh := (support_subset support U _ s).mp (hW s hs)
    simpa only [hctr,Finset.empty_union] using hh
  constructor
  · obtain ⟨s,hs⟩ := hJ
    exact ⟨branch support U s,(Finset.card_pos.mp (by have := hsupp (array support U s); omega)).mono (hin s hs)⟩
  · intro j hj
    obtain ⟨f,hf⟩ := hj
    have hfu : f ∉ U := fun hfU => Finset.disjoint_left.mp (wing_disjoint U _ j) hfU hf
    have hm := (mem_wing U _ j ⟨f,hfu⟩).mp hf
    obtain ⟨s,hs,hv⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hv
    have hbj := (coord_eq_inr U he).1
    exact (hsupp _).trans (Finset.card_le_card (by simpa only [hbj] using hin s hs))

/-- The entire e-field, in all branches, is pinned in the leaf count. -/
def leafPins (U : Finset F) (e : F) : Finset (Var (B := B) U) :=
  Finset.univ.filter (fun v => field U v = e)

omit [DecidableEq B] [Nonempty B] in
@[simp] lemma mem_leafPins (U : Finset F) (e : F) (v : Var (B := B) U) :
    v ∈ leafPins U e ↔ field U v = e := by
  simp only [leafPins,Finset.mem_filter,Finset.mem_univ,true_and]

lemma card_inter_leaf (U : Finset F) (e : F) (he : e ∉ U)
    (W : Finset (Var (B := B) U)) :
    (W ∩ leafPins U e).card = (Finset.univ.filter (fun j => e ∈ wing U W j)).card := by
  let f : B → Var (B := B) U := fun j => Sum.inr (j,⟨e,he⟩)
  have hi : Function.Injective f := by
    intro j k hjk
    exact congrArg Prod.fst (Sum.inr.inj hjk)
  have hm : W ∩ leafPins U e = (Finset.univ.filter (fun j => e ∈ wing U W j)).image f := by
    ext v
    cases v with
    | inl g =>
      have hge : g.val ≠ e := fun h => he (h ▸ g.property)
      simp only [Finset.mem_inter,mem_leafPins,field,hge,and_false,Finset.mem_image]
      simp [f]
    | inr jg =>
      obtain ⟨j,g⟩ := jg
      simp only [Finset.mem_inter,mem_leafPins,Finset.mem_filter,Finset.mem_univ,true_and,field,
        Finset.mem_image]
      constructor
      · rintro ⟨hv,hge⟩
        have hg : g = (⟨e,he⟩ : {f : F // f ∉ U}) := Subtype.ext hge
        subst g
        exact ⟨j,(mem_wing U W j ⟨e,he⟩).mpr hv,rfl⟩
      · rintro ⟨k,hk,hkv⟩
        have hjg : (k,(⟨e,he⟩ : {f : F // f ∉ U})) = (j,g) := Sum.inr.inj hkv
        have hj : k = j := congrArg Prod.fst hjg
        have hg : (⟨e,he⟩ : {f : F // f ∉ U}) = g := congrArg Prod.snd hjg
        subst k
        subst g
        exact ⟨(mem_wing U W j ⟨e,he⟩).mp hk,rfl⟩
  rw [hm,Finset.card_image_of_injective _ hi]

lemma free_card_leaf (U : Finset F) (e : F) (he : e ∉ U)
    (W : Finset (Var (B := B) U)) :
    ((W \ leafPins U e).card : ℤ) = (W.card : ℤ) - ∑ j : B, if e ∈ wing U W j then (1 : ℤ) else 0 := by
  have hh := Finset.card_sdiff_add_card_inter W (leafPins U e)
  rw [card_inter_leaf U e he] at hh
  have hi : ((Finset.univ.filter (fun j : B => e ∈ wing U W j)).card : ℤ) =
      ∑ j : B, if e ∈ wing U W j then (1 : ℤ) else 0 := by simp
  have hh' : ((W \ leafPins U e).card : ℤ) +
      ((Finset.univ.filter (fun j : B => e ∈ wing U W j)).card : ℤ) = W.card := by exact_mod_cast hh
  rw [hi] at hh'
  omega

omit [DecidableEq R] in
/-- Exact critical excess for the shared unconditioned entries in a leaf count.
Every nonempty selected set is a genuine union of row supports. -/
theorem leaf_critical_gap (P : SparsePattern.Pattern F R) (U : Finset F) (e : F) (he : e ∉ U)
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    (supports : ∀ r, 3 ≤ (P.support r).card)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (J : Finset (Pos (B := B) P.support U)) (hJ : J.Nonempty) :
    1 ≤ (((J.biUnion (rowSupport P.support U)) \ leafPins U e).card : ℤ) -
      ∑ s ∈ J, P.cost (array P.support U s) := by
  let W := J.biUnion (rowSupport P.support U)
  have hl := P.leaf_margin (e := e) (center_subset U W) (wing_disjoint U W)
    budget supports gap (selected_active P.support U supports J hJ)
  rw [star_exponent_eq] at hl
  have hs := selected_cost P U J W (fun s hs => Finset.subset_biUnion_of_mem _ hs)
  have hc := free_card_leaf U e he W
  change 1 ≤ ((W \ leafPins U e).card : ℤ) - _
  omega

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ExtensionMargin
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

abbrev ExtPos (support : R → Finset F) (U : Finset F) (j₀ : B) :=
  {j : B // j ≠ j₀} × {r : R // ¬support r ⊆ U}

def extPos (support : R → Finset F) (U : Finset F) (j₀ : B)
    (s : ExtPos support U j₀) : Pos (B := B) support U := .inr (s.1.val,s.2)

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq F] [DecidableEq R]
  [DecidableEq B] [Nonempty B] in
lemma extPos_injective (support : R → Finset F) (U : Finset F) (j₀ : B) :
    Function.Injective (extPos support U j₀) := by
  intro s t h
  have hh := Sum.inr.inj h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun q : B × {r : R // ¬support r ⊆ U} => q.2) hh)

/-- All fields belonging to the specified branch are fixed in an extension. -/
def branchPins (U : Finset F) (j₀ : B) : Finset (Var (B := B) U) :=
  Finset.univ.image (coord U j₀)

omit [Fintype B] [Nonempty B] in
@[simp] lemma mem_branchPins_inl (U : Finset F) (j₀ : B) (f : U) :
    Sum.inl f ∈ branchPins U j₀ := by
  exact Finset.mem_image.mpr ⟨f.val,Finset.mem_univ _,coord_in U j₀ f⟩

omit [Fintype B] [Nonempty B] in
@[simp] lemma mem_branchPins_inr (U : Finset F) (j₀ j : B) (f : {f : F // f ∉ U}) :
    Sum.inr (j,f) ∈ branchPins U j₀ ↔ j = j₀ := by
  constructor
  · intro h
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp h
    exact (coord_eq_inr U hg).1.symm
  · intro h
    subst j
    exact Finset.mem_image.mpr ⟨f.val,Finset.mem_univ _,coord_out U j₀ f⟩

omit [Nonempty B] in
lemma extension_free_card (U : Finset F) (j₀ : B) (W : Finset (Var (B := B) U)) :
    (W \ branchPins U j₀).card = ∑ j : {j : B // j ≠ j₀}, (wing U W j.val).card := by
  let e : {j : B // j ≠ j₀} × {f : F // f ∉ U} → Var (B := B) U :=
    fun jf => .inr (jf.1.val,jf.2)
  have hi : Function.Injective e := by
    intro a b h
    have hh := Sum.inr.inj h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun q : B × {f : F // f ∉ U} => q.2) hh)
  let T : Finset ({j : B // j ≠ j₀} × {f : F // f ∉ U}) :=
    Finset.univ.filter (fun jf => e jf ∈ W)
  have he : W \ branchPins U j₀ = T.image e := by
    ext v
    cases v with
    | inl f => simp [T,e]
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      simp only [Finset.mem_sdiff,mem_branchPins_inr,Finset.mem_image]
      constructor
      · rintro ⟨hm,hj⟩
        exact ⟨(⟨j,hj⟩,f),by simpa [T,e] using hm,rfl⟩
      · rintro ⟨⟨k,g⟩,hkg,hh⟩
        have hx : (k.val,g) = (j,f) := Sum.inr.inj hh
        obtain rfl : k.val = j := congrArg Prod.fst hx
        obtain rfl : g = f := congrArg Prod.snd hx
        exact ⟨by simpa [T,e] using hkg,k.property⟩
  rw [he,Finset.card_image_of_injective _ hi]
  have hcard := Finset.sum_card_fiberwise_eq_card_filter (s := T)
    (t := (Finset.univ : Finset {j : B // j ≠ j₀})) (g := Prod.fst)
  simp only [Finset.mem_univ,Finset.filter_true] at hcard
  rw [← hcard]
  apply Finset.sum_congr rfl
  intro j _
  let g : {f : F // f ∉ U} → {j : B // j ≠ j₀} × {f : F // f ∉ U} := fun f => (j,f)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.snd h
  have hf : T.filter (fun q => q.1 = j) = (Finset.univ.filter (fun f => f.val ∈ wing U W j.val)).image g := by
    ext q
    obtain ⟨k,f⟩ := q
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,T,e]
    simp only [g,Prod.mk.injEq]
    constructor
    · rintro ⟨hm,hkj⟩
      subst k
      exact ⟨f,(mem_wing U W j.val f).mpr hm,rfl,rfl⟩
    · rintro ⟨f',hm,rfl,rfl⟩
      exact ⟨(mem_wing U W j.val f').mp hm,rfl⟩
  rw [hf,Finset.card_image_of_injective _ hg]
  have hj : wing U W j.val = (Finset.univ.filter (fun f : {f : F // f ∉ U} => f.val ∈ wing U W j.val)).image Subtype.val := by
    ext f
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hf
      exact ⟨⟨f,fun h => Finset.disjoint_left.mp (wing_disjoint U W j.val) h hf⟩,hf,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact hg
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Finset.card hj.symm)

omit [Fintype F] [Fintype R] [Fintype B] [DecidableEq R] in
lemma extension_active (support : R → Finset F) (U : Finset F) (j₀ : B)
    (J : Finset (ExtPos support U j₀)) (hJ : J.Nonempty) :
    ∃ j : {j : B // j ≠ j₀}, (wing U (J.biUnion (fun s => rowSupport support U (extPos support U j₀ s))) j.val).Nonempty := by
  obtain ⟨⟨j,r⟩,hjr⟩ := hJ
  have hr : ∃ f ∈ support r.val, f ∉ U := by simpa [Finset.subset_iff] using r.property
  obtain ⟨f,hf,hfu⟩ := hr
  refine ⟨j,f,(mem_wing U _ j.val ⟨f,hfu⟩).mpr ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(j,r),hjr,?_⟩
  exact Finset.mem_image.mpr ⟨f,hf,coord_out U j.val ⟨f,hfu⟩⟩

omit [DecidableEq R] in
lemma extension_selected_cost (P : SparsePattern.Pattern F R) (U : Finset F) (j₀ : B)
    (J : Finset (ExtPos P.support U j₀)) :
    let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
    (∑ s ∈ J, P.cost s.2.val) ≤ ∑ j : {j : B // j ≠ j₀}, P.branchCost U U (wing U W j.val) := by
  dsimp only
  let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
  have hh : ∀ s ∈ J, P.support s.2.val ⊆ U ∪ wing U W s.1.val := by
    intro s hs
    have he := (support_subset P.support U W (extPos P.support U j₀ s)).mp
      (show rowSupport P.support U (extPos P.support U j₀ s) ⊆ W from Finset.subset_biUnion_of_mem (fun t : ExtPos P.support U j₀ => rowSupport P.support U (extPos P.support U j₀ t)) hs)
    exact he.trans (Finset.union_subset_union_left (center_subset U W))
  calc
    _ = ∑ s ∈ J, if P.support s.2.val ⊆ U ∪ wing U W s.1.val then P.cost s.2.val else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [ite_eq_left (hh s hs)]
    _ ≤ ∑ s : ExtPos P.support U j₀, if P.support s.2.val ⊆ U ∪ wing U W s.1.val then P.cost s.2.val else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro s _ _; split_ifs; exact P.nonneg _; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_subtype_ite (fun r => ¬P.support r ⊆ U)
        (fun r => if P.support r ⊆ U ∪ wing U W j.val then P.cost r else 0)]
      change _ = P.branchCost U U (wing U W j.val)
      unfold SparsePattern.Pattern.branchCost
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : P.support r ⊆ U <;> by_cases h' : P.support r ⊆ U ∪ wing U W j.val <;> simp [h,h']

omit [DecidableEq R] in
lemma extension_critical_gap (P : SparsePattern.Pattern F R) (U : Finset F) (j₀ : B)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (J : Finset (ExtPos P.support U j₀)) (hJ : J.Nonempty) :
    1 ≤ (((J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))) \ branchPins U j₀).card : ℤ) -
      ∑ s ∈ J, P.cost s.2.val := by
  let W := J.biUnion (fun s => rowSupport P.support U (extPos P.support U j₀ s))
  have hm := P.extension_margin (fun j : {j : B // j ≠ j₀} => wing_disjoint U W j.val)
    (extension_active P.support U j₀ J hJ) gap
  have hs := extension_selected_cost P U j₀ J
  rw [extension_free_card]
  push_cast
  simp only [Finset.sum_sub_distrib] at hm
  change 1 ≤ (∑ x : {j : B // j ≠ j₀}, ((wing U W x.val).card : ℤ)) - ∑ s ∈ J, P.cost s.2.val
  change (∑ s ∈ J, P.cost s.2.val) ≤ ∑ j : {j : B // j ≠ j₀}, P.branchCost U U (wing U W j.val) at hs
  omega

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiberLaw
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

lemma uniform_map_mass [Nonempty α] (f : α → β) (b : β) :
    ((uniform : FiniteLaw α).map f).mass b = (Fintype.card {a // f a = b} : ℝ) / Fintype.card α := by
  classical
  unfold map uniform
  simp only
  have hi (a : α) : (if f a = b then 1 / (Fintype.card α : ℝ) else 0) =
      (if f a = b then (1 : ℝ) else 0) / Fintype.card α := by split_ifs <;> simp
  simp_rw [hi]
  rw [← Finset.sum_div]
  congr 1
  simp [Fintype.card_subtype]

lemma card_fibers (f : α → β) : ∑ b, Fintype.card {a // f a = b} = Fintype.card α := by
  classical
  simpa only [Fintype.card_sigma] using
    (Fintype.card_congr (Equiv.sigmaFiberEquiv f))

lemma uniform_map_eq_normalize [Nonempty α] (f : α → β) :
    (uniform : FiniteLaw α).map f =
      normalize (fun b => (Fintype.card {a // f a = b} : ℝ)) (fun _ => Nat.cast_nonneg _)
        (by rw [← Nat.cast_sum,card_fibers]; exact_mod_cast Fintype.card_pos (α := α)) := by
  apply ext
  funext b
  simp only [uniform_map_mass,normalize,← Nat.cast_sum,card_fibers]

lemma uniform_map_bound [Nonempty α] [Nonempty β] (f : α → β) (c : ℝ) :
    ((uniform : FiniteLaw α).map f).totalVariation uniform ≤
      (∑ b, |(Fintype.card {a // f a = b} : ℝ) - c|) / Fintype.card α := by
  rw [uniform_map_eq_normalize]
  simpa only [← Nat.cast_sum,card_fibers] using
    normalize_uniform_bound (fun b => (Fintype.card {a // f a = b} : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by rw [← Nat.cast_sum,card_fibers]; exact_mod_cast Fintype.card_pos (α := α)) c

/-- The uniform law on a subset, included in the ambient finite set, differs
from the ambient uniform law by exactly the proportion excluded. -/
lemma uniform_subtype_tv [Nonempty α] (P : α → Prop) [DecidablePred P] [Nonempty {a // P a}] :
    ((uniform : FiniteLaw {a // P a}).map Subtype.val).totalVariation (uniform : FiniteLaw α) =
      1 - (Fintype.card {a // P a} : ℝ) / Fintype.card α := by
  classical
  let m : ℝ := Fintype.card {a // P a}
  let n : ℝ := Fintype.card α
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hmn : m ≤ n := by dsimp [m,n]; exact_mod_cast Fintype.card_subtype_le P
  have hrec : 1 / n ≤ 1 / m := one_div_le_one_div_of_le hm hmn
  have hmass (a : α) : ((uniform : FiniteLaw {a // P a}).map Subtype.val).mass a =
      if P a then 1 / m else 0 := by
    unfold map uniform
    dsimp only
    by_cases ha : P a
    · rw [Finset.sum_eq_single ⟨a,ha⟩]
      · simp [ha,m]
      · intro b _ hb; simp [show b.val ≠ a by intro hh; exact hb (Subtype.ext hh)]
      · simp
    · simp [ha,show ∀ b : {a // P a}, b.val ≠ a by intro b h; exact ha (h ▸ b.property)]
  unfold totalVariation
  simp_rw [hmass]
  change (∑ a, |(if P a then 1 / m else 0) - 1 / n|) / 2 = _
  have hi (a : α) : |(if P a then 1 / m else 0) - 1 / n| =
      (if P a then 1 / m - 2 / n else 0) + 1 / n := by
    split_ifs
    · rw [abs_of_nonneg (sub_nonneg.mpr hrec)]; ring
    · rw [zero_sub,abs_neg,abs_of_pos (one_div_pos.mpr hn)]; ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  have hs : (∑ a : α, if P a then 1 / m - 2 / n else 0) = m * (1 / m - 2 / n) := by
    simp [← Finset.sum_filter,Fintype.card_subtype,m]
    ring
  rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (m * (1 / m - 2 / n) + n * (1 / n)) / 2 = 1 - m / n
  field_simp
  ring

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Distinct
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

omit [DecidableEq α] in
lemma map_uniform_equiv [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniform : FiniteLaw α).map e = (uniform : FiniteLaw β) := by
  classical
  apply ext
  funext b
  unfold map uniform
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    simp [show e a ≠ b by intro h; exact ha (e.injective (h.trans (e.apply_symm_apply b).symm))]
  · simp

def embeddingSubtypeEquiv : (α ↪ β) ≃ {f : α → β // Function.Injective f} where
  toFun f := ⟨f,f.injective⟩
  invFun f := ⟨f.val,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma distinct_tv [Nonempty β] [Nonempty (α ↪ β)] :
    ((uniform : FiniteLaw (α ↪ β)).map (fun f : α ↪ β => (f : α → β))).totalVariation
      (uniform : FiniteLaw (α → β)) =
      1 - ((Fintype.card β).descFactorial (Fintype.card α) : ℝ) /
        (Fintype.card β : ℝ) ^ Fintype.card α := by
  classical
  let e : (α ↪ β) ≃ {f : α → β // Function.Injective f} := embeddingSubtypeEquiv
  let : Nonempty {f : α → β // Function.Injective f} :=
    ⟨e (Classical.choice inferInstance)⟩
  have hh : (uniform : FiniteLaw (α ↪ β)).map (fun f : α ↪ β => (f : α → β)) =
      (uniform : FiniteLaw {f : α → β // Function.Injective f}).map Subtype.val := by
    rw [← map_uniform_equiv e,map_map]
    rfl
  rw [hh,uniform_subtype_tv]
  have hc : Fintype.card {f : α → β // Function.Injective f} =
      (Fintype.card β).descFactorial (Fintype.card α) :=
    (Fintype.card_congr e).symm.trans Fintype.card_embedding_eq
  simp only [hc,Fintype.card_fun,Nat.cast_pow]

/-- Distinct sampling and iid sampling have vanishing TV distance at each fixed
number of leaves. This uses the exact falling-factorial ratio. -/
theorem distinct_error_tendsto (t : ℕ) :
    Tendsto (fun N : ℕ => 1 - ((N.descFactorial t : ℕ) : ℝ) / (N : ℝ) ^ t) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi (i : ℕ) : Tendsto (fun N : ℕ => 1 - (i : ℝ) / N) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hinv.const_mul (i : ℝ))
    simpa [div_eq_mul_inv] using h
  have hp : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range t, (1 - (i : ℝ) / N)) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range t) (fun i _ => hi i)
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hp
  apply (show Tendsto (fun N : ℕ => 1 - ∏ i ∈ Finset.range t, (1 - (i : ℝ) / N)) atTop (𝓝 0) by simpa using hh).congr'
  filter_upwards [eventually_ge_atTop (max t 1)] with N hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  congr 1
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  symm
  have he (i : ℕ) (hi : i ∈ Finset.range t) : ((N - i : ℕ) : ℝ) / N = 1 - (i : ℝ) / N := by
    have hni : i ≤ N := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub hni,sub_div,div_self (ne_of_gt hn)]
  calc
    _ = ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) / N := by
      rw [Finset.prod_div_distrib]
      simp
    _ = _ := Finset.prod_congr rfl he

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Conditioning
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {I : Type*} [DecidableEq I]

def joinTables (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : I → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm (a,b)

@[simp] lemma joinTables_in (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : S) : joinTables S a b i.val = a i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

@[simp] lemma joinTables_out (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool)
    (i : {i : I // i ∉ S}) : joinTables S a b i.val = b i := by
  simp [joinTables,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

variable [Fintype I]

lemma bernoulliProduct_mass_join (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
    (bernoulliProduct p hp).mass (joinTables S a b) =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).mass a *
      (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).mass b := by
  change (∏ i, if joinTables S a b i then p i else 1 - p i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [joinTables_in,joinTables_out,bernoulliProduct]
  congr 1
  apply Finset.prod_congr (by ext; simp)
  intros
  rfl

lemma bernoulliProduct_expect_split (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ) :
    (bernoulliProduct p hp).expect f =
      (bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)).expect (fun a =>
        (bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)).expect
          (fun b => f (joinTables S a b))) := by
  unfold expect
  rw [← (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm.sum_comp
    (fun w => (bernoulliProduct p hp).mass w * f w),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (bernoulliProduct p hp).mass (joinTables S a b) * f (joinTables S a b) = _
  rw [bernoulliProduct_mass_join]
  ring

/-- Exact independence of an arbitrary outside-trial statistic from the event
that every trial in S is present. -/
theorem bernoulliProduct_event_mul (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset I) (f : (I → Bool) → ℝ)
    (depends : ∀ w z, (∀ i, i ∉ S → w i = z i) → f w = f z) :
    (bernoulliProduct p hp).expect (fun w => if ∀ i ∈ S, w i = true then f w else 0) =
      (∏ i ∈ S, p i) * (bernoulliProduct p hp).expect f := by
  let μ₁ := bernoulliProduct (fun i : S => p i.val) (fun i => hp i.val)
  let μ₂ := bernoulliProduct (fun i : {i : I // i ∉ S} => p i.val) (fun i => hp i.val)
  let g (b : {i : I // i ∉ S} → Bool) := f (joinTables S (fun _ => true) b)
  have hf (a : S → Bool) (b : {i : I // i ∉ S} → Bool) : f (joinTables S a b) = g b := by
    apply depends
    intro i hi
    exact (joinTables_out S a b ⟨i,hi⟩).trans (joinTables_out S (fun _ => true) b ⟨i,hi⟩).symm
  have he (a : S → Bool) (b : {i : I // i ∉ S} → Bool) :
      (∀ i ∈ S, joinTables S a b i = true) ↔ ∀ i, a i = true := by
    constructor
    · intro h i
      simpa only [joinTables_in] using h i.val i.property
    · intro h i hi
      exact (joinTables_in S a b ⟨i,hi⟩).trans (h ⟨i,hi⟩)
  have hmean : (bernoulliProduct p hp).expect f = μ₂.expect g := by
    rw [bernoulliProduct_expect_split p hp S]
    simp only [hf]
    exact μ₁.expect_const _
  have hprob : μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) = ∏ i ∈ S, p i := by
    have h := bernoulliProduct_all p hp S
    rw [bernoulliProduct_expect_split p hp S] at h
    simp only [he] at h
    simp only [expect_const] at h
    exact h
  rw [bernoulliProduct_expect_split p hp S,hmean]
  simp only [hf,he]
  have hs : ∀ a : S → Bool,
      μ₂.expect (fun b => if ∀ i, a i = true then g b else 0) =
      (if ∀ i, a i = true then (1 : ℝ) else 0) * μ₂.expect g := by
    intro a
    split_ifs <;> simp [expect_const]
  change μ₁.expect (fun a => μ₂.expect (fun b => if ∀ i, a i = true then g b else 0)) = _
  simp_rw [hs]
  calc
    _ = μ₁.expect (fun a => μ₂.expect g * (if ∀ i, a i = true then (1 : ℝ) else 0)) := by
      congr 1; funext a; ring
    _ = μ₂.expect g * μ₁.expect (fun a => if ∀ i, a i = true then (1 : ℝ) else 0) := μ₁.expect_mul _ _
    _ = _ := by rw [hprob]; ring

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryList
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma bypass_formPerm_head (a : D) (xs : List D) (hn : (a::xs).Nodup) :
    bypass (a::xs).formPerm a = xs.formPerm := by
  cases xs with
  | nil => simp [bypass]; rfl
  | cons b xs =>
    rw [bypass,List.formPerm_apply_head _ _ _ hn,List.formPerm_cons_cons]
    rw [← mul_assoc,swap_mul_self,one_mul]

lemma bypassPair_formPerm_head (a b : D) (xs : List D) (hn : (a::b::xs).Nodup) :
    bypassPair (a::b::xs).formPerm a b = xs.formPerm := by
  rw [bypassPair,bypass_formPerm_head _ _ hn,bypass_formPerm_head _ _ hn.of_cons]

lemma bypassPair_formPerm (l r : List D) (a b : D) (hn : (l++a::b::r).Nodup) :
    bypassPair (l++a::b::r).formPerm a b = (l++r).formPerm := by
  have hr : (l++a::b::r) ~r (a::b::(r++l)) := by
    simpa using (List.isRotated_append : (l++a::b::r) ~r ((a::b::r)++l))
  have hn' : (a::b::(r++l)).Nodup := hr.nodup_iff.mp hn
  rw [List.formPerm_eq_of_isRotated hn hr,bypassPair_formPerm_head _ _ _ hn']
  exact List.formPerm_eq_of_isRotated hn'.of_cons.of_cons List.isRotated_append

/-- An enumerated literal face boundary; the empty outside is allowed. -/
structure IsBoundary (f : Perm D) (xs : List D) : Prop where
  nodup : xs.Nodup
  turn : ∀ x ∈ xs, f x = xs.formPerm x

lemma formPerm_map_apply {E : Type*} [DecidableEq E] (j : D → E)
    (hj : Function.Injective j) (xs : List D) (x : D) :
    (xs.map j).formPerm (j x) = j (xs.formPerm x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [List.map_cons,List.formPerm_cons_cons,mul_apply] at ih ⊢
      rw [ih,← hj.map_swap]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h

lemma invariant {x : D} (hx : x ∈ xs) : f x ∈ xs := by
  rw [h.turn x hx]
  exact List.formPerm_apply_mem_of_mem hx

lemma iterate {x : D} (hx : x ∈ xs) (k : ℕ) :
    (f^k) x = (xs.formPerm^k) x := by
  have hk : ∀ i : ℕ, (xs.formPerm^i) x ∈ xs := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [pow_succ',mul_apply]
      exact List.formPerm_apply_mem_of_mem ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply,ih,h.turn _ (hk k),pow_succ',mul_apply]

lemma sameCycle {x y : D} (hx : x ∈ xs) (hy : y ∈ xs) : f.SameCycle x y := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  have h0 : 0 < xs.length := by omega
  have hs : ∀ j (hj : j < xs.length), f.SameCycle xs[0] xs[j] := by
    intro j hj
    have he : (f^j) xs[0] = xs[j] := by
      rw [h.iterate (List.getElem_mem h0),List.formPerm_pow_apply_getElem _ h.nodup]
      simp only [Nat.zero_add,Nat.mod_eq_of_lt hj]
    exact he ▸ (SameCycle.rfl (f := f) (x := xs[0])).pow_right
  exact (hs i hi).symm.trans (hs j hj)

lemma mem_of_sameCycle {x y : D} (hx : x ∈ xs) (hxy : f.SameCycle x y) : y ∈ xs := by
  have hinv : ∀ z, f z ∈ xs ↔ z ∈ xs := by
    intro z
    constructor
    · intro hz
      have hh : xs.formPerm⁻¹ (f z) ∈ xs := by
        apply List.mem_of_formPerm_apply_mem
        simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hz
      have he := h.turn _ hh
      simp only [Perm.inv_def,Equiv.apply_symm_apply] at he
      have he' : xs.formPerm⁻¹ (f z) = z := f.injective he
      rwa [he'] at hh
    · exact h.invariant
  obtain ⟨k,rfl⟩ := hxy
  have hmap : ∀ z, decide (f z ∈ xs) = decide (z ∈ xs) := fun z => by simp only [hinv z]
  have he := semiconj_perm_zpow (t := (1 : Perm Bool)) (j := fun z => decide (z ∈ xs)) hmap k x
  simpa only [one_zpow,one_apply,show decide (x ∈ xs) = true from decide_eq_true hx,decide_eq_true_eq] using he

lemma disjoint {ys : List D} (hg : IsBoundary f ys) {x y : D}
    (hx : x ∈ xs) (hy : y ∈ ys) (hne : ¬ f.SameCycle x y) :
    ∀ z ∈ xs, z ∉ ys := by
  intro z hz hzy
  exact hne ((h.sameCycle hx hz).trans (hg.sameCycle hzy hy))

lemma map {E : Type*} [DecidableEq E] {g : Perm E} (j : D → E)
    (hj : Function.Injective j) (hc : ∀ x, j (f x) = g (j x)) :
    IsBoundary g (xs.map j) := by
  refine ⟨h.nodup.map hj,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [← hc,h.turn x hx,formPerm_map_apply j hj]

end IsBoundary
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
