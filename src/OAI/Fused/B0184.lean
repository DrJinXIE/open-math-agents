-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0163
import OAI.Fused.B0162
import OAI.Fused.B0140
import OAI.Fused.B0111
import OAI.Fused.B0008
import OAI.Fused.B0112
import OAI.Fused.B0011
import OAI.Fused.B0139
import OAI.Fused.B0142

-- SOURCE OAI.Geometry.HyperbolicGroups.StarCoupling
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace StarModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq A] {k : ℕ}

/-- Forgetting the auxiliary injectivity retains an actual conditional star of
master matches. Its common tuple is named by I. -/
def toConditional (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool) (z : Stars (B := Fin (k+1)) support U w) :
    ConditionalStar (fun a : Matches support w => a.val) I k :=
  ⟨fun j => starBranch support U w j z,by
    intro j f hf
    have hu := hI hf
    simp [starBranch,coord,hu]⟩

def coupling (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] :
    FiniteLaw (ConditionalStar (fun a : Matches support w => a.val) I k) :=
  (FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map (toConditional support U I hI w)

lemma coupling_branch (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] (j : Fin (k+1)) :
    (coupling support U I hI w).map (ConditionalStar.branch j) =
      (FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map (starBranch support U w j) := by
  rw [coupling,FiniteLaw.map_map]
  rfl

lemma coupling_branch_bound (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Matches support w)]
    (j : Fin (k+1)) (a : ℝ) :
    ((coupling support U I hI w).map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤
      (∑ σ : Matches support w, |(extensionCount support U j (branchValues U σ.val) w : ℝ) - a|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) := by
  rw [coupling_branch]
  simpa only [card_branch_fiber] using FiniteLaw.uniform_map_bound (starBranch support U w j) a

lemma coupling_leaves (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] :
    (coupling support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e) =
      ((FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map
        (starLeaves support U e he w)).map (fun b : Fin (k+1) ↪ A => (b : Fin (k+1) → A)) := by
  rw [coupling,FiniteLaw.map_map,FiniteLaw.map_map]
  rfl

lemma leaf_distribution_bound (support : R → Finset F) (U : Finset F)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Fin (k+1) ↪ A)]
    (a₀ : A) (b : ℝ) :
    ((FiniteLaw.uniform : FiniteLaw (Stars (B := Fin (k+1)) support U w)).map
      (starLeaves support U e he w)).totalVariation FiniteLaw.uniform ≤
      (∑ a : Fin (k+1) ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) := by
  have hh := FiniteLaw.uniform_map_bound (starLeaves (B := Fin (k+1)) support U e he w) b
  have hc (a : Fin (k+1) ↪ A) :
      Fintype.card {z : Stars (B := Fin (k+1)) support U w // starLeaves support U e he w z = a} =
        leafCount support U e (leafValues U a a₀) w :=
    card_leaf_fiber support U e he w a a₀
  simp_rw [hc] at hh
  exact hh

/-- Both quantitative conclusions of the deterministic normalization lemma.
The last term is solely the distinct-versus-iid error; no conditional
independence from the common tuple has been assumed. -/
lemma coupling_leaves_bound (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Fin (k+1) ↪ A)] [Nonempty A]
    (a₀ : A) (b : ℝ) :
    ((coupling support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e)).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) ≤
      (∑ a : Fin (k+1) ↪ A, |(leafCount support U e (leafValues U a a₀) w : ℝ) - b|) /
        Fintype.card (Stars (B := Fin (k+1)) support U w) +
      ((FiniteLaw.uniform : FiniteLaw (Fin (k+1) ↪ A)).map
        (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))).totalVariation
        (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) := by
  rw [coupling_leaves support U I hI e he w]
  apply (FiniteLaw.totalVariation_triangle _
    ((FiniteLaw.uniform : FiniteLaw (Fin (k+1) ↪ A)).map (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))) _).trans
  apply add_le_add _ le_rfl
  apply (FiniteLaw.totalVariation_map_le _ _ (fun a : Fin (k+1) ↪ A => (a : Fin (k+1) → A))).trans
  exact leaf_distribution_bound support U e he w a₀ b

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CouplingError
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction

lemma ratio_error_bound {M Z D ε : ℝ} (hM : 0 < M) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hZ : (1-ε)*M ≤ Z) (hD : D ≤ ε*M) : D/Z ≤ ε/(1-ε) := by
  have hp : 0 < 1-ε := sub_pos.mpr hε1
  have hZp := lt_of_lt_of_le (mul_pos hp hM) hZ
  apply (div_le_div_iff₀ hZp hp).mpr
  have h₁ := mul_le_mul_of_nonneg_right hD hp.le
  have h₂ := mul_le_mul_of_nonneg_left hZ hε0
  nlinarith

namespace StarModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A] [Nonempty A] {k : ℕ}

/-- The error statistic constructs the source coupling on the very same table.
There is no independent choice of a table for different branch marginals. -/
lemma coupling_of_error (support : R → Finset F) (U I : Finset F) (hI : I ⊆ U)
    (e : F) (he : e ∉ U) (p : R → ℝ) (hp : ∀ r, p r ∈ Set.Icc (0 : ℝ) 1)
    (a₀ : A) (b₀ : Fin (k+1) ↪ A) (w : TableModel.Entry (A := A) support → Bool)
    [Nonempty (Stars (B := Fin (k+1)) support U w)] [Nonempty (Matches support w)]
    {ε : ℝ} (hε1 : ε < 1)
    (hM : 0 < (TableModel.law (A := A) support p hp).expect
      (fun w => (starCount (B := Fin (k+1)) support U w : ℝ)))
    (hε : normalizedError support U e p hp a₀ b₀ w ≤ ε) :
    (∀ j : Fin (k+1), ((coupling (k := k) support U I hI w).map (ConditionalStar.branch j)).totalVariation
      FiniteLaw.uniform ≤ ε/(1-ε)) ∧
    ((coupling (k := k) support U I hI w).map (fun z j => (ConditionalStar.branch j z).val e)).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (k+1) → A)) ≤ ε/(1-ε) +
        (1 - ((Fintype.card A).descFactorial (k+1) : ℝ) / (Fintype.card A : ℝ)^(k+1)) := by
  let : Nonempty (Fin (k+1) ↪ A) := ⟨b₀⟩
  let μ := TableModel.law (A := A) support p hp
  let M := μ.expect (fun w => (starCount (B := Fin (k+1)) support U w : ℝ))
  let Z : ℝ := starCount (B := Fin (k+1)) support U w
  have hε0 := (normalizedError_nonneg support U e p hp a₀ b₀ w).trans hε
  obtain ⟨hE,hL⟩ := deviations_le_of_error support U e p hp a₀ b₀ w hM hε
  have hZ : (1-ε)*M ≤ Z := by
    have hl := starCount_lower support U e he p hp a₀ b₀ w
    change M - _ ≤ Z at hl
    change _ ≤ ε*M at hL
    linarith
  constructor
  · intro j
    apply (coupling_branch_bound support U I hI w j
      (μ.expect (fun w => (extensionCount support U j (fun _ => a₀) w : ℝ)))).trans
    rw [← branchDeviation_subtype]
    exact ratio_error_bound hM hε0 hε1 hZ (hE j)
  · have hh := coupling_leaves_bound (k := k) support U I hI e he w a₀
      (μ.expect (fun w => (leafCount support U e (leafValues U b₀ a₀) w : ℝ)))
    rw [FiniteLaw.distinct_tv] at hh
    simp only [Fintype.card_fin] at hh
    apply hh.trans
    exact add_le_add (ratio_error_bound hM hε0 hε1 hZ hL) le_rfl

end StarModel
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Test
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate

/-- A literal conditional test of Section 4, with k+1 branches. -/
structure ConditionalTest where
  fields : Finset Field
  leaf : Field
  newLeaf : leaf ∉ fields
  admissible : Admissible (insert leaf fields)
  k : ℕ

namespace ConditionalTest

def closure (t : ConditionalTest) : Finset Field :=
  (exists_critical_closure t.fields t.leaf t.newLeaf t.admissible).choose

lemma closure_spec (t : ConditionalTest) : t.fields ⊆ t.closure ∧
    criticalExponent t.closure = t.fields.card ∧ t.leaf ∉ t.closure ∧
    ∀ W, W.Nonempty → Disjoint W t.closure →
      1 ≤ criticalExponent (t.closure ∪ W) - criticalExponent t.closure :=
  (exists_critical_closure t.fields t.leaf t.newLeaf t.admissible).choose_spec

lemma closure_gap (t : ConditionalTest) (W : Finset Field) (hW : W.Nonempty) (hd : Disjoint t.closure W) :
    1 ≤ pattern.exponent (t.closure ∪ W) - pattern.exponent t.closure := by
  simp only [pattern_exponent]
  exact t.closure_spec.2.2.2 W hW hd.symm

def threshold (t : ConditionalTest) : ℕ :=
  max (4 * Fintype.card (StarModel.Var (B := Fin (t.k+1)) t.closure)) (t.k+1)

def rate (t : ConditionalTest) (N : ℕ) : ℝ :=
  errorRate (B := Fin (t.k+1)) t.closure t.leaf N

lemma rate_tendsto (t : ConditionalTest) : Tendsto t.rate atTop (𝓝 0) :=
  errorRate_tendsto t.closure t.leaf

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

def embedding (t : ConditionalTest) (hN : t.threshold ≤ Fintype.card A) : Fin (t.k+1) ↪ A :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using (le_max_right _ _).trans hN :
      Fintype.card (Fin (t.k+1)) ≤ Fintype.card A))

def error (t : ConditionalTest) (α β δ : ℝ) (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hN : t.threshold ≤ Fintype.card A) (w : TableModel.Entry (A := A) rowSupport → Bool) : ℝ :=
  StarModel.normalizedError rowSupport t.closure t.leaf (actualProbability α β δ A)
    (actualProbability_mem ha hb hd) (Classical.choice inferInstance) (t.embedding hN) w

lemma error_nonneg (t : ConditionalTest) (α β δ : ℝ) (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hN : t.threshold ≤ Fintype.card A) (w : TableModel.Entry (A := A) rowSupport → Bool) :
    0 ≤ t.error α β δ ha hb hd hN w := StarModel.normalizedError_nonneg _ _ _ _ _ _ _ _

lemma expectedError (t : ConditionalTest) {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : (t.k+1:ℝ)*(β+90*δ) ≤ 1/2) (hN : t.threshold ≤ Fintype.card A) :
    (TableModel.law rowSupport (actualProbability α β δ A) (actualProbability_mem ha hb hd)).expect
      (t.error α β δ ha hb hd hN) ≤ t.rate (Fintype.card A) := by
  apply expectedError_le ha hb hd (by simpa using hsmall)
    t.closure t.leaf t.closure_spec.2.2.1 t.closure_gap
  exact (le_max_left _ _).trans hN

/-- The coupling is on actual master matches. Its branches agree on exactly the
prescribed named fields, with no assumptions about numerical cross-field values. -/
def Satisfies (t : ConditionalTest) (w : TableModel.Entry (A := A) rowSupport → Bool) (η : ℝ) : Prop :=
  ∃ h : Nonempty (StarModel.Matches rowSupport w), letI := h
    ∃ κ : FiniteLaw (ConditionalStar (fun a : StarModel.Matches rowSupport w => a.val) t.fields t.k),
      (∀ j, (κ.map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤ η) ∧
      (κ.map (fun z j => (ConditionalStar.branch j z).val t.leaf)).totalVariation
        (FiniteLaw.uniform : FiniteLaw (Fin (t.k+1) → A)) ≤ η

lemma satisfies_of_error (t : ConditionalTest) {α β δ ε : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hN : t.threshold ≤ Fintype.card A) (w : TableModel.Entry (A := A) rowSupport → Bool)
    (hε : ε < 1) (hw : t.error α β δ ha hb hd hN w ≤ ε) :
    t.Satisfies w (ε/(1-ε) +
      (1-((Fintype.card A).descFactorial (t.k+1):ℝ)/(Fintype.card A:ℝ)^(t.k+1))) := by
  let a₀ : A := Classical.choice inferInstance
  let b₀ : Fin (t.k+1) ↪ A := t.embedding hN
  let : Nonempty (Fin (t.k+1) ↪ A) := ⟨b₀⟩
  have hM := StarModel.starMean_pos rowSupport t.closure (0 : Fin (t.k+1))
    (actualProbability α β δ A) (actualProbability_mem ha hb hd)
    (actualProbability_pos α β δ) (fun _ => a₀) ((le_max_left _ _).trans hN)
  have hz := StarModel.starCount_pos_of_error rowSupport t.closure t.leaf t.closure_spec.2.2.1
    (actualProbability α β δ A) (actualProbability_mem ha hb hd) a₀ b₀ w hε hM hw
  let : Nonempty (StarModel.Stars (B := Fin (t.k+1)) rowSupport t.closure w) := Fintype.card_pos_iff.mp hz
  let : Nonempty (StarModel.Matches rowSupport w) :=
    ⟨StarModel.starBranch rowSupport t.closure w (0 : Fin (t.k+1)) (Classical.choice inferInstance)⟩
  have hh := StarModel.coupling_of_error rowSupport t.closure t.fields t.closure_spec.1
    t.leaf t.closure_spec.2.2.1 (actualProbability α β δ A) (actualProbability_mem ha hb hd)
    a₀ b₀ w hε hM hw
  refine ⟨inferInstance,StarModel.coupling (k := t.k) rowSupport t.closure t.fields t.closure_spec.1 w,?_,?_⟩
  · intro j
    apply (hh.1 j).trans
    have he := (FiniteLaw.distinct_tv (α := Fin (t.k+1)) (β := A))
    have hp := FiniteLaw.totalVariation_nonneg
      (((FiniteLaw.uniform : FiniteLaw (Fin (t.k+1) ↪ A)).map (fun b => (b : Fin (t.k+1) → A))))
      FiniteLaw.uniform
    rw [he] at hp
    simp only [Fintype.card_fin] at hp
    linarith
  · exact hh.2

end ConditionalTest
end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteSelection
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace FiniteLaw
variable {α β J : Type*} [Fintype α] [Fintype β] [Fintype J]

/-- All finite tests and any additional table event can be imposed at once.
The only premise is the actual expectation/probability estimate, not the
existence of a good table. -/
theorem exists_good_simultaneously (μ : FiniteLaw α) (f : J → α → ℝ)
    (hf : ∀ j a, 0 ≤ f j a) (bad : α → Prop) [DecidablePred bad]
    {ε : ℝ} (hε : 0 < ε)
    (h : (∑ j, μ.expect (f j)) + ε*μ.prob bad < ε) :
    ∃ a, ¬bad a ∧ ∀ j, f j a < ε := by
  let F (a : α) := (∑ j, f j a) + ε*(if bad a then 1 else 0)
  have he : μ.expect F < ε := by
    dsimp [F]
    rw [μ.expect_add,μ.expect_sum,μ.expect_mul]
    exact h
  obtain ⟨a,ha⟩ := μ.exists_lt_of_expect_lt F ε he
  have hs : 0 ≤ ∑ j, f j a := Finset.sum_nonneg fun j _ => hf j a
  have hb : ¬bad a := by
    intro hb
    dsimp [F] at ha
    simp only [hb,↓reduceIte,mul_one] at ha
    linarith
  refine ⟨a,hb,fun j => ?_⟩
  have hj : f j a ≤ ∑ j, f j a :=
    Finset.single_le_sum (fun j _ => hf j a) (Finset.mem_univ j)
  have hind : 0 ≤ ε * (if bad a then 1 else 0) :=
    mul_nonneg hε.le (by split_ifs; norm_num)
  exact (hj.trans (le_add_of_nonneg_right hind)).trans_lt ha

/-- Product law for the independent master and six-letter arrays. -/
def prod (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  mass a := μ.mass a.1 * ν.mass a.2
  nonneg a := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,ν.sum_one,mul_one]
    exact μ.sum_one

lemma expect_prod (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect (fun a => ν.expect (fun b => f (a,b))) := by
  unfold expect prod
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma expect_prod_fst (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → ℝ) :
    (μ.prod ν).expect (fun a => f a.1) = μ.expect f := by
  rw [expect_prod]
  simp only [expect_const]

lemma expect_prod_snd (μ : FiniteLaw α) (ν : FiniteLaw β) (f : β → ℝ) :
    (μ.prod ν).expect (fun a => f a.2) = ν.expect f := by
  rw [expect_prod]
  change μ.expect (fun _ => ν.expect f) = _
  exact μ.expect_const _

end FiniteLaw
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TableSelection
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A] [Nonempty A]

/-- Finite simultaneous selection from the source's independent master arrays
and six-letter array. Its hypothesis is an explicit numerical upper bound,
which tends to zero; it assumes no good table or coupling. -/
theorem exists_tables_of_estimate (T : J → ConditionalTest) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hN : ∀ j, (T j).threshold ≤ Fintype.card A)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2)
    (hest : (∑ j, (T j).rate (Fintype.card A)) +
      ε*(60*(Fintype.card A:ℝ)^2*Real.exp (-τ^2*(Fintype.card A:ℝ)^(1-δ)/4)) < ε) :
    ∃ (w : TableModel.Entry (A := A) rowSupport → Bool) (d : (Fin 6 → A) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card A).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card A:ℝ)^((T j).k+1))) := by
  classical
  let μ : FiniteLaw (TableModel.Entry (A := A) rowSupport → Bool) :=
    TableModel.law rowSupport (actualProbability α β δ A) (actualProbability_mem ha hb hd)
  let ν := SixTable.law (A := A) δ hd
  let E (j : J) (w : TableModel.Entry (A := A) rowSupport → Bool) :=
    (T j).error α β δ ha hb hd (hN j) w
  have hx (j : J) : (μ.prod ν).expect (fun z => E j z.1) ≤ (T j).rate (Fintype.card A) := by
    rw [FiniteLaw.expect_prod_fst]
    exact ConditionalTest.expectedError _ ha hb hd (hsmall j) (hN j)
  have hb' : (μ.prod ν).prob (fun z => SixTable.BadPairs δ τ z.2) ≤
      60*(Fintype.card A:ℝ)^2*Real.exp (-τ^2*(Fintype.card A:ℝ)^(1-δ)/4) := by
    unfold FiniteLaw.prob
    rw [FiniteLaw.expect_prod_snd μ ν (fun d => if SixTable.BadPairs δ τ d then 1 else 0)]
    exact SixTable.badPairs_bound hd hτ0 hτ2
  have hh : (∑ j, (μ.prod ν).expect (fun z => E j z.1)) +
      ε*(μ.prod ν).prob (fun z => SixTable.BadPairs δ τ z.2) < ε :=
    lt_of_le_of_lt (add_le_add (Finset.sum_le_sum fun j _ => hx j)
      (mul_le_mul_of_nonneg_left hb' hε0.le)) hest
  obtain ⟨⟨w,d⟩,hw,hE⟩ := FiniteLaw.exists_good_simultaneously (μ.prod ν) (fun j z => E j z.1)
    (fun j z => ConditionalTest.error_nonneg _ _ _ _ _ _ _ _ _) (fun z => SixTable.BadPairs δ τ z.2)
    hε0 hh
  exact ⟨w,d,hw,fun j => (T j).satisfies_of_error ha hb hd (hN j) w hε1 (hE j).le⟩

/-- The alphabet of rank n+1, including each generator and its formal inverse.
This is an arbitrarily large cofinal set of the literal source alphabets. -/
abbrev SymmetricAlphabet (n : ℕ) := Fin (n+1) × Bool

lemma card_symmetricAlphabet (n : ℕ) : Fintype.card (SymmetricAlphabet n) = 2*(n+1) := by
  simp [Fintype.card_prod,Nat.mul_comm]

lemma alphabet_size_tendsto : Tendsto (fun n => Fintype.card (SymmetricAlphabet n)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  rw [card_symmetricAlphabet]
  omega

/-- Every finite set of literal conditional tests is simultaneously realizable
with small errors on arbitrarily large source alphabets. Parameters are fixed
first; the actual table is chosen only after N is large. -/
theorem eventually_exists_tables (T : J → ConditionalTest) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1))) := by
  have hs : Tendsto (fun N => ∑ j, (T j).rate N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => (T j).rate_tendsto)
  have hd' := (SixTable.badPairs_rate_tendsto hd1 hτ0).const_mul ε
  have hh : Tendsto (fun N : ℕ => (∑ j, (T j).rate N) +
      ε*(60*(N:ℝ)^2*Real.exp (-τ^2*(N:ℝ)^(1-δ)/4))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using hs.add hd'
  have he := (hh.comp alphabet_size_tendsto).eventually (gt_mem_nhds hε0)
  let K : ℕ := Finset.univ.sup (fun j => (T j).threshold)
  have hK := alphabet_size_tendsto.eventually (eventually_ge_atTop K)
  filter_upwards [he,hK] with n hn hN
  apply exists_tables_of_estimate T ha hb hd hsmall _ hε0 hε1 hτ0 hτ2 hn
  intro j
  exact (Finset.le_sup (f := fun j => (T j).threshold) (Finset.mem_univ j)).trans hN

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Presentation
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate

namespace Path
variable {a b c : Vertex}
def IsCore (p : Path a b) : Prop := ∀ f ∈ p.fields, ∃ e : Edge, f = .inl e
lemma isCore_append (p : Path a b) (q : Path b c) (hp : p.IsCore) (hq : q.IsCore) :
    (p.append q).IsCore := by
  induction p with
  | nil => exact hq
  | cons s p ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hp _ (List.mem_cons_self)
    · exact ih q (fun f hf => hp f (List.mem_cons_of_mem _ hf)) hq f hf
lemma isCore_symm (p : Path a b) (hp : p.IsCore) : p.symm.IsCore := by
  induction p with
  | nil => exact hp
  | cons s p ih =>
    apply isCore_append _ _ (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)))
    intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    exact hf ▸ hp s.field (List.mem_cons_self)

lemma eval_map {G H L : Type*} [Group G] [Group H] (f : G →* H)
    (l : Field → L) (r : L → G) (p : Path a b) :
    f (p.eval l r) = p.eval l (fun i => f (r i)) := by
  induction p with
  | nil => exact map_one f
  | cons s p ih =>
    simp only [eval,map_mul,ih]
    congr 1
    cases h : s.forward <;> simp [Step.value,h]
end Path

theorem coreRoute_exists (v : CoreGeometry.Vertex) : ∃ p : Path root (.inl v), p.IsCore := by
  rcases v with r | l
  · fin_cases r
    · refine ⟨(.nil _), ?_⟩; simp only [Path.IsCore,Path.fields,List.not_mem_nil,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 1)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 3)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 4)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 6)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 7)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 8)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 9)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 10)) (by decide)) (.nil _))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
  · fin_cases l
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 0)) (by decide)) (.nil _)))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.nil _)), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.nil _)), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 3)) (by decide)) (.nil _)))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 4)) (by decide)) (.nil _)))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 5)) (by decide)) (.nil _)))), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]
    · refine ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.nil _)), ?_⟩; simp only [Path.IsCore,Path.fields,coreStep_field,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,Sum.inl.injEq,exists_eq',and_true,false_implies,implies_true]

def coreRoute (v : CoreGeometry.Vertex) : Path root (.inl v) := (coreRoute_exists v).choose
lemma coreRoute_core (v : CoreGeometry.Vertex) : (coreRoute v).IsCore :=
  (coreRoute_exists v).choose_spec

/-- The oriented source four-letter decoration, including the two given core sides. -/
def squareWord {G L : Type*} [Group G] (l : Field → L) (r : L → G) (τ : TwoPath) : G :=
  (first τ).value l r * (second τ).value l r * r (l (.inr (τ,0))) * r (l (.inr (τ,1)))

lemma squareWord_map {G H L : Type*} [Group G] [Group H] (f : G →* H)
    (l : Field → L) (r : L → G) (τ : TwoPath) :
    f (squareWord l r τ) = squareWord l (fun i => f (r i)) τ := by
  simp only [squareWord,map_mul,Step.value]
  split_ifs <;> simp

end MasterGraph

namespace LetterPresentation
open IncidenceTemplate MasterGraph
variable (n : ℕ)
abbrev Alphabet := SymmetricAlphabet n

def freeLetter (a : Alphabet n) : FreeGroup (Fin (n+1)) :=
  if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹

def inverseLetter : Alphabet n ≃ Alphabet n where
  toFun a := (a.1,!a.2)
  invFun a := (a.1,!a.2)
  left_inv := by rintro ⟨a,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases b <;> rfl

lemma freeLetter_inv (a : Alphabet n) : freeLetter n (inverseLetter n a) = (freeLetter n a)⁻¹ := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [freeLetter,inverseLetter]

variable (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The literal source letter relators: all included fans, all included top
occurrences (with all seven fan slots), and every included square/six-letter
row, even rows that do not occur in any master match. -/
inductive Relator : FreeGroup (Fin (n+1)) → Prop
  | fan (l : Field → Alphabet n) (i : Fin 7)
      (present : w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v)
      (fields : p.fields.toFinset ⊆ rowSupport (.inl i)) : Relator (p.eval l (freeLetter n))
  | top (l : Field → Alphabet n)
      (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
      (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v) (core : p.IsCore) :
      Relator (p.eval l (freeLetter n))
  | square (l : Field → Alphabet n) (τ : TwoPath)
      (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
      Relator (MasterGraph.squareWord l (freeLetter n) τ)
  | six (x : Fin 6 → Alphabet n) (present : d x = true) :
      Relator ((List.ofFn (freeLetter n ∘ x)).prod)

abbrev Group := PresentedGroup (Relator n w d)
instance group : _root_.Group (Group n w d) := instGroupPresentedGroup _

def letter (a : Alphabet n) : Group n w d := PresentedGroup.mk _ (freeLetter n a)

lemma letter_inv (a : Alphabet n) : letter n w d (inverseLetter n a) = (letter n w d a)⁻¹ := by
  simp only [letter,freeLetter_inv,map_inv]

lemma letter_generates : Subgroup.closure (Set.range (letter n w d)) = ⊤ := by
  apply top_unique
  rw [← PresentedGroup.closure_range_of (Relator n w d)]
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨(i,true),rfl⟩

lemma top_relator (a : StarModel.Matches rowSupport w) (v : MasterGraph.Vertex)
    (p : MasterGraph.Path v v) (hp : p.IsCore) : p.eval a.val (letter n w d) = 1 := by
  change p.eval a.val (fun i => PresentedGroup.mk (Relator n w d) (freeLetter n i)) = 1
  rw [← Path.eval_map]
  exact PresentedGroup.one_of_mem (Relator.top a.val (a.property _) (fun i => a.property _) v p hp)

lemma square_relator (a : StarModel.Matches rowSupport w) (τ : TwoPath) :
    MasterGraph.squareWord a.val (letter n w d) τ = 1 := by
  change squareWord a.val (fun i => PresentedGroup.mk (Relator n w d) (freeLetter n i)) τ = 1
  rw [← squareWord_map]
  exact PresentedGroup.one_of_mem (Relator.square a.val τ (a.property _))

lemma six_relator (x : Fin 6 → Alphabet n) (hx : d x = true) :
    (List.ofFn (letter n w d ∘ x)).prod = 1 := by
  have hh := PresentedGroup.one_of_mem (show Relator n w d ((List.ofFn (freeLetter n ∘ x)).prod) from Relator.six x hx)
  simpa only [map_list_prod,List.map_ofFn,Function.comp_def,letter] using hh


def coreValue (a : StarModel.Matches rowSupport w) (v : CoreGeometry.Vertex) : Group n w d :=
  (coreRoute v).eval a.val (letter n w d)

lemma coreValue_path (a : StarModel.Matches rowSupport w) {v z : CoreGeometry.Vertex}
    (p : MasterGraph.Path (.inl v) (.inl z)) (hp : p.IsCore) :
    coreValue n w d a z = coreValue n w d a v * p.eval a.val (letter n w d) := by
  have hh := top_relator n w d a root
    (((coreRoute v).append p).append (coreRoute z).symm)
    (Path.isCore_append _ _ (Path.isCore_append _ _ (coreRoute_core v) hp)
      (Path.isCore_symm _ (coreRoute_core z)))
  simp only [Path.eval_append,Path.eval_symm] at hh
  exact (eq_of_mul_inv_eq_one hh).symm

def vertexValue (a : StarModel.Matches rowSupport w) : MasterGraph.Vertex → Group n w d
  | .inl v => coreValue n w d a v
  | .inr τ => coreValue n w d a (right τ) * letter n w d (a.val (.inr (τ,0)))

lemma coreValue_step (a : StarModel.Matches rowSupport w)
    {v z : CoreGeometry.Vertex} (s : Step (.inl v) (.inl z))
    (hs : ∃ e : Edge, s.field = .inl e) :
    coreValue n w d a z = coreValue n w d a v * s.value a.val (letter n w d) := by
  have hh := coreValue_path n w d a (.cons s (.nil _)) (by
    intro f hf
    simp only [Path.fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    exact hf ▸ hs)
  simpa only [Path.eval,mul_one] using hh

/-- Every master match has a genuine group-valued potential in the literal
letter presentation. Only its actual top and square relators are used. -/
def potential (a : StarModel.Matches rowSupport w) : Potential a.val (letter n w d) where
  val := vertexValue n w d a
  root_one := top_relator n w d a root (coreRoute (.inl 0)) (coreRoute_core _)
  edge f := by
    rcases f with e | ⟨τ,j⟩
    · exact coreValue_step n w d a (Step.pos (.inl e)) ⟨e,rfl⟩
    · fin_cases j
      · rfl
      · have h₁ := coreValue_step n w d a (first τ) ⟨_,first_field τ⟩
        have h₂ := coreValue_step n w d a (second τ) ⟨_,second_field τ⟩
        have hh := square_relator n w d a τ
        change coreValue n w d a (left τ) =
          (coreValue n w d a (right τ) * letter n w d (a.val (.inr (τ,0)))) *
            letter n w d (a.val (.inr (τ,1)))
        rw [h₂,h₁]
        simp only [mul_assoc]
        have hh' : (first τ).value a.val (letter n w d) *
            ((second τ).value a.val (letter n w d) *
              (letter n w d (a.val (.inr (τ,0))) * letter n w d (a.val (.inr (τ,1))))) = 1 := by
          simpa only [squareWord,mul_assoc] using hh
        rw [hh',mul_one]

lemma six_tail_relator (u : Alphabet n) (x : SixTable.Rows d u) :
    (List.ofFn (letter n w d ∘ SixTable.row d u x)).prod = (letter n w d u)⁻¹ := by
  have hh := six_relator n w d x.val x.property.2
  rw [List.ofFn_succ,List.prod_cons] at hh
  have hu : (letter n w d ∘ x.val) 0 = letter n w d u := congrArg _ x.property.1
  rw [hu] at hh
  exact eq_inv_of_mul_eq_one_right hh

end LetterPresentation
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Coincidence
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace Coincidence

variable {V S I : Type*} [Fintype V] [Fintype S] [Fintype I]
  [DecidableEq V] [DecidableEq S] [DecidableEq I]

/-- Signs remain separate at every position, even inside one unsigned class. -/
def signedAssignment {k n : ℕ} (c : V → Fin k) (ε : V → Bool) (a : Fin k → Fin (n+1)) :
    V → IncidenceTemplate.SymmetricAlphabet n := fun v => (a (c v), ε v)

def unsignedValues {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) : Finset (Fin (n+1)) :=
  Finset.univ.image (fun v => (σ v).1)

def unsignedRank {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) : ℕ :=
  Fintype.card V - (unsignedValues σ).card

omit [DecidableEq V] in
lemma unsignedValues_card_le {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) :
    (unsignedValues σ).card ≤ Fintype.card V := Finset.card_image_le

omit [DecidableEq V] in
lemma signed_factorization {n : ℕ} (σ : V → IncidenceTemplate.SymmetricAlphabet n) :
    ∃ (c : V → Fin (unsignedValues σ).card) (ε : V → Bool)
      (a : Fin (unsignedValues σ).card → Fin (n+1)), signedAssignment c ε a = σ := by
  let e : unsignedValues σ ≃ Fin (unsignedValues σ).card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  refine ⟨fun v => e ⟨(σ v).1,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩,
    fun v => (σ v).2, fun i => (e.symm i).val, ?_⟩
  funext v
  simp only [signedAssignment,Equiv.symm_apply_apply,Prod.eta]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- A specified unsigned coincidence pattern is rare exactly when its number
of classes is smaller than the total independent trial cost. Distinctness is
explicit, so repeated occurrences are not incorrectly charged twice. -/
theorem signed_pattern_bound {k n : ℕ} (c : V → Fin k) (ε : V → Bool)
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (q : S → ℝ) (hq : ∀ σ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => ∃ a : Fin k → Fin (n+1),
      Function.Injective (row (signedAssignment c ε a)) ∧
      BernoulliCandidates.Present row w (signedAssignment c ε a)) ≤
      (n+1:ℝ)^k * ∏ s, q s := by
  classical
  let μ := FiniteLaw.bernoulliProduct p hp
  apply (μ.prob_exists_le (fun a w => Function.Injective (row (signedAssignment c ε a)) ∧
    BernoulliCandidates.Present row w (signedAssignment c ε a))).trans
  have hq0 : 0 ≤ ∏ s, q s := by
    exact Finset.prod_nonneg fun s _ =>
      (hq (signedAssignment c ε (fun _ => 0)) s ▸ (hp _).1)
  calc
    _ ≤ ∑ a : Fin k → Fin (n+1), ∏ s, q s := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hi : Function.Injective (row (signedAssignment c ε a))
      · simp only [hi,true_and]
        change (FiniteLaw.bernoulliProduct p hp).prob _ ≤ _
        rw [BernoulliCandidates.prob_present row p hp _ hi]
        simp only [hq,le_refl]
      · simp only [hi,false_and,FiniteLaw.prob,ite_false,FiniteLaw.expect_const]
        exact hq0
    _ = _ := by simp [Nat.cast_pow,Nat.cast_add]


omit [DecidableEq S] in
lemma patterns_bound {k n : ℕ}
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (q : S → ℝ) (hq : ∀ σ s, p (row σ s) = q s) :
    (FiniteLaw.bernoulliProduct p hp).prob (fun w => ∃ (c : V → Fin k) (ε : V → Bool)
      (a : Fin k → Fin (n+1)), Function.Injective (row (signedAssignment c ε a)) ∧
      BernoulliCandidates.Present row w (signedAssignment c ε a)) ≤
      (k:ℝ)^Fintype.card V * 2^Fintype.card V * ((n+1:ℝ)^k * ∏ s, q s) := by
  classical
  let μ := FiniteLaw.bernoulliProduct p hp
  apply (μ.prob_exists_le _).trans
  calc
    _ ≤ ∑ c : V → Fin k, ∑ ε : V → Bool, ((n+1:ℝ)^k * ∏ s, q s) := by
      apply Finset.sum_le_sum
      intro c _
      exact (μ.prob_exists_le _).trans (Finset.sum_le_sum fun ε _ =>
        signed_pattern_bound c ε row p hp q hq)
    _ = _ := by simp [Nat.cast_pow,mul_assoc]

def rankRate (J : ℕ) (cost N : ℝ) : ℝ :=
  ∑ k : Fin (J+1), if (k:ℝ)+cost < 0 then
    (k:ℝ)^J * 2^J * N^((k:ℝ)+cost) else 0

lemma rankRate_nonneg (J : ℕ) (cost : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ rankRate J cost N := by
  unfold rankRate
  apply Finset.sum_nonneg
  intro k _
  split_ifs <;> positivity

lemma rankRate_tendsto (J : ℕ) (cost : ℝ) :
    Tendsto (rankRate J cost) atTop (𝓝 0) := by
  unfold rankRate
  have hh (k : Fin (J+1)) : Tendsto (fun N : ℝ => if (k:ℝ)+cost < 0 then
      (k:ℝ)^J * 2^J * N^((k:ℝ)+cost) else 0) atTop (𝓝 0) := by
    split_ifs with h
    · have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr h)).const_mul ((k:ℝ)^J * 2^J)
      simpa only [neg_neg,mul_zero] using ht
    · exact tendsto_const_nhds
  simpa only [rankRate,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hh k)

/-- Concrete bad event: an included collection of distinct trials has more
unsigned coincidences than its information budget permits. -/
def RankBad {n : ℕ} (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (cost : ℝ) (w : I → Bool) : Prop :=
  ∃ σ, Function.Injective (row σ) ∧ BernoulliCandidates.Present row w σ ∧
    (Fintype.card V:ℝ)+cost < unsignedRank σ

instance {n : ℕ} (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (cost : ℝ) : DecidablePred (RankBad row cost) := fun _ => Classical.propDecidable _

omit [Fintype S] [Fintype I] [DecidableEq V] [DecidableEq S] [DecidableEq I] in
lemma rank_bad_classes {n : ℕ}
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I) (cost : ℝ) (w : I → Bool)
    (h : RankBad row cost w) :
    ∃ k : Fin (Fintype.card V+1), (k:ℝ)+cost < 0 ∧
      ∃ (c : V → Fin k) (ε : V → Bool) (a : Fin k → Fin (n+1)),
        Function.Injective (row (signedAssignment c ε a)) ∧
        BernoulliCandidates.Present row w (signedAssignment c ε a) := by
  obtain ⟨σ,hi,hp,hr⟩ := h
  have hk := unsignedValues_card_le σ
  have hr' : ((unsignedValues σ).card:ℝ)+cost < 0 := by
    rw [unsignedRank,Nat.cast_sub hk] at hr
    linarith
  obtain ⟨c,ε,a,ha⟩ := signed_factorization σ
  exact ⟨⟨_,Nat.lt_succ_of_le hk⟩,hr',c,ε,a,by simpa only [ha] using hi,by simpa only [ha] using hp⟩

omit [DecidableEq S] in
/-- The finite first-moment coincidence estimate, including every sign choice
and every unsigned partition. -/
theorem rank_bad_bound {n : ℕ}
    (row : (V → IncidenceTemplate.SymmetricAlphabet n) → S → I)
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (cost : S → ℝ) (hq : ∀ σ s,
      p (row σ s) = (Fintype.card (IncidenceTemplate.SymmetricAlphabet n):ℝ)^(cost s)) :
    (FiniteLaw.bernoulliProduct p hp).prob (RankBad row (∑ s, cost s)) ≤
      rankRate (Fintype.card V) (∑ s, cost s)
        (Fintype.card (IncidenceTemplate.SymmetricAlphabet n)) := by
  classical
  let μ := FiniteLaw.bernoulliProduct p hp
  let N : ℝ := Fintype.card (IncidenceTemplate.SymmetricAlphabet n)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hbase : (n+1:ℝ) ≤ N := by
    dsimp [N]
    rw [IncidenceTemplate.card_symmetricAlphabet]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let E (k : Fin (Fintype.card V+1)) (w : I → Bool) : Prop :=
    (k:ℝ)+(∑ s, cost s) < 0 ∧
      ∃ (c : V → Fin k) (ε : V → Bool) (a : Fin k → Fin (n+1)),
        Function.Injective (row (signedAssignment c ε a)) ∧
        BernoulliCandidates.Present row w (signedAssignment c ε a)
  have hmono : μ.prob (RankBad row (∑ s, cost s)) ≤
      μ.prob (fun w => ∃ k, E k w) :=
    μ.prob_mono (fun w h => rank_bad_classes row (∑ s, cost s) w h)
  have hunion : μ.prob (fun w => ∃ k, E k w) ≤ ∑ k, μ.prob (E k) := by
    convert μ.prob_exists_le E using 1
    congr 1
  apply hmono.trans (hunion.trans _)
  unfold rankRate
  apply Finset.sum_le_sum
  intro k _
  dsimp only [E]
  by_cases hk : (k:ℝ)+(∑ s, cost s) < 0
  · simp only [hk,true_and,ite_true]
    apply (patterns_bound row p hp (fun s => N^(cost s)) hq).trans
    have hpow : (n+1:ℝ)^k.val ≤ N^k.val := pow_le_pow_left₀ (by positivity) hbase _
    have he : N^k.val * (∏ s, N^(cost s)) = N^((k:ℝ)+(∑ s, cost s)) := by
      rw [← Real.rpow_sum_of_pos hN,← Real.rpow_natCast,← Real.rpow_add hN]
    rw [← he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun s _ => Real.rpow_nonneg hN.le _))
      (by positivity)
  · simp only [hk,false_and,ite_false,FiniteLaw.prob,FiniteLaw.expect_const,le_refl]

end Coincidence
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FiniteSampling
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate

namespace ConditionalTest
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
lemma satisfies_mono (t : ConditionalTest) {w : TableModel.Entry (A := A) rowSupport → Bool}
    {η ξ : ℝ} (h : t.Satisfies w η) (hη : η ≤ ξ) : t.Satisfies w ξ := by
  obtain ⟨hne,κ,hb,hl⟩ := h
  exact ⟨hne,κ,fun i => (hb i).trans hη,hl.trans hη⟩
end ConditionalTest

/-- The sampling conclusions at any requested positive accuracy are realized on
all sufficiently large signed alphabets, after fixing the parameters. -/
theorem eventually_exists_tables_precision {J : Type*} [Fintype J]
    (T : J → ConditionalTest) {α β δ ξ τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hξ : 0 < ξ) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ ∀ j, (T j).Satisfies w ξ := by
  let ε : ℝ := min (ξ/4) (1/4)
  have he0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have he4 : ε ≤ 1/4 := min_le_right _ _
  have he1 : ε < 1 := lt_of_le_of_lt he4 (by norm_num)
  have hq : ε/(1-ε) ≤ ξ/2 := by
    have hε : ε ≤ ξ/4 := min_le_left _ _
    have hh : ε/(1-ε) ≤ 2*ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1-ε)]
      nlinarith
    exact hh.trans (by linarith)
  have hd' : ∀ᶠ n in atTop, ∀ j : J,
      1 - ((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
        (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1) < ξ/2 := by
    rw [Filter.eventually_all]
    intro j
    exact ((FiniteLaw.distinct_error_tendsto ((T j).k+1)).comp alphabet_size_tendsto).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [eventually_exists_tables T ha hb hd hd1 hsmall he0 he1 hτ0 hτ2,hd'] with n hn hdn
  obtain ⟨w,d,hw,ht⟩ := hn
  refine ⟨w,d,hw,fun j => (T j).satisfies_mono (ht j) ?_⟩
  linarith [hdn j]

lemma admissible_singleton (e : Field) : Admissible {e} := by
  rcases e with e | ⟨τ,j⟩
  · left
    have hl : ({Sum.inl e} : Finset Field).toLeft = {e} := by ext; simp
    have hr : ({Sum.inl e} : Finset Field).toRight = ∅ := by ext; simp
    refine ⟨hr,?_,?_⟩
    · rw [hl]; simp
    · intro i
      rw [hl]
      have h := Finset.card_le_card (Finset.inter_subset_left : {e} ∩ fan i ⊆ {e})
      exact h.trans (by simp)
  · right
    refine ⟨τ,?_,by simp⟩
    rw [Finset.singleton_subset_iff]
    fin_cases j <;> simp [squareSupport]

/-- The finite named-field part of a conditional test. -/
abbrev ConditionalData := {p : Finset Field × Field // p.2 ∉ p.1 ∧ Admissible (insert p.2 p.1)}
instance : Fintype ConditionalData := Fintype.ofFinite _

abbrev ConditionalData.test (p : ConditionalData) (k : ℕ) : ConditionalTest :=
  ⟨p.val.1,p.val.2,p.property.1,p.property.2,k⟩

abbrev singletonData (e : Field) : ConditionalData :=
  ⟨(∅,e),by simp,by simpa using admissible_singleton e⟩

lemma ConditionalTest.singleton_bound {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (e : Field) {w : TableModel.Entry (A := A) rowSupport → Bool} {η : ℝ}
    (h : ((singletonData e).test 0).Satisfies w η) :
    ∃ hne : Nonempty (StarModel.Matches rowSupport w), letI := hne
      ((FiniteLaw.uniform : FiniteLaw (StarModel.Matches rowSupport w)).map (fun a => a.val e)).totalVariation
        FiniteLaw.uniform ≤ 2*η := by
  classical
  obtain ⟨hne,κ,hb,hl⟩ := h
  let := hne
  refine ⟨hne,?_⟩
  let f : StarModel.Matches rowSupport w → A := fun a => a.val e
  let g : (Fin 1 → A) → A := fun a => a 0
  have hu : (FiniteLaw.uniform : FiniteLaw (Fin 1 → A)).map g = FiniteLaw.uniform :=
    FiniteLaw.map_uniform_equiv (Equiv.funUnique (Fin 1) A)
  have ha := FiniteLaw.totalVariation_map_le
    (FiniteLaw.uniform : FiniteLaw (StarModel.Matches rowSupport w))
    (κ.map (ConditionalStar.branch 0)) f
  have hb' : (FiniteLaw.uniform : FiniteLaw (StarModel.Matches rowSupport w)).totalVariation
      (κ.map (ConditionalStar.branch 0)) ≤ η := by
    rw [FiniteLaw.totalVariation_comm]
    exact hb 0
  have hc := FiniteLaw.totalVariation_map_le
    (κ.map (fun z j => (ConditionalStar.branch j z).val e))
    (FiniteLaw.uniform : FiniteLaw (Fin 1 → A)) g
  rw [hu,FiniteLaw.map_map] at hc
  rw [FiniteLaw.map_map] at ha
  have hh := FiniteLaw.totalVariation_triangle
    ((FiniteLaw.uniform : FiniteLaw (StarModel.Matches rowSupport w)).map f)
    (κ.map (g ∘ (fun z j => (ConditionalStar.branch j z).val e))) FiniteLaw.uniform
  change _ ≤ 2*η
  exact hh.trans (by dsimp only [g,f,Function.comp_def] at *; linarith)

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeSkeleton
section
namespace OAI

section
section


noncomputable section
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation

variable (n : ℕ)
abbrev FanRow := Σ i : Fin 7, rowSupport (.inl i) → Alphabet n
variable (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

/-- Fan occurrences are the actual included rows, counted once even if several
top occurrences use them. Positions are NOT identified by generator labels. -/
abbrev Fan := {b : FanRow n // w ⟨.inl b.1,b.2⟩ = true}

abbrev Vertex := Unit ⊕ Fan n w
abbrev Edge := Fin (n+1) ⊕ (Σ b : Fan n w, FanVertex b.val.1)
abbrev Dart := Edge n w × Bool

def start : Dart n w → Vertex n w
  | (.inl _,_) => .inl ()
  | (.inr b,true) => .inr b.1
  | (.inr _,false) => .inl ()

def rev (l : Dart n w) : Dart n w := (l.1,!l.2)
def isApex : Vertex n w → Bool
  | .inl _ => false
  | .inr _ => true

lemma radial (l : Dart n w) (h : isApex n w (start n w l) = true) :
    isApex n w (start n w (rev n w l)) = false := by
  rcases l with ⟨e,b⟩; cases e <;> cases b <;> simp_all [start,isApex,rev]

abbrev Outgoing (f : Fan n w) := {l : Dart n w // start n w l = .inr f}

def radialLabel (f : Fan n w) (v : FanVertex f.val.1) : Outgoing n w f :=
  ⟨(.inr ⟨f,v⟩,true),rfl⟩

lemma radialLabel_bijective (f : Fan n w) : Function.Bijective (radialLabel n w f) := by
  constructor
  · intro a b h
    have hs : (⟨f,a⟩ : Σ b : Fan n w, FanVertex b.val.1) = ⟨f,b⟩ :=
      Sum.inr.inj (congrArg (fun d => d.val.1) h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  · rintro ⟨⟨e,b⟩,h⟩
    rcases e with e | ⟨f',v⟩
    · simp [start] at h
    · cases b with
      | false => simp [start] at h
      | true =>
        have he : f' = f := Sum.inr.inj h
        subst f'
        exact ⟨v,rfl⟩

instance (f : Fan n w) : Fintype (Outgoing n w f) :=
  Fintype.ofEquiv (FanVertex f.val.1) (Equiv.ofBijective _ (radialLabel_bijective n w f))

lemma card_outgoing (f : Fan n w) : Fintype.card (Outgoing n w f) ≤ 5 := by
  classical
  rw [← Fintype.card_congr (Equiv.ofBijective _ (radialLabel_bijective n w f))]
  exact card_fanVertex_le f.val.1

/-- The source's reduced target one-skeleton, after top cone neighborhoods
have been assembled into macro polygons. Every created apex-link now has at
most five steps. The genus-zero side pairing is PRODUCED, not a hypothesis
about some already-normalized picture. Its face permutation is unchanged. -/
theorem normalize {D : Type*} [DecidableEq D] [Fintype D]
    (M : PictureSwitch.PictureMap D) (label : D → Dart n w)
    (hM : M.Respects label (start n w) (rev n w)) (hG : M.GenusZero) :
    ∃ N : PictureSwitch.PictureMap D,
      N.face = M.face ∧ N.Respects label (start n w) (rev n w) ∧ N.GenusZero ∧
      (∀ a b, isApex n w (start n w (label a)) = true →
        N.vertex.SameCycle a b → label a = label b → a = b) ∧
      ∀ a f, start n w (label a) = .inr f →
        Fintype.card {x : D // N.vertex.SameCycle a x} ≤ 5 := by
  classical
  obtain ⟨N,hface,hN,hzero,hinj⟩ := PictureSwitch.PictureMap.normalize_radial
    (isApex n w) hM hG (fun d => radial n w (label d))
  refine ⟨N,hface,hN,hzero,hinj,?_⟩
  intro a f ha
  have hconstant : ∀ {x y : D}, N.vertex.SameCycle x y →
      start n w (label x) = start n w (label y) :=
    fun {x y} h => (PictureSwitch.sameCycle_le_of_apply
      (s := Setoid.ker (start n w ∘ label)) (fun x => (hN.1 x).symm)) h
  let g : {x : D // N.vertex.SameCycle a x} → Outgoing n w f := fun x =>
    ⟨label x.val,(hconstant x.property).symm.trans ha⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply hinj x.val y.val
    · rw [← hconstant x.property,ha]; rfl
    · exact x.property.symm.trans y.property
    · exact congrArg Subtype.val hxy
  exact (Fintype.card_le_of_injective g hg).trans (card_outgoing n w f)

end ConeSkeleton
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PresentationDisk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace LetterPresentation
open IncidenceTemplate MasterGraph
variable (n : ℕ)

lemma freeLetter_mk (a : Alphabet n) : freeLetter n a = FreeGroup.mk [a] := by
  rcases a with ⟨i,b⟩
  cases b <;> rfl

lemma mk_prod (w : List (Alphabet n)) :
    FreeGroup.mk w = (w.map (freeLetter n)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change FreeGroup.mk ([a]++w) = freeLetter n a * (w.map (freeLetter n)).prod
    rw [← FreeGroup.mul_mk,← freeLetter_mk,ih]

def stepLetter {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (s : MasterGraph.Step a b) :
    Alphabet n := if s.forward then l s.field else inverseLetter n (l s.field)

lemma mk_stepLetter {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (s : MasterGraph.Step a b) :
    FreeGroup.mk [stepLetter n l s] = s.value l (freeLetter n) := by
  rw [← freeLetter_mk]
  cases h : s.forward <;> simp [stepLetter,Step.value,h,freeLetter_inv]

def pathWord (l : Field → Alphabet n) : {a b : MasterGraph.Vertex} → MasterGraph.Path a b → List (Alphabet n)
  | _,_,.nil _ => []
  | _,_,.cons s p => stepLetter n l s :: pathWord l p

lemma pathWord_length {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (p : MasterGraph.Path a b) :
    (pathWord n l p).length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih => simp [pathWord,Path.length,ih]

lemma mk_pathWord {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (p : MasterGraph.Path a b) :
    FreeGroup.mk (pathWord n l p) = p.eval l (freeLetter n) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change FreeGroup.mk ([stepLetter n l s] ++ pathWord n l p) = _
    rw [← FreeGroup.mul_mk,mk_stepLetter,ih]
    rfl

def literalSquare (l : Field → Alphabet n) (τ : TwoPath) : List (Alphabet n) :=
  [stepLetter n l (first τ), stepLetter n l (second τ), l (.inr (τ,0)), l (.inr (τ,1))]

lemma mk_literalSquare (l : Field → Alphabet n) (τ : TwoPath) :
    FreeGroup.mk (literalSquare n l τ) = squareWord l (freeLetter n) τ := by
  rw [mk_prod]
  simp only [literalSquare,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [freeLetter_mk,freeLetter_mk,mk_stepLetter,mk_stepLetter]
  simp only [squareWord,mul_assoc]

variable (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Literal boundaries, retaining every side index of its graph walk or row.
The arbitrary fan/top walks will later be reduced to a finite list of defining
cycles; the disk theorem here has no area estimate. -/
inductive WordRelator : List (Alphabet n) → Prop
  | fan (l : Field → Alphabet n) (i : Fin 7)
      (present : w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v)
      (fields : p.fields.toFinset ⊆ rowSupport (.inl i)) : WordRelator (pathWord n l p)
  | top (l : Field → Alphabet n)
      (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
      (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
      (v : MasterGraph.Vertex) (p : MasterGraph.Path v v) (core : p.IsCore) :
      WordRelator (pathWord n l p)
  | square (l : Field → Alphabet n) (τ : TwoPath)
      (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
      WordRelator (literalSquare n l τ)
  | six (x : Fin 6 → Alphabet n) (present : d x = true) : WordRelator (List.ofFn x)

lemma mk_ofFn (x : Fin 6 → Alphabet n) :
    FreeGroup.mk (List.ofFn x) = (List.ofFn (freeLetter n ∘ x)).prod := by
  rw [mk_prod,List.map_ofFn]

lemma wordRelator_image : FreeGroup.mk '' WordRelator n w d = Relator n w d := by
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    cases hv with
    | fan l i present v p fields =>
      rw [mk_pathWord]
      exact Relator.fan l i present v p fields
    | top l present fans v p core =>
      rw [mk_pathWord]
      exact Relator.top l present fans v p core
    | square l τ present =>
      rw [mk_literalSquare]
      exact Relator.square l τ present
    | six x present =>
      rw [mk_ofFn]
      exact Relator.six x present
  · intro hg
    cases hg with
    | fan l i present v p fields =>
      exact ⟨_,WordRelator.fan l i present v p fields,mk_pathWord n l p⟩
    | top l present fans v p core =>
      exact ⟨_,WordRelator.top l present fans v p core,mk_pathWord n l p⟩
    | square l τ present =>
      exact ⟨_,WordRelator.square l τ present,mk_literalSquare n l τ⟩
    | six x present => exact ⟨_,WordRelator.six x present,mk_ofFn n x⟩

/-- Every null literal letter word has a finite disk derivation over the
actual included fan/top/decorations, with free cancellations accounted for at
zero cost. This is the algebraic part of source diagram:existence. -/
theorem null_word_disk (z : List (Alphabet n))
    (hz : PresentedGroup.mk (Relator n w d) (FreeGroup.mk z) = 1) :
    ∃ a, WordPictures.Homotopy (WordRelator n w d) z [] a := by
  apply WordPictures.existence z
  rwa [wordRelator_image]

end LetterPresentation
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeGraph
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

abbrev CoreRow := IncidenceTemplate.Edge → Alphabet n

def extendCore (a : CoreRow n) : Field → Alphabet n
  | .inl e => a e
  | .inr _ => (0,true)

/-- Only the 32 actual top fields index a top occurrence. Decorations are NOT
extra coordinates indexing redundant copies of a top cone. -/
abbrev Top := {a : CoreRow n //
  w (TableModel.row rowSupport (extendCore n a) (.inr (.inl ()))) = true ∧
  ∀ i : Fin 7, w (TableModel.row rowSupport (extendCore n a) (.inl i)) = true}

def slot (a : Top n w) (i : Fin 7) : Fan n w :=
  ⟨⟨i,fun f => extendCore n a.val f.val⟩,a.property.2 i⟩

lemma slot_type (a : Top n w) (i : Fin 7) : (slot n w a i).val.1 = i := rfl

lemma top_row_injective : Function.Injective
    (fun a : CoreRow n => TableModel.row rowSupport (extendCore n a) (.inr (.inl ()))) := by
  intro a b he
  funext e
  have hh := Sigma.mk.inj he
  have hh' : (fun f : rowSupport (.inr (.inl ())) => extendCore n a f.val) =
      (fun f : rowSupport (.inr (.inl ())) => extendCore n b f.val) := eq_of_heq hh.2
  exact congrFun hh' ⟨.inl e,by simp [rowSupport]⟩

def letterDart (a : Alphabet n) : Dart n w := (.inl a.1,a.2)

lemma rev_rev (l : Dart n w) : rev n w (rev n w l) = l := by
  rcases l with ⟨e,b⟩; cases b <;> rfl

lemma rev_letter (a : Alphabet n) : rev n w (letterDart n w a) =
    letterDart n w (inverseLetter n a) := rfl

lemma start_letter (a : Alphabet n) : start n w (letterDart n w a) = .inl () := by
  rcases a with ⟨e,b⟩; cases b <;> rfl

def macroVertex (a : Top n w) : MacroGraph.Vertex → Vertex n w
  | .inl (.inl i) => .inr (slot n w a i)
  | _ => .inl ()

def loose : IncidenceTemplate.Edge := ⟨(3,4),by decide⟩

/-- The literal map of the subdivided incidence graph from source02:72--79.
The exceptional two-edge path is radial X_D followed by the loose letter. -/
def macroStep (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) : Dart n w := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact (.inr ⟨slot n w a i,⟨.inr m,h⟩⟩,true)
  · have hi : i = 3 := h
    subst i
    exact (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,true)
  · exact (.inr ⟨slot n w a j,⟨.inr l,h⟩⟩,false)
  · exact h.elim
  · exact rev n w (letterDart n w (a.val loose))
  · have hj : j = 3 := h
    subst j
    exact (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,false)
  · exact letterDart n w (a.val loose)
  · exact h.elim

lemma macroStep_start (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    start n w (macroStep n w a h) = macroVertex n w a u := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · rfl
  · have hi : i = 3 := h; subst i; rfl
  · rfl
  · exact h.elim
  · exact start_letter n w (inverseLetter n (a.val loose))
  · have hj : j = 3 := h; subst j; rfl
  · exact start_letter n w _
  · exact h.elim

lemma macroStep_reverse (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    macroStep n w a (MacroGraph.adjacent_symm h) = rev n w (macroStep n w a h) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · rfl
  · have hi : i = 3 := h; subst i; rfl
  · rfl
  · exact h.elim
  · exact (rev_rev n w _).symm
  · have hj : j = 3 := h; subst j; rfl
  · rfl
  · exact h.elim

lemma macroStep_end (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    start n w (rev n w (macroStep n w a h)) = macroVertex n w a v := by
  rw [← macroStep_reverse]
  exact macroStep_start n w a _

/-- Each fan triangle retains its original edge field and BOTH distinct
radial ports, independently of repetitions in the assigned generator row. -/
abbrev FanTriangle := Σ b : Fan n w, {e : IncidenceTemplate.Edge // e ∈ fan b.val.1}

def fanLetter (f : FanTriangle n w) : Alphabet n :=
  f.1.val.2 ⟨.inl f.2.val,by simp [rowSupport]⟩

def fanLeft (f : FanTriangle n w) : FanVertex f.1.val.1 :=
  ⟨.inl f.2.val.val.1,(edge_fan_vertices _ _ f.2.property).1⟩
def fanRight (f : FanTriangle n w) : FanVertex f.1.val.1 :=
  ⟨.inr f.2.val.val.2,(edge_fan_vertices _ _ f.2.property).2⟩

def fanSide (f : FanTriangle n w) : Fin 3 → Dart n w :=
  ![(.inr ⟨f.1,fanLeft n w f⟩,true),letterDart n w (fanLetter n w f),
    (.inr ⟨f.1,fanRight n w f⟩,false)]

lemma fanSide_closed (f : FanTriangle n w) (i : Fin 3) :
    start n w (fanSide n w f (finRotate 3 i)) = start n w (rev n w (fanSide n w f i)) := by
  fin_cases i
  · exact start_letter n w _
  · exact (start_letter n w (inverseLetter n (fanLetter n w f))).symm
  · rfl

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeCellTarget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

abbrev TopPolygon := Top n w × ConeWalks.Circuit MacroGraph.graph
abbrev Square := Σ τ : TwoPath,
  {r : rowSupport (.inr (.inr τ)) → Alphabet n // w ⟨.inr (.inr τ),r⟩ = true}
abbrev Six := {r : Fin 6 → Alphabet n // d r = true}

/-- Only actual positions index rows; this extension is a device for reading
an oriented word and cannot introduce duplicate row occurrences. -/
def extendRow (r : Row) (l : rowSupport r → Alphabet n) : Field → Alphabet n :=
  fun f => if h : f ∈ rowSupport r then l ⟨f,h⟩ else (0,true)

lemma row_extend (r : Row) (l : rowSupport r → Alphabet n) :
    TableModel.row rowSupport (extendRow n r l) r = ⟨r,l⟩ := by
  change (⟨r, fun f => extendRow n r l f.val⟩ : TableModel.Entry (A := Alphabet n) rowSupport) = ⟨r,l⟩
  congr 1
  funext f
  simp [extendRow,f.property]

def squareSide (s : Square n w) : Fin 4 → Dart n w :=
  let l := extendRow n (.inr (.inr s.1)) s.2.val
  ![letterDart n w (stepLetter n l (MasterGraph.first s.1)),
    letterDart n w (stepLetter n l (MasterGraph.second s.1)),
    letterDart n w (l (.inr (s.1,0))),letterDart n w (l (.inr (s.1,1)))]

lemma squareSide_start (s : Square n w) (i : Fin 4) :
    start n w (squareSide n w s i) = .inl () := by
  fin_cases i <;> exact start_letter n w _

lemma squareSide_end (s : Square n w) (i : Fin 4) :
    start n w (rev n w (squareSide n w s i)) = .inl () := by
  fin_cases i <;> exact start_letter n w (inverseLetter n _)

def topSide (a : TopPolygon n w) (i : Fin a.2.2.val.length) : Dart n w :=
  macroStep n w a.1 ((MacroGraph.ofCycle a.2.2.val a.2.2.property).adjacent i)

lemma topSide_closed (a : TopPolygon n w) (i : Fin a.2.2.val.length) :
    start n w (topSide n w a (finRotate _ i)) = start n w (rev n w (topSide n w a i)) := by
  rw [topSide,macroStep_start,topSide,macroStep_end]
  rfl

/-- The three actual kinds of faces AFTER radial top triangles have been
assembled and the closed macro walks split into simple cycles. Such assembly
and its genus preservation are separate obligations, not fields here. -/
abbrev Cell := FanTriangle n w ⊕ (TopPolygon n w ⊕ (Square n w ⊕ Six n d))

def size : Cell n w d → ℕ
  | .inl _ => 3
  | .inr (.inl a) => a.2.2.val.length
  | .inr (.inr (.inl _)) => 4
  | .inr (.inr (.inr _)) => 6

def side : (c : Cell n w d) → Fin (size n w d c) → Dart n w
  | .inl f => fanSide n w f
  | .inr (.inl a) => topSide n w a
  | .inr (.inr (.inl s)) => squareSide n w s
  | .inr (.inr (.inr s)) => fun i => letterDart n w (s.val i)

lemma size_positive (c : Cell n w d) : 0 < size n w d c := by
  rcases c with f | (a | (s | s))
  · change 0 < 3; decide
  · exact lt_of_lt_of_le (by decide : 0 < 3) a.2.2.property.three_le_length
  · change 0 < 4; decide
  · change 0 < 6; decide

lemma size_le (c : Cell n w d) : size n w d c ≤ 15 := by
  rcases c with f | (a | (s | s))
  · change 3 ≤ 15; decide
  · exact MacroGraph.cycle_perimeter a.2.2.val a.2.2.property
  · change 4 ≤ 15; decide
  · change 6 ≤ 15; decide

lemma side_closed (c : Cell n w d) (i : Fin (size n w d c)) :
    start n w (side n w d c (finRotate _ i)) = start n w (rev n w (side n w d c i)) := by
  rcases c with f | (a | (s | s))
  · exact fanSide_closed n w f i
  · exact topSide_closed n w a i
  · exact (squareSide_start n w s _).trans (squareSide_end n w s i).symm
  · exact (start_letter n w _).trans (start_letter n w (inverseLetter n _)).symm

def boundary : PictureSwitch.PolygonTarget.Boundary (Cell n w d) (Dart n w) (Vertex n w) where
  size := size n w d
  positive := size_positive n w d
  label := side n w d
  start := start n w
  rev := rev n w
  inv := rev_rev n w
  closed := side_closed n w d

/-- Fully specified indexed oriented boundaries for actual included rows.
This is a concrete instantiation of normal-picture cancellation, not an
abstract diagram carrying the desired fan bound or isoperimetry. -/
def target {A : Type*} [AddCommGroup A] (weight : Cell n w d → A) :=
  (boundary n w d).target weight (isApex n w) (radial n w)

lemma slot_injective (a : Top n w) : Function.Injective (slot n w a) := by
  intro i j h
  exact congrArg (fun b : Fan n w => b.val.1) h

/-- A simple top polygon visits each actual fan occurrence at most once.
Different point types remain different occurrences even if every letter in
their rows has the same value. -/
lemma top_apex_injective (a : TopPolygon n w) (i j : Fin a.2.2.val.length)
    (b : Fan n w) (hi : start n w (topSide n w a i) = .inr b)
    (hj : start n w (topSide n w a j) = .inr b) : i = j := by
  rw [topSide,macroStep_start] at hi hj
  let P := MacroGraph.ofCycle a.2.2.val a.2.2.property
  apply P.injective
  change macroVertex n w a.1 (P.vertex i) = .inr b at hi
  change macroVertex n w a.1 (P.vertex j) = .inr b at hj
  generalize hx : P.vertex i = x at hi ⊢
  generalize hy : P.vertex j = y at hj ⊢
  rcases x with ((p|l)|⟨⟩) <;> rcases y with ((q|m)|⟨⟩) <;>
    simp only [macroVertex,Sum.inl_ne_inr] at hi hj
  exact congrArg MacroGraph.point (slot_injective n w a.1 (Sum.inr.inj (hi.trans hj.symm)))

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CoreWordGraph
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.CoreWordGraph
open IncidenceTemplate CoreGeometry MasterGraph LetterPresentation SimpleGraph
variable (S : Finset IncidenceTemplate.Edge)

def adj : CoreGeometry.Vertex → CoreGeometry.Vertex → Prop
  | .inl r,.inr l => ∃ e : IncidenceTemplate.Edge, e.val = (r,l) ∧ e ∈ S
  | .inr l,.inl r => ∃ e : IncidenceTemplate.Edge, e.val = (r,l) ∧ e ∈ S
  | _,_ => False

def graph : SimpleGraph CoreGeometry.Vertex where
  Adj := adj S
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

lemma core_adj {a b : CoreGeometry.Vertex} (h : (graph S).Adj a b) :
    CoreGeometry.Adjacent a b := by
  cases a <;> cases b <;> try exact h.elim
  all_goals
    obtain ⟨e,he,hm⟩ := h
    have hh := e.property
    rw [he] at hh
    exact hh

lemma core_edge_mem {a b : CoreGeometry.Vertex} (h : (graph S).Adj a b) :
    MasterGraph.coreEdge (core_adj S h) ∈ S := by
  cases a <;> cases b <;> try exact h.elim
  all_goals
    have hold := h
    obtain ⟨e,he,hm⟩ := h
    have hh : MasterGraph.coreEdge (core_adj S hold) = e := Subtype.ext he.symm
    rwa [hh]

def projection : MasterGraph.Vertex → CoreGeometry.Vertex
  | .inl x => x
  | .inr _ => .inl 0

lemma oriented_adj {a b : MasterGraph.Vertex} (s : Step a b)
    (e : IncidenceTemplate.Edge) (he : s.field = .inl e) (hm : e ∈ S) :
    (graph S).Adj (projection a) (projection b) := by
  rcases s with ⟨f,o,hh⟩
  dsimp at he
  subst f
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,source,target] at hh
  all_goals rcases hh with ⟨rfl,rfl⟩; exact ⟨e,rfl,hm⟩

def label (n : ℕ) (l : Field → Alphabet n) (e : (graph S).Dart) : Alphabet n :=
  stepLetter n l (coreStep (core_adj S e.adj))

lemma label_rev (n : ℕ) (l : Field → Alphabet n) (e : (graph S).Dart) :
    label S n l e.symm = ((label S n l e).1,!(label S n l e).2) := by
  rcases e with ⟨⟨a,b⟩,h⟩
  cases a <;> cases b <;> try exact h.elim
  all_goals
    dsimp [label,SimpleGraph.Dart.symm,coreStep,stepLetter,Step.pos,Step.neg,inverseLetter] <;>
      simp only [Bool.not_not]

lemma oriented_label (n : ℕ) (l : Field → Alphabet n)
    {a b : MasterGraph.Vertex} (s : Step a b)
    (e : IncidenceTemplate.Edge) (he : s.field = .inl e) (hm : e ∈ S) :
    label S n l ⟨(projection a,projection b),oriented_adj S s e he hm⟩ = stepLetter n l s := by
  rcases s with ⟨f,o,hh⟩
  dsimp at he
  subst f
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,source,target] at hh
  all_goals rcases hh with ⟨rfl,rfl⟩; rfl

abbrev Fields {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) : Prop :=
  ∀ f ∈ p.fields, ∃ e : IncidenceTemplate.Edge, f = .inl e ∧ e ∈ S

def path {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    (graph S).Walk (projection a) (projection b) := by
  induction p with
  | nil a => exact .nil
  | cons s p ih =>
    let hh := hp _ List.mem_cons_self
    let e := Classical.choose hh
    exact .cons (oriented_adj S s e (Classical.choose_spec hh).1 (Classical.choose_spec hh).2) (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)))

lemma path_length {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    (path S p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    change (path S p (fun f hf => hp f (List.mem_cons_of_mem _ hf))).length + 1 = p.length + 1
    rw [ih]

lemma path_word (n : ℕ) (l : Field → Alphabet n)
    {a b : MasterGraph.Vertex} (p : MasterGraph.Path a b) (hp : Fields S p) :
    GraphWordFilling.word (label S n l) (path S p hp) = pathWord n l p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    let hh := hp _ List.mem_cons_self
    let ht : Fields S p := fun f hf => hp f (List.mem_cons_of_mem _ hf)
    change label S n l ⟨_,oriented_adj S s (Classical.choose hh)
      (Classical.choose_spec hh).1 (Classical.choose_spec hh).2⟩ ::
      GraphWordFilling.word (label S n l) (path S p ht) = _ :: _
    rw [oriented_label S n l s (Classical.choose hh) (Classical.choose_spec hh).1 (Classical.choose_spec hh).2,ih]

def toMaster : {a b : CoreGeometry.Vertex} → (graph S).Walk a b → MasterGraph.Path (.inl a) (.inl b)
  | _,_,.nil => .nil _
  | _,_,.cons h p => .cons (coreStep (core_adj S h)) (toMaster p)

lemma toMaster_fields {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    Fields S (toMaster S p) := by
  induction p with
  | nil => simp [toMaster,Fields,Path.fields]
  | cons h p ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_,coreStep_field _,core_edge_mem S h⟩
    · exact ih f hf

lemma toMaster_word (n : ℕ) (l : Field → Alphabet n)
    {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    pathWord n l (toMaster S p) = GraphWordFilling.word (label S n l) p := by
  induction p with
  | nil => rfl
  | cons h p ih => change _ :: _ = _ :: _; exact congrArg (List.cons _) ih

lemma cycle_length {a : CoreGeometry.Vertex} (p : (graph S).Walk a a) (hp : p.IsCycle) :
    p.length ≤ 18 := by
  have h := hp.nodup_dropLast_support
  have hd := h.length_le_card
  have hl := p.length_support
  have hd' : p.support.dropLast.length ≤ 18 := by simpa using hd
  simpa using hd'

end HyperbolicObstruction.CoreWordGraph
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FanRoute
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.CoreWordGraph
open IncidenceTemplate CoreGeometry SimpleGraph

def base (i : Fin 7) : Fin 11 := ⟨i.val,lt_trans i.isLt (by decide)⟩
def common (i : Fin 7) : Fin 7 := ![1,2,1,6,2,1,6] i

lemma base_to_port (i l : Fin 7) (h : IsFanVertex i (.inr l)) :
    (graph (fan i)).Adj (.inl (base i)) (.inr l) := by
  have cert : ∀ i l : Fin 7, IsFanVertex i (.inr l) →
      ∃ e : IncidenceTemplate.Edge, e.val = (base i,l) ∧ e ∈ fan i := by decide
  exact cert i l h

lemma common_port (i : Fin 7) : IsFanVertex i (.inr (common i)) := by
  have cert : ∀ i : Fin 7, IsFanVertex i (.inr (common i)) := by decide
  exact cert i

lemma common_to_rep (i : Fin 7) (r : Fin 11) (h : IsFanVertex i (.inl r)) :
    (graph (fan i)).Adj (.inr (common i)) (.inl r) := by
  have cert : ∀ (i : Fin 7) (r : Fin 11), IsFanVertex i (.inl r) →
      ∃ e : IncidenceTemplate.Edge, e.val = (r,common i) ∧ e ∈ fan i := by decide
  exact cert i r h

/-- The source's fixed fan paths, length at most two, in the actual indexed
fan before its edge labels are identified in the bouquet. -/
def fanRoute (i : Fin 7) (v : FanVertex i) : (graph (fan i)).Walk (.inl (base i)) v.val := by
  rcases v with ⟨r|l,h⟩
  · exact .cons (base_to_port i (common i) (common_port i)) (.cons (common_to_rep i r h) .nil)
  · exact .cons (base_to_port i l h) .nil

lemma fanRoute_length (i : Fin 7) (v : FanVertex i) : (fanRoute i v).length ≤ 2 := by
  rcases v with ⟨r|l,h⟩ <;> simp [fanRoute]

/-- Inclusion in the core does not alter the orientation or the literal
random field used by an edge. -/
def inclusion (S : Finset IncidenceTemplate.Edge) : graph S →g graph Finset.univ where
  toFun := id
  map_rel' := by
    intro a b h
    cases a <;> cases b <;> try exact h.elim
    all_goals obtain ⟨e,he,hm⟩ := h; exact ⟨e,he,Finset.mem_univ _⟩

lemma inclusion_label (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l : Field → LetterPresentation.Alphabet n) (e : (graph S).Dart) :
    label Finset.univ n l ((inclusion S).mapDart e) = label S n l e := by
  rcases e with ⟨⟨a,b⟩,h⟩
  cases a <;> cases b <;> try exact h.elim
  all_goals rfl

lemma inclusion_word (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l : Field → LetterPresentation.Alphabet n) {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    GraphWordFilling.word (label Finset.univ n l) (p.map (inclusion S)) =
      GraphWordFilling.word (label S n l) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [SimpleGraph.Walk.map_cons,GraphWordFilling.word_cons,ih]; rfl

end HyperbolicObstruction.CoreWordGraph
end
end

section

end
end

end OAI
end
