-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib

-- SOURCE OAI.Geometry.HyperbolicGroups.Budget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern
open scoped BigOperators

/-- Independent table entry types, with their coordinate supports and critical costs.
The table model of Sections 2 and 4 is a concrete instance. -/
structure Pattern (F R : Type*) [Fintype F] [Fintype R] where
  support : R → Finset F
  cost : R → ℤ
  nonneg : ∀ r, 0 ≤ cost r

variable {F R : Type*} [Fintype F] [Fintype R] [DecidableEq F]

namespace Pattern

def exponent (P : Pattern F R) (W : Finset F) : ℤ :=
  W.card - ∑ r, if P.support r ⊆ W then P.cost r else 0

lemma exponent_submodular (P : Pattern F R) (S T : Finset F) :
    P.exponent (S ∪ T) + P.exponent (S ∩ T) ≤ P.exponent S + P.exponent T := by
  classical
  have hcost : (∑ r, if P.support r ⊆ S then P.cost r else 0) +
      (∑ r, if P.support r ⊆ T then P.cost r else 0) ≤
      (∑ r, if P.support r ⊆ S ∪ T then P.cost r else 0) +
      (∑ r, if P.support r ⊆ S ∩ T then P.cost r else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases hS : P.support r ⊆ S <;> by_cases hT : P.support r ⊆ T
    · simp [hS, hT, Finset.subset_union_left.trans' hS, Finset.subset_inter hS hT]
    · have hu : P.support r ⊆ S ∪ T := hS.trans Finset.subset_union_left
      have hi : ¬P.support r ⊆ S ∩ T := fun h => hT (h.trans Finset.inter_subset_right)
      simp [hS, hT, hu, hi]
    · have hu : P.support r ⊆ S ∪ T := hT.trans Finset.subset_union_right
      have hi : ¬P.support r ⊆ S ∩ T := fun h => hS (h.trans Finset.inter_subset_left)
      simp [hS, hT, hu, hi]
    · have hi : ¬P.support r ⊆ S ∩ T := fun h => hS (h.trans Finset.inter_subset_left)
      simp only [hS, hT, hi, ite_false, add_zero]
      split_ifs <;> simp [P.nonneg]
  have hc : ((S ∪ T).card : ℤ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  unfold exponent
  linarith

lemma exponent_eq_card (P : Pattern F R) (I : Finset F)
    (hI : ∀ r, ¬P.support r ⊆ I) : P.exponent I = I.card := by
  simp [exponent, hI]

/-- The maximal critical closure in Section 4. The conclusions retain a full
unit integer margin, not merely strictness. -/
theorem critical_closure (P : Pattern F R) (I : Finset F) (e : F)
    (he : e ∉ I) (hI : P.exponent I = I.card)
    (hbudget : ∀ W, I ⊆ W → (I.card : ℤ) ≤ P.exponent W)
    (htest : ∀ W, insert e I ⊆ W → ((insert e I).card : ℤ) ≤ P.exponent W) :
    ∃ U : Finset F, I ⊆ U ∧ P.exponent U = I.card ∧ e ∉ U ∧
      ∀ V : Finset F, V.Nonempty → Disjoint V U →
        1 ≤ P.exponent (U ∪ V) - P.exponent U := by
  classical
  let B : Finset (Finset F) := Finset.univ.filter (fun U => I ⊆ U ∧ P.exponent U = I.card)
  have hmem : I ∈ B := by simp [B, hI]
  obtain ⟨U, hU, hmax⟩ := B.exists_max_image Finset.card ⟨I, hmem⟩
  have hU' : I ⊆ U ∧ P.exponent U = I.card := (Finset.mem_filter.mp hU).2
  refine ⟨U, hU'.1, hU'.2, ?_, ?_⟩
  · intro heU
    have hh := htest U (Finset.insert_subset heU hU'.1)
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, hU'.2] at hh
    omega
  · intro V hV hd
    have hsub : I ⊆ U ∪ V := hU'.1.trans Finset.subset_union_left
    have hb := hbudget (U ∪ V) hsub
    have hne : P.exponent (U ∪ V) ≠ (I.card : ℤ) := by
      intro heq
      have hm : U ∪ V ∈ B := by simp [B, hsub, heq]
      have hm' := hmax (U ∪ V) hm
      have hc : (U ∪ V).card = U.card + V.card :=
        Finset.card_union_of_disjoint hd.symm
      have hv := Finset.card_pos.mpr hV
      omega
    rw [hU'.2]
    omega

end Pattern
end SparsePattern


end HyperbolicObstruction
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StarBudget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern.Pattern
open scoped BigOperators
variable {F R B : Type*} [Fintype F] [Fintype R] [Fintype B] [DecidableEq F]
  (P : SparsePattern.Pattern F R)

/-- Cost of the unconditioned entries of one star branch supported in A∪V. -/
def branchCost (U A V : Finset F) : ℤ :=
  ∑ r, if P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U then P.cost r else 0

/-- Exact critical exponent of a star-coordinate subset. Central coordinates
are counted once, and outside coordinates separately in each branch. -/
def starExponent (U A : Finset F) (V : B → Finset F) : ℤ :=
  P.exponent A + ∑ j, ((V j).card - P.branchCost U A (V j))

lemma branchCost_mono {U A A' V : Finset F} (hA : A ⊆ A') :
    P.branchCost U A V ≤ P.branchCost U A' V := by
  classical
  apply Finset.sum_le_sum
  intro r _
  by_cases h : P.support r ⊆ A ∪ V ∧ ¬P.support r ⊆ U
  · have h' : P.support r ⊆ A' ∪ V ∧ ¬P.support r ⊆ U :=
      ⟨h.1.trans (Finset.union_subset_union_left hA), h.2⟩
    simp [h, h']
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp [P.nonneg]

lemma increment_eq {U V : Finset F} (hd : Disjoint U V) :
    P.exponent (U ∪ V) - P.exponent U = (V.card : ℤ) - P.branchCost U U V := by
  classical
  have hc : ((U ∪ V).card : ℤ) = U.card + V.card := by
    exact_mod_cast Finset.card_union_of_disjoint hd
  have he : (∑ r, if P.support r ⊆ U ∪ V then P.cost r else 0) =
      (∑ r, if P.support r ⊆ U then P.cost r else 0) + P.branchCost U U V := by
    rw [branchCost, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hu : P.support r ⊆ U
    · simp [hu, hu.trans Finset.subset_union_left]
    · simp [hu]
  unfold exponent
  rw [hc, he]
  ring

lemma starExponent_lower {U A : Finset F} {V : B → Finset F} (hA : A ⊆ U)
    (hd : ∀ j, Disjoint U (V j)) :
    P.exponent A + ∑ j, (P.exponent (U ∪ V j) - P.exponent U) ≤ P.starExponent U A V := by
  unfold starExponent
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [P.increment_eq (hd j)]
  exact sub_le_sub_left (P.branchCost_mono hA) _

lemma branchCost_empty {U V : Finset F} (hd : Disjoint U V)
    (hne : ∀ r, (P.support r).Nonempty) :
    P.branchCost U ∅ V = ∑ r, if P.support r ⊆ V then P.cost r else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.empty_union]
  by_cases hv : P.support r ⊆ V
  · have hu : ¬P.support r ⊆ U := by
      intro hu
      obtain ⟨x,hx⟩ := hne r
      exact Finset.disjoint_left.mp hd (hu hx) (hv hx)
    simp [hv, hu]
  · simp [hv]

lemma starExponent_empty {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (hne : ∀ r, (P.support r).Nonempty) :
    P.starExponent U ∅ V = ∑ j, P.exponent (V j) := by
  have hp : P.exponent ∅ = 0 := by
    unfold exponent
    simp only [Finset.card_empty, Nat.cast_zero, Finset.subset_empty]
    have ht (r : R) : P.support r ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hne r)
    simp [ht]
  unfold starExponent
  rw [hp, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [P.branchCost_empty (hd j) hne]
  rfl

/-- Extension overlaps retain at least one full integer of critical margin. -/
lemma extension_margin {U : Finset F} {V : B → Finset F}
    (hd : ∀ j, Disjoint U (V j)) (ha : ∃ j, (V j).Nonempty)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U) :
    1 ≤ ∑ j, ((V j).card - P.branchCost U U (V j)) := by
  classical
  have hnon (j : B) : 0 ≤ (V j).card - P.branchCost U U (V j) := by
    rw [← P.increment_eq (hd j)]
    by_cases hv : (V j).Nonempty
    · exact (gap _ hv (hd j)).trans' (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hv, Finset.union_empty, sub_self]
  obtain ⟨j,hj⟩ := ha
  have hh := gap _ hj (hd j)
  rw [P.increment_eq (hd j)] at hh
  exact hh.trans (Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ j))

/-- The leaf overlap margin, including the separate A=∅ case. The `active`
assumption records that W is a union of supports of shared entries, rather than
an arbitrary nonempty collection of coordinates. -/
theorem leaf_margin {U A : Finset F} {V : B → Finset F} {e : F}
    (hA : A ⊆ U) (hd : ∀ j, Disjoint U (V j))
    (budget : ∀ W : Finset F, (min 2 W.card : ℕ) ≤ P.exponent W)
    (supports : ∀ r, 3 ≤ (P.support r).card)
    (gap : ∀ W, W.Nonempty → Disjoint U W → 1 ≤ P.exponent (U ∪ W) - P.exponent U)
    (active : A = ∅ → (∃ j, (V j).Nonempty) ∧ ∀ j, (V j).Nonempty → 3 ≤ (V j).card) :
    1 ≤ P.starExponent U A V - ∑ j, if e ∈ V j then (1 : ℤ) else 0 := by
  classical
  by_cases hA0 : A = ∅
  · subst A
    have hne : ∀ r, (P.support r).Nonempty := fun r => Finset.card_pos.mp (by have := supports r; omega)
    rw [P.starExponent_empty hd hne, ← Finset.sum_sub_distrib]
    obtain ⟨⟨j,hj⟩, hv⟩ := active rfl
    have hlo (i : B) : 0 ≤ P.exponent (V i) - (if e ∈ V i then 1 else 0) := by
      have hh := budget (V i)
      by_cases hi : (V i).Nonempty
      · have hc := hv i hi
        have hm : min 2 (V i).card = 2 := by omega
        rw [hm] at hh
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hi] at hh ⊢
        simp only [Finset.notMem_empty, ↓reduceIte, sub_zero]
        simpa using hh
    have hc := hv j hj
    have hh := budget (V j)
    have hm : min 2 (V j).card = 2 := by omega
    rw [hm] at hh
    have hone : 1 ≤ P.exponent (V j) - (if e ∈ V j then 1 else 0) := by split_ifs <;> omega
    exact hone.trans (Finset.single_le_sum (fun i _ => hlo i) (Finset.mem_univ j))
  · have hcard : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
    have hb := budget A
    have hone : 1 ≤ P.exponent A := by omega
    have hi (j : B) : (if e ∈ V j then (1 : ℤ) else 0) ≤
        P.exponent (U ∪ V j) - P.exponent U := by
      by_cases hv : (V j).Nonempty
      · have hh := gap _ hv (hd j)
        split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hv]
        simp
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hi j)
    have hl := P.starExponent_lower hA hd
    omega

end SparsePattern.Pattern
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Candidate
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq A]

/-- A convenient subset of the actual fieldwise-injective candidates consists
of globally injective free values avoiding every pinned letter. This is only a
lower bound; the actual candidate set does not prohibit cross-field coincidences. -/
lemma card_lower_of_embeddings (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C) :
    ((Fintype.card A - B.card).descFactorial (Fintype.card V)) ≤ C.card := by
  classical
  have hi : Function.Injective (fun f : V ↪ {a : A // a ∉ B} =>
      (⟨fun v => (f v).val, hC f⟩ : C)) := by
    intro f g h
    apply DFunLike.ext
    intro v
    exact Subtype.ext (congrFun (congrArg Subtype.val h) v)
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_embedding_eq] at hh
  have hb : Fintype.card {a : A // a ∉ B} = Fintype.card A - B.card := by
    simp
  simpa only [hb, Fintype.card_coe] using hh

lemma real_descFactorial_lower (N b v : ℕ) (h : 2 * (b + v) ≤ N) :
    ((N : ℝ) / 2) ^ v ≤ ((N - b).descFactorial v : ℝ) := by
  have hb : b ≤ N := by omega
  have hnv : v ≤ N - b + 1 := by omega
  have hs : (N : ℝ) / 2 ≤ (N - b + 1 - v : ℕ) := by
    rw [Nat.cast_sub hnv, Nat.cast_add, Nat.cast_sub hb]
    push_cast
    have h' : (2 : ℝ) * (b + v) ≤ N := by exact_mod_cast h
    linarith
  exact (pow_le_pow_left₀ (by positivity) hs v).trans
    (by exact_mod_cast (N - b).pow_sub_le_descFactorial v)

lemma card_lower_half (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C)
    (h : 2 * (B.card + Fintype.card V) ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card V ≤ C.card := by
  exact (real_descFactorial_lower _ _ _ h).trans
    (by exact_mod_cast card_lower_of_embeddings C B hC)

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Pinned
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace PinnedAssignments
variable {W F A : Type*} [Fintype W] [Fintype A]
  [DecidableEq W] [DecidableEq F] [DecidableEq A]

abbrev Free (P : Finset W) := {v : W // v ∉ P}

def extend (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) : A :=
  if h : v ∈ P then ξ v else σ ⟨v,h⟩

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_free (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : Free P) :
    extend P ξ σ v.val = σ v := by simp [extend,v.property]

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_pin (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) (h : v ∈ P) :
    extend P ξ σ v = ξ v := by simp [extend,h]

def support (P E : Finset W) : Finset (Free P) := Finset.univ.filter (fun v => v.val ∈ E)

@[simp] lemma mem_support (P E : Finset W) (v : Free P) : v ∈ support P E ↔ v.val ∈ E := by
  simp [support]

lemma card_support (P E : Finset W) : (support P E).card = (E \ P).card := by
  classical
  let e : (support P E) ≃ ↥(E \ P) :=
    { toFun := fun v => ⟨v.val.val,Finset.mem_sdiff.mpr ⟨(mem_support _ _ _).mp v.property,v.val.property⟩⟩
      invFun := fun v => ⟨⟨v.val,(Finset.mem_sdiff.mp v.property).2⟩,
        (mem_support _ _ _).mpr (Finset.mem_sdiff.mp v.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

lemma support_biUnion {S : Type*} [DecidableEq S] (P : Finset W)
    (J : Finset S) (E : S → Finset W) :
    J.biUnion (fun s => support P (E s)) = support P (J.biUnion E) := by
  ext v
  simp

/-- Injectivity is imposed separately on each coordinate field, not globally. -/
def Fieldwise (tag : W → F) (σ : W → A) : Prop :=
  ∀ v w, tag v = tag w → σ v = σ w → v = w

instance (tag : W → F) (σ : W → A) : Decidable (Fieldwise tag σ) :=
  inferInstanceAs (Decidable (∀ v w, tag v = tag w → σ v = σ w → v = w))

def PinFieldwise (tag : W → F) (P : Finset W) (ξ : W → A) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, tag v = tag w → ξ v = ξ w → v = w

def candidates (tag : W → F) (P : Finset W) (ξ : W → A) : Finset (Free P → A) :=
  Finset.univ.filter (fun σ => Fieldwise tag (extend P ξ σ))

lemma embedding_mem (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ)
    (f : Free P ↪ {a : A // a ∉ P.image ξ}) :
    (fun v => (f v).val) ∈ candidates tag P ξ := by
  classical
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v w ht he
  by_cases hv : v ∈ P <;> by_cases hw : w ∈ P
  · exact hξ v hv w hw ht (by simpa [extend,hv,hw] using he)
  · have hh : ξ v = (f ⟨w,hw⟩).val := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨w,hw⟩).property (hh ▸ Finset.mem_image_of_mem ξ hv))
  · have hh : (f ⟨v,hv⟩).val = ξ w := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨v,hv⟩).property (hh.symm ▸ Finset.mem_image_of_mem ξ hw))
  · have hh : f ⟨v,hv⟩ = f ⟨w,hw⟩ := Subtype.ext (by simpa [extend,hv,hw] using he)
    exact congrArg Subtype.val (f.injective hh)

lemma candidates_lower (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ) (hN : 4 * Fintype.card W ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card (Free P) ≤ (candidates tag P ξ).card := by
  apply BernoulliCandidates.card_lower_half _ (P.image ξ) (embedding_mem tag P ξ hξ)
  have h₁ := Finset.card_image_le (s := P) (f := ξ)
  have h₂ := Finset.card_le_univ P
  have h₃ := Fintype.card_subtype_le (fun v : W => v ∉ P)
  change Fintype.card (Free P) ≤ Fintype.card W at h₃
  omega

omit [Fintype A] [DecidableEq W] [DecidableEq F] [DecidableEq A] in
lemma permutations (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    ∃ π : F → Equiv.Perm A, ∀ v ∈ P, π (tag v) (ξ v) = ζ v := by
  classical
  have h (f : F) : ∃ π : Equiv.Perm A, ∀ v : {v : P // tag v.val = f},
      π (ξ v.val.val) = ζ v.val.val := by
    apply Equiv.Perm.exists_extending_pair
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hξ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hζ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
  choose π hπ using h
  exact ⟨π,fun v hv => hπ (tag v) ⟨⟨v,hv⟩,rfl⟩⟩

lemma card_candidates_eq (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    (candidates tag P ξ).card = (candidates tag P ζ).card := by
  classical
  obtain ⟨π,hπ⟩ := permutations tag P ξ ζ hξ hζ
  let e : (Free P → A) ≃ (Free P → A) := Equiv.piCongrRight (fun v => π (tag v.val))
  have hext (σ : Free P → A) (v : W) : extend P ζ (e σ) v = π (tag v) (extend P ξ σ v) := by
    by_cases hv : v ∈ P
    · simp [extend,hv,hπ v hv]
    · simp [extend,hv,e]
  have hm (σ : Free P → A) : e σ ∈ candidates tag P ζ ↔ σ ∈ candidates tag P ξ := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h v w ht hvw
      apply h v w ht
      simp only [hext, ht, hvw]
    · intro h v w ht hvw
      rw [hext,hext,ht] at hvw
      exact h v w ht ((π (tag w)).injective hvw)
  let ec : (candidates tag P ξ) ≃ (candidates tag P ζ) :=
    { toFun := fun σ => ⟨e σ.val,(hm σ.val).mpr σ.property⟩
      invFun := fun τ => ⟨e.symm τ.val,(hm (e.symm τ.val)).mp (by simp [τ.property])⟩
      left_inv := fun σ => Subtype.ext (e.symm_apply_apply σ.val)
      right_inv := fun τ => Subtype.ext (e.apply_symm_apply τ.val) }
  simpa only [Fintype.card_coe] using Fintype.card_congr ec

end PinnedAssignments


end HyperbolicObstruction
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PermSwitch
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]

/-- Cutting a cyclic vertex-link immediately before two distinct corners
splits it into exactly the displayed two cyclic lists. Singleton cycles are
retained: they are genuine vertex instances, even though their permutation
is the identity. -/
theorem split_list (a b : D) (l m : List D)
    (h : (a :: l ++ b :: m).Nodup) :
    swap a b * (a :: l ++ b :: m).formPerm =
      (a :: l).formPerm * (b :: m).formPerm := by
  induction l generalizing a with
  | nil => simp [List.formPerm_cons_cons,← mul_assoc]
  | cons x l ih =>
    have hab : a ≠ b := by
      intro he; exact (List.nodup_cons.mp h).1 (by simp [he])
    have hxb : x ≠ b := by
      have hx := (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
      intro he; exact hx (by simp [he])
    have hs : swap a b * swap a x = swap a x * swap x b := by
      ext z
      simp [swap_apply_def]
      split_ifs <;> subst_vars <;> simp_all
    change swap a b * (a :: x :: (l ++ b :: m)).formPerm = _
    have hi := ih x (List.nodup_cons.mp h).2
    simp only [List.cons_append] at hi
    rw [List.formPerm_cons_cons, ← mul_assoc, hs, mul_assoc, hi,
      ← mul_assoc, ← List.formPerm_cons_cons]

section Finite
variable [Fintype D]

/-- Number of darts minus number of vertex cycles, including singleton cycles.
The integer form avoids artificial truncated-subtraction side conditions. -/
def defect (p : Perm D) : ℤ := p.support.card - p.cycleType.card

def cycles (p : Perm D) : ℤ := Fintype.card D - defect p

lemma defect_disjoint {p q : Perm D} (h : p.Disjoint q) :
    defect (p * q) = defect p + defect q := by
  simp only [defect,h.card_support_mul,h.cycleType_mul,Multiset.card_add,Nat.cast_add]
  ring

lemma defect_list (a : D) (l : List D) (h : (a :: l).Nodup) :
    defect (a :: l).formPerm = l.length := by
  cases l with
  | nil => simp [defect]
  | cons b l =>
    have hl : 2 ≤ (a :: b :: l).length := by simp
    have hc := List.isCycle_formPerm h hl
    have hs := List.support_formPerm_of_nodup (a :: b :: l) h (by
      intro x he; have := congrArg List.length he; simp at this)
    rw [defect,hc.cycleType,hs,List.toFinset_card_of_nodup h]
    simp

omit [Fintype D] in
lemma disjoint_lists (l m : List D) (h : l.Disjoint m) :
    l.formPerm.Disjoint m.formPerm := by
  apply disjoint_iff_eq_or_eq.mpr
  intro x
  by_cases hx : x ∈ l
  · right
    exact List.formPerm_apply_of_notMem (fun hm => h hx hm)
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

lemma defect_split_list (a b : D) (l m : List D)
    (h : (a :: l ++ b :: m).Nodup) :
    defect (swap a b * (a :: l ++ b :: m).formPerm) + 1 =
      defect (a :: l ++ b :: m).formPerm := by
  have hs : ((a::l) ++ (b::m)).Nodup := h
  have hd : (a::l).Disjoint (b::m) := by
    intro x hx hm
    exact (List.nodup_append.mp hs).2.2 x hx x hm rfl
  rw [split_list a b l m h,defect_disjoint (disjoint_lists _ _ hd),
    defect_list a l hs.of_append_left,defect_list b m hs.of_append_right]
  have ho := defect_list a (l ++ b :: m) (by simpa only [List.cons_append] using h)
  simp only [List.cons_append] at ⊢
  rw [ho]
  simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

lemma remainder_disjoint (p : Perm D) (a : D) :
    (p.cycleOf a).Disjoint ((p.cycleOf a)⁻¹ * p) := by
  apply disjoint_iff_eq_or_eq.mpr
  intro x
  by_cases hx : p.SameCycle a x
  · right
    have he : p.cycleOf a x = p x := by simp [cycleOf_apply,hx]
    change (p.cycleOf a).symm (p x) = x
    rw [← he]
    exact (p.cycleOf a).symm_apply_apply x
  · left
    simp [cycleOf_apply,hx]

/-- A transposition between two corners of one vertex splits that vertex.
This includes the extremal cut creating one or two valence-one vertices. -/
theorem cycles_split (p : Perm D) {a b : D} (hab : a ≠ b)
    (hsame : p.SameCycle a b) : cycles (swap a b * p) = cycles p + 1 := by
  have ha : a ∈ p.support := by
    apply mem_support.mpr
    intro h
    exact hab (hsame.eq_of_left h)
  have hb : b ∈ p.toList a := mem_toList_iff.mpr ⟨hsame,ha⟩
  obtain ⟨l,hl⟩ : ∃ l, p.toList a = a :: l := by
    have hn := p.length_toList_pos_of_mem_support a ha
    cases ht : p.toList a with
    | nil => simp [ht] at hn
    | cons x l =>
      have hx := p.toList_getElem_zero a ha
      simp only [ht,List.getElem_cons_zero] at hx
      exact ⟨l,by simp only [hx]⟩
  have hbl : b ∈ l := by simpa only [hl,List.mem_cons,hab.symm,false_or] using hb
  obtain ⟨l₁,l₂,he⟩ := List.mem_iff_append.mp hbl
  subst l
  have hc : p.cycleOf a = (a :: l₁ ++ b :: l₂).formPerm := by
    rw [← p.formPerm_toList a,hl]
    rfl
  have hn : (a :: l₁ ++ b :: l₂).Nodup := by
    have := p.nodup_toList a
    simpa only [hl,List.cons_append] using this
  have hd := remainder_disjoint p a
  have hh : (swap a b).Disjoint ((p.cycleOf a)⁻¹ * p) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases hx : x = a ∨ x = b
    · right
      have hxm : x ∈ (p.cycleOf a).support := by
        rcases hx with rfl | rfl
        · exact mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl,ha⟩
        · exact mem_support_cycleOf_iff.mpr ⟨hsame,ha⟩
      exact (disjoint_iff_eq_or_eq.mp hd x).resolve_left (mem_support.mp hxm)
    · left
      exact swap_apply_of_ne_of_ne (by tauto) (by tauto)
  have hnew := hh.mul_left hd
  have hfac : p.cycleOf a * ((p.cycleOf a)⁻¹ * p) = p := by group
  have heq : swap a b * p = (swap a b * p.cycleOf a) * ((p.cycleOf a)⁻¹ * p) := by
    rw [mul_assoc,hfac]
  have ho := defect_disjoint hd
  have hs := defect_split_list a b l₁ l₂ hn
  rw [← hc] at hs
  rw [hfac] at ho
  unfold cycles
  rw [heq,defect_disjoint hnew]
  omega

/-- A cut between two different vertex cycles joins them. The finite
intersection argument handles fixed points without excluding empty links. -/
lemma sameCycle_after_swap (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : (swap a b * p).SameCycle a b := by
  by_contra hn
  let q := swap a b * p
  have hab : a ≠ b := fun he => h (he.sameCycle p)
  have hp : ∀ x, p.SameCycle a x ∧ q.SameCycle a x →
      p x ≠ a ∧ p x ≠ b ∧ q x = p x := by
    intro x hx
    have hb : p x ≠ b := fun he => h (he ▸ hx.1.apply_right)
    have ha : p x ≠ a := by
      intro he
      have hh := hx.2.apply_right
      have heq : q x = b := by simp [q,mul_apply,he]
      rw [heq] at hh
      exact hn hh
    exact ⟨ha,hb,by simp [q,mul_apply,swap_apply_of_ne_of_ne ha hb]⟩
  let U := {x : D // p.SameCycle a x ∧ q.SameCycle a x}
  let f : U → U := fun x => ⟨p x.val, x.property.1.apply_right,
    by rw [← (hp x.val x.property).2.2]; exact x.property.2.apply_right⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact p.injective (congrArg Subtype.val he)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hf
  obtain ⟨x,hx⟩ := hsurj ⟨a,SameCycle.rfl,SameCycle.rfl⟩
  exact (hp x.val x.property).1 (congrArg Subtype.val hx)

theorem cycles_merge (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : cycles (swap a b * p) + 1 = cycles p := by
  have hab : a ≠ b := fun he => h (he.sameCycle p)
  have hs := cycles_split (swap a b * p) hab (sameCycle_after_swap p h)
  simpa only [← mul_assoc,swap_mul_self,one_mul] using hs.symm

/-- Right multiplication cuts the outgoing ends instead of the incoming ends. -/
theorem cycles_split_right (p : Perm D) {a b : D} (hab : a ≠ b)
    (h : p.SameCycle a b) : cycles (p * swap a b) = cycles p + 1 := by
  rw [mul_swap_eq_swap_mul]
  exact cycles_split p (p.injective.ne hab) (h.apply_left.apply_right)

theorem cycles_merge_right (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : cycles (p * swap a b) + 1 = cycles p := by
  rw [mul_swap_eq_swap_mul]
  apply cycles_merge
  simpa only [sameCycle_apply_left,sameCycle_apply_right] using h

lemma cycles_eq_fixed_add (p : Perm D) :
    cycles p = Fintype.card (Function.fixedPoints p) + p.cycleType.card := by
  have hs : p.support.card ≤ Fintype.card D := p.support.card_le_univ
  rw [Equiv.Perm.card_fixedPoints,p.sum_cycleType]
  simp only [cycles,defect,Nat.cast_sub hs]
  ring

omit [DecidableEq D] in
/-- Agreement on a whole old cycle determines the new cycle, in both
 directions. Finiteness is used only to replace integer powers by naturals. -/
lemma sameCycle_agree (p q : Perm D) (x : D)
    (h : ∀ y, p.SameCycle x y → q y = p y) (y : D) :
    q.SameCycle x y ↔ p.SameCycle x y := by
  have hp : ∀ n : ℕ, (q ^ n) x = (p ^ n) x := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ',mul_apply,ih]
      exact h _ (SameCycle.rfl.pow_right)
  constructor <;> intro he
  · obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
    exact ⟨n,by simpa only [zpow_natCast,hp n] using hn⟩
  · obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
    exact ⟨n,by simpa only [zpow_natCast,hp n] using hn⟩

lemma sameCycle_right_swap_away (p : Perm D) {a b x y : D}
    (ha : ¬ p.SameCycle x a) (hb : ¬ p.SameCycle x b) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  apply sameCycle_agree
  intro z hz
  have hza : z ≠ a := fun he => ha (he ▸ hz)
  have hzb : z ≠ b := fun he => hb (he ▸ hz)
  simp only [mul_apply,swap_apply_of_ne_of_ne hza hzb]

lemma notSameCycle_after_split (p : Perm D) {a b : D} (hab : a ≠ b)
    (h : p.SameCycle a b) : ¬ (swap a b * p).SameCycle a b := by
  intro hn
  have h1 := cycles_split p hab h
  have h2 := cycles_split (swap a b * p) hab hn
  simp only [← mul_assoc,swap_mul_self,one_mul] at h2
  omega

end Finite
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureMap
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*}

/-- Oriented polygonal side-pairings (darts are individually indexed sides).
`face` turns around each polygon; `edge` pairs sides with opposite orientation.
Vertices are the cycles of `face * edge`, so no abstract vertex incidences or
Euler changes are supplied as hypotheses. -/
structure PictureMap (D : Type*) where
  face : Perm D
  edge : Perm D
  edge_sq : edge * edge = 1
  edge_ne : ∀ d, edge d ≠ d

namespace PictureMap
variable (M : PictureMap D)

def vertex : Perm D := M.face * M.edge

lemma edge_edge (x : D) : M.edge (M.edge x) = x := by
  have h := congrArg (fun p : Perm D => p x) M.edge_sq
  exact h

variable [DecidableEq D]

/-- Crosswise re-pairing of the two specified outgoing sides. All original
face cycles (hence all original corners and their maps) are unchanged. -/
def switch (a b : D) : PictureMap D where
  face := M.face
  edge := swap a b * M.edge * swap a b
  edge_sq := by
    calc
      _ = swap a b * M.edge * (swap a b * swap a b) * M.edge * swap a b := by group
      _ = swap a b * (M.edge * M.edge) * swap a b := by rw [swap_mul_self,mul_one,mul_assoc (swap a b) M.edge M.edge]
      _ = 1 := by rw [M.edge_sq]; simp
  edge_ne := by
    intro d he
    have hh := congrArg (swap a b) he
    have hz : M.edge (swap a b d) = swap a b d := by
      simpa only [mul_apply,swap_apply_self] using hh
    exact M.edge_ne _ hz

@[simp] lemma switch_face (a b : D) : (M.switch a b).face = M.face := rfl

lemma vertex_switch (a b : D) :
    (M.switch a b).vertex =
      M.vertex * swap (M.edge a) (M.edge b) * swap a b := by
  have he : M.edge * swap (M.edge a) (M.edge b) = swap a b * M.edge := by
    rw [mul_swap_eq_swap_mul,M.edge_edge,M.edge_edge]
  simp only [vertex,switch]
  rw [mul_assoc M.face M.edge,he]
  group

section Finite
variable [Fintype D]

def euler : ℤ := cycles M.vertex + cycles M.face - (Fintype.card D : ℤ) / 2

/-- Exact vertex count under the radial switch in the manuscript. The two
far vertices are either joined, or each original link is split. -/
theorem switch_vertices (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b)) :
    cycles (M.switch a b).vertex = cycles M.vertex +
      if M.vertex.SameCycle (M.edge a) (M.edge b) then 2 else 0 := by
  rw [vertex_switch]
  have hn : (M.vertex * swap (M.edge a) (M.edge b)).SameCycle a b :=
    (sameCycle_right_swap_away M.vertex hfar₁ hfar₂).mpr hv
  rw [cycles_split_right _ hab hn]
  by_cases he : M.vertex.SameCycle (M.edge a) (M.edge b)
  · rw [ite_eq_left he,cycles_split_right _ (M.edge.injective.ne hab) he]
    ring
  · rw [ite_eq_right he]
    have hh := cycles_merge_right M.vertex he
    omega

/-- No appeal to a drawing is used for the Euler change; all faces and edges
are retained, while the exact vertex-cycle computation gives the change. -/
theorem switch_euler (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b)) :
    (M.switch a b).euler = M.euler +
      if M.vertex.SameCycle (M.edge a) (M.edge b) then 2 else 0 := by
  simp only [euler,switch_face,M.switch_vertices a b hab hv hfar₁ hfar₂]
  ring

end Finite
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CycleCount
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

abbrev VertexClasses (p : Perm D) := Quotient (SameCycle.setoid p)
abbrev Classifier (p : Perm D) := Function.fixedPoints p ⊕ p.cycleFactorsFinset

def classify (p : Perm D) (d : D) : Classifier p :=
  if h : p d = d then .inl ⟨d,h⟩ else
    .inr ⟨p.cycleOf d,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

lemma classify_eq_iff (p : Perm D) (a b : D) :
    classify p a = classify p b ↔ p.SameCycle a b := by
  by_cases ha : p a = a
  · constructor
    · intro he
      by_cases hb : p b = b
      · simp only [classify,dite_eq_left ha,dite_eq_left hb,Sum.inl.injEq] at he
        exact (congrArg Subtype.val he).sameCycle p
      · simp only [classify,dite_eq_left ha,dite_eq_right hb,Sum.inl_ne_inr] at he
    · intro he
      have hab := he.eq_of_left ha
      rw [hab]
  · constructor
    · intro he
      by_cases hb : p b = b
      · simp only [classify,dite_eq_right ha,dite_eq_left hb,Sum.inr_ne_inl] at he
      · simp only [classify,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq,Subtype.mk.injEq] at he
        exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr ha) (mem_support.mpr hb)).mpr he
    · intro he
      have hb : p b ≠ b := fun hb => ha (he.apply_eq_self_iff.mpr hb)
      simp only [classify,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq,Subtype.mk.injEq]
      exact he.cycleOf_eq

def classifierMap (p : Perm D) : VertexClasses p → Classifier p :=
  Quotient.lift (classify p) (fun a b h => (classify_eq_iff p a b).mpr h)

lemma classifierMap_bijective (p : Perm D) : Function.Bijective (classifierMap p) := by
  constructor
  · intro a b
    induction a,b using Quotient.inductionOn₂ with
    | h a b =>
      intro he
      exact Quotient.sound ((classify_eq_iff p a b).mp he)
  · intro z
    cases z with
    | inl x =>
      refine ⟨Quotient.mk _ x.val,?_⟩
      change classify p x.val = Sum.inl x
      have hx : p x.val = x.val := x.property
      simp only [classify,dite_eq_left hx]
    | inr c =>
      obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
      have hp : p x ≠ x := mem_support.mp ((mem_cycleFactorsFinset_support_le c.property) hx)
      refine ⟨Quotient.mk _ x,?_⟩
      change classify p x = Sum.inr c
      simp only [classify,dite_eq_right hp,Sum.inr.injEq]
      apply Subtype.ext
      exact ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c c.property x).mpr hx).symm

/-- The numerical cycle count used in the Euler computation equals the actual
finite quotient of side corners by vertex-link connectivity. -/
theorem cycles_eq_card_classes (p : Perm D) :
    cycles p = Nat.card (VertexClasses p) := by
  classical
  let := Fintype.ofFinite (VertexClasses p)
  rw [Nat.card_eq_fintype_card]
  have hc := Fintype.card_congr (Equiv.ofBijective (classifierMap p) (classifierMap_bijective p))
  rw [hc,Fintype.card_sum,Fintype.card_coe,cycles_eq_fixed_add]
  simp [cycleType]

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonSphere
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

variable {D B : Type*}

lemma card_quotient_of_classifier (s : Setoid D) (j : D → B)
    (h : ∀ x y, s x y ↔ j x = j y) (hs : Function.Surjective j) :
    Nat.card (Quotient s) = Nat.card B := by
  have he : s = Setoid.ker j := by ext x y; exact h x y
  rw [he]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective j hs)

lemma cycles_of_classifier [DecidableEq D] [Fintype D] [Fintype B]
    (f : Perm D) (j : D → B) (h : ∀ x y, f.SameCycle x y ↔ j x = j y)
    (hs : Function.Surjective j) : cycles f = Fintype.card B := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier (SameCycle.setoid f) j h hs,Nat.card_eq_fintype_card]


end HyperbolicObstruction.PictureSwitch
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureContact
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X : Type*} [Fintype X] (P : PictureMap X)
variable (selected raw : X → Prop) (hraw : ∀ x, raw (P.edge x) ↔ raw x)

abbrev SelectedSide := {x : X // raw x ∧ selected x}
abbrev InternalSide := {x : X // raw x ∧ selected x ∧ selected (P.edge x)}
abbrev BoundarySide := {x : X // raw x ∧ selected x ∧ ¬selected (P.edge x)}
def number (_P : PictureMap X) (x : X) : Fin (Fintype.card X) := Fintype.equivFin X x
abbrev Contact := {x : X // raw x ∧ selected x ∧ selected (P.edge x) ∧
  P.number x < P.number (P.edge x)}

lemma number_ne (x : X) : P.number x ≠ P.number (P.edge x) := by
  intro h
  exact P.edge_ne x ((Fintype.equivFin X).injective h).symm

def contactSide : P.Contact selected raw ⊕ P.Contact selected raw → P.InternalSide selected raw
  | .inl x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩
  | .inr x => ⟨P.edge x.val,(hraw x.val).mpr x.property.1,x.property.2.2.1,by
      rw [P.edge_edge]; exact x.property.2.1⟩

lemma contactSide_injective : Function.Injective (P.contactSide selected raw hraw) := by
  intro x y he
  have hv := congrArg Subtype.val he
  rcases x with x | x <;> rcases y with y | y <;> dsimp only [contactSide] at hv
  · exact congrArg Sum.inl (Subtype.ext hv)
  · change x.val = P.edge y.val at hv
    have h1 := x.property.2.2.2
    rw [hv,P.edge_edge] at h1
    exact False.elim (not_lt_of_ge (le_of_lt y.property.2.2.2) h1)
  · change P.edge x.val = y.val at hv
    have h1 := y.property.2.2.2
    rw [← hv,P.edge_edge] at h1
    exact False.elim (not_lt_of_ge (le_of_lt x.property.2.2.2) h1)
  · exact congrArg Sum.inr (Subtype.ext (P.edge.injective hv))

lemma contactSide_surjective : Function.Surjective (P.contactSide selected raw hraw) := by
  intro y
  by_cases hh : P.number y.val < P.number (P.edge y.val)
  · exact ⟨.inl ⟨y.val,y.property.1,y.property.2.1,y.property.2.2,hh⟩,rfl⟩
  · have hg : P.number (P.edge y.val) < P.number y.val :=
      lt_of_le_of_ne (le_of_not_gt hh) (P.number_ne y.val).symm
    refine ⟨.inr ⟨P.edge y.val,(hraw y.val).mpr y.property.1,y.property.2.2,?_,?_⟩,?_⟩
    · rw [P.edge_edge]; exact y.property.2.1
    · rw [P.edge_edge]; exact hg
    · apply Subtype.ext; exact P.edge_edge y.val

include hraw in
lemma internal_card : Fintype.card (P.InternalSide selected raw) =
    2 * Fintype.card (P.Contact selected raw) := by
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨P.contactSide_injective selected raw hraw,P.contactSide_surjective selected raw hraw⟩)
  simpa only [Fintype.card_sum,two_mul] using h.symm

def boundaryInternalSide : P.BoundarySide selected raw ⊕ P.InternalSide selected raw →
    SelectedSide selected raw
  | .inl x => ⟨x.val,x.property.1,x.property.2.1⟩
  | .inr x => ⟨x.val,x.property.1,x.property.2.1⟩

omit [Fintype X] in
lemma boundaryInternalSide_bijective : Function.Bijective (P.boundaryInternalSide selected raw) := by
  constructor
  · intro x y he
    have hv := congrArg Subtype.val he
    rcases x with x | x <;> rcases y with y | y <;> dsimp only [boundaryInternalSide] at hv
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact False.elim (x.property.2.2 (by rw [hv]; exact y.property.2.2))
    · exact False.elim (y.property.2.2 (by rw [← hv]; exact x.property.2.2))
    · exact congrArg Sum.inr (Subtype.ext hv)
  · intro x
    by_cases h : selected (P.edge x.val)
    · exact ⟨.inr ⟨x.val,x.property.1,x.property.2,h⟩,rfl⟩
    · exact ⟨.inl ⟨x.val,x.property.1,x.property.2,h⟩,rfl⟩

include hraw in
/-- Exact side counting for an arbitrary selection of faces: each kept
internal pairing uses two selected sides, each boundary side one. -/
theorem boundary_contacts_eq : Fintype.card (P.BoundarySide selected raw) +
    2 * Fintype.card (P.Contact selected raw) = Fintype.card (SelectedSide selected raw) := by
  rw [← P.internal_card selected raw hraw,← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.ofBijective _ (P.boundaryInternalSide_bijective selected raw))

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureVertexBoundary
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X : Type*} (P : PictureMap X)
variable (apex selected : X → Bool) (radial : X → Prop)
variable (hface : ∀ x, selected (P.face x) = selected x)
  (hvertex : ∀ x, apex (P.vertex⁻¹ x) = apex x)
  (hrev : ∀ x, apex x = true → apex (P.edge x) = false)
  (hradial : ∀ x, apex x = true → radial x)
  (hedge : ∀ x, radial (P.edge x) ↔ radial x)

abbrev VertexTransition := {x : X // apex x = true ∧ selected x ≠ selected (P.vertex⁻¹ x)}

def transitionSide (x : P.VertexTransition apex selected) : X :=
  if selected x.val then P.edge (P.vertex⁻¹ x.val) else P.vertex⁻¹ x.val

lemma edge_previous_face (x : X) : P.face (P.edge (P.vertex⁻¹ x)) = x := by
  exact P.vertex.apply_symm_apply x

include hface in
lemma transition_previous_selected (x : X) : selected (P.edge (P.vertex⁻¹ x)) = selected x := by
  rw [← hface (P.edge (P.vertex⁻¹ x)),P.edge_previous_face]

include hface hvertex hradial hedge in
lemma transitionSide_properties (x : P.VertexTransition apex selected) :
    radial (P.transitionSide apex selected x) ∧
      selected (P.transitionSide apex selected x) = true ∧
      selected (P.edge (P.transitionSide apex selected x)) ≠ true := by
  have ha : apex (P.vertex⁻¹ x.val) = true := (hvertex _).trans x.property.1
  have hr : radial (P.vertex⁻¹ x.val) := hradial _ ha
  have he := P.transition_previous_selected selected hface x.val
  have hn := x.property.2
  unfold transitionSide
  cases hs : selected x.val with
  | true =>
    simp only [ite_true]
    refine ⟨(hedge _).mpr hr,he.trans hs,?_⟩
    rw [P.edge_edge]
    exact fun h => hn (hs.trans h.symm)
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have hy : selected (P.vertex⁻¹ x.val) = true := by
      cases hh : selected (P.vertex⁻¹ x.val)
      · exact False.elim (hn (hs.trans hh.symm))
      · rfl
    exact ⟨hr,hy,by rw [he,hs]; decide⟩

include hvertex hrev in
lemma transitionSide_recover (x : P.VertexTransition apex selected) :
    (if apex (P.transitionSide apex selected x) then P.transitionSide apex selected x
      else P.edge (P.transitionSide apex selected x)) = P.vertex⁻¹ x.val := by
  have ha : apex (P.vertex⁻¹ x.val) = true := (hvertex _).trans x.property.1
  have hb := hrev _ ha
  unfold transitionSide
  cases selected x.val <;> simp only [Bool.false_eq_true,ite_true,ite_false,ha,hb,P.edge_edge]

include hvertex hrev in
lemma transitionSide_injective : Function.Injective (P.transitionSide apex selected) := by
  intro x y he
  have h := congrArg (fun z => if apex z then z else P.edge z) he
  rw [P.transitionSide_recover apex selected hvertex hrev,
    P.transitionSide_recover apex selected hvertex hrev] at h
  exact Subtype.ext ((P.vertex⁻¹).injective h)

variable [Fintype X]

include hface hvertex hrev hradial hedge in
/-- Every change of selection at an apex link charges a distinct actual
radial boundary side. The two orientations are handled by the unique apex end. -/
theorem vertex_transitions_le_boundary : Fintype.card (P.VertexTransition apex selected) ≤
    Fintype.card (P.BoundarySide (fun x => selected x = true) radial) := by
  let g : P.VertexTransition apex selected → P.BoundarySide (fun x => selected x = true) radial :=
    fun x => ⟨P.transitionSide apex selected x,
      P.transitionSide_properties apex selected radial hface hvertex hradial hedge x⟩
  apply Fintype.card_le_of_injective g
  intro x y h
  exact P.transitionSide_injective apex selected hvertex hrev (congrArg Subtype.val h)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PicturePartition
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {X I F : Type*} [Fintype X] [Fintype I] [Fintype F]

/-- Oriented side copies cut by a partition. Parallel contacts and self-contacts
remain literal side copies; no underlying-simple-graph collapse is made. -/
abbrev CutSide (P : PictureMap X) (part : X → I) := {x : X // part x ≠ part (P.edge x)}
instance (P : PictureMap X) (part : X → I) : Fintype (CutSide P part) := Fintype.ofFinite _
abbrev CutContact (P : PictureMap X) (part : X → I) :=
  {x : X // part x ≠ part (P.edge x) ∧ P.number x < P.number (P.edge x)}
instance (P : PictureMap X) (part : X → I) : Fintype (CutContact P part) := Fintype.ofFinite _

abbrev PartBoundary (P : PictureMap X) (part : X → I) (i : I) :=
  {x : X // part x = i ∧ part (P.edge x) ≠ i}
instance (P : PictureMap X) (part : X → I) (i : I) : Fintype (PartBoundary P part i) := Fintype.ofFinite _

lemma sum_part_boundary (P : PictureMap X) (part : X → I) :
    (∑ i, Fintype.card (PartBoundary P part i)) = Fintype.card (CutSide P part) := by
  rw [← Fintype.card_sigma]
  apply Fintype.card_congr
  exact {
    toFun := fun p => ⟨p.2.val,fun h => p.2.property.2 (h.symm.trans p.2.property.1)⟩
    invFun := fun x => ⟨part x.val,x.val,rfl,Ne.symm x.property⟩
    left_inv := by rintro ⟨i,x,hx,he⟩; cases hx; rfl
    right_inv := fun _ => rfl }

omit [Fintype I] in
lemma cut_sides_twice (P : PictureMap X) (part : X → I) :
    Fintype.card (CutSide P part) = 2 * Fintype.card (CutContact P part) := by
  let raw := fun x => part x ≠ part (P.edge x)
  have hr : ∀ x, raw (P.edge x) ↔ raw x := by intro x; dsimp only [raw]; rw [P.edge_edge]; exact ne_comm
  have hh := P.boundary_contacts_eq (fun _ => True) raw hr
  have : IsEmpty (P.BoundarySide (fun _ => True) raw) := ⟨fun x => x.property.2.2 trivial⟩
  simp only [Fintype.card_of_isEmpty,Nat.zero_add] at hh
  have h1 : Fintype.card (PictureMap.SelectedSide (fun _ => True) raw) = Fintype.card (CutSide P part) := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => by simp only [and_true,raw])
  have h2 : Fintype.card (P.Contact (fun _ => True) raw) = Fintype.card (CutContact P part) := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => by dsimp only [raw]; simp only [true_and])
  simp only [← Nat.card_eq_fintype_card] at h1 h2 hh ⊢
  rw [h1,h2] at hh
  omega

lemma sum_part_sizes (part : F → I) :
    (∑ i, Fintype.card {x : F // part x = i}) = Fintype.card F := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv part)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ContactCapacity
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
attribute [local instance] Classical.propDecidable
variable {X Y : Type*} [Fintype X] (P : PictureMap X)
variable (selected raw : X → Prop) (hraw : ∀ x, raw (P.edge x) ↔ raw x)
variable (position : X → Y) (p : Y)

abbrev IncidentContact := {e : P.Contact selected raw // position e.val = p ∨ position (P.edge e.val) = p}
abbrev PositionSide := {x : SelectedSide selected raw // position x.val = p}

def contactEnd (e : P.IncidentContact selected raw position p) :
    P.Contact selected raw ⊕ P.Contact selected raw :=
  if position e.val.val = p then .inl e.val else .inr e.val

lemma contactEnd_position (e : P.IncidentContact selected raw position p) :
    position (P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).val = p := by
  unfold contactEnd
  split_ifs with h
  · exact h
  · exact e.property.resolve_left h

lemma contactEnd_injective : Function.Injective (P.contactEnd selected raw position p) := by
  intro e f h
  have hh := congrArg (Sum.elim id id) h
  simp only [contactEnd,apply_ite,Sum.elim_inl,Sum.elim_inr,id_eq,ite_self] at hh
  exact Subtype.ext hh

include hraw in
/-- Contacts charge actual side copies injectively, even if the contact graph
has cycles or parallel edges. This is not a forest assumption. -/
theorem contact_capacity : Fintype.card (P.IncidentContact selected raw position p) ≤
    Fintype.card (PositionSide selected raw position p) := by
  let g : P.IncidentContact selected raw position p → PositionSide selected raw position p := fun e =>
    ⟨⟨(P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).val,
      (P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).property.1,
      (P.contactSide selected raw hraw (P.contactEnd selected raw position p e)).property.2.1⟩,
      P.contactEnd_position selected raw hraw position p e⟩
  apply Fintype.card_le_of_injective g
  intro e f h
  apply P.contactEnd_injective selected raw position p
  apply P.contactSide_injective selected raw hraw
  apply Subtype.ext
  exact congrArg (fun x : PositionSide selected raw position p => x.val.val) h

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativePartition
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
variable (P : PictureMap X) (active : X → Prop) (part : X → I)

/-- One side of a selected INTERIOR fragment. The complement includes the
protected outside, even when its arbitrary partition label agrees. -/
abbrev RelativePartBoundary (i : I) :=
  {x : X // active x ∧ part x = i ∧ ¬ (active (P.edge x) ∧ part (P.edge x) = i)}
instance (i : I) : Fintype (RelativePartBoundary P active part i) := Fintype.ofFinite _

abbrev OutsideContact := {x : X // active x ∧ ¬ active (P.edge x)}
instance : Fintype (OutsideContact P active) := Fintype.ofFinite _

abbrev RelativeCutContact := {x : X // active x ∧ active (P.edge x) ∧
  part x ≠ part (P.edge x) ∧ P.number x < P.number (P.edge x)}
instance : Fintype (RelativeCutContact P active part) := Fintype.ofFinite _

omit [DecidableEq X] in
/-- Exact relative boundary accounting, retaining loops and parallel contacts:
outside contacts occur once, contacts cut between interior parts twice. -/
theorem sum_relative_part_boundary :
    (∑ i, Fintype.card (RelativePartBoundary P active part i)) =
      Fintype.card (OutsideContact P active) +
        2 * Fintype.card (RelativeCutContact P active part) := by
  let raw : X → Prop := fun x => ¬ active x ∨ ¬ active (P.edge x) ∨ part x ≠ part (P.edge x)
  have hr : ∀ x, raw (P.edge x) ↔ raw x := by
    intro x
    dsimp only [raw]
    rw [P.edge_edge]
    tauto
  have h := P.boundary_contacts_eq active raw hr
  have hS : (∑ i, Fintype.card (RelativePartBoundary P active part i)) =
      Fintype.card (PictureMap.SelectedSide active raw) := by
    rw [← Fintype.card_sigma]
    apply Fintype.card_congr
    exact {
      toFun := fun p => ⟨p.2.val,by
        have hx := p.2.property
        dsimp only [raw]
        refine ⟨Or.inr ?_,hx.1⟩
        by_cases he : active (P.edge p.2.val)
        · right
          intro hp
          exact hx.2.2 ⟨he,hp.symm.trans hx.2.1⟩
        · exact Or.inl he⟩
      invFun := fun x => ⟨part x.val,x.val,x.property.2,rfl,by
        have hx := x.property
        dsimp only [raw] at hx
        tauto⟩
      left_inv := by rintro ⟨i,x,hx,hi,he⟩; cases hi; rfl
      right_inv := fun _ => rfl }
  have hB : Fintype.card (P.BoundarySide active raw) =
      Fintype.card (OutsideContact P active) := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    dsimp only [raw]
    tauto
  have hC : Fintype.card (P.Contact active raw) =
      Fintype.card (RelativeCutContact P active part) := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    dsimp only [raw]
    tauto
  simp only [← Nat.card_eq_fintype_card] at hS hB hC h ⊢
  rw [hS,← hB,← hC]
  exact h.symm

/-- Contacts from the interior to an enumerated outside are bounded by its
literal length. Outside-to-outside free boundary folds are NOT counted. -/
theorem outside_contacts_le_length (xs : List X)
    (ha : ∀ x, active x ↔ x ∉ xs) :
    Fintype.card (OutsideContact P active) ≤ xs.length := by
  let j : OutsideContact P active → {x : X // x ∈ xs} := fun x =>
    ⟨P.edge x.val,by
      have hh := x.property.2
      rw [ha] at hh
      exact Classical.not_not.mp hh⟩
  have hj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    exact P.edge.injective (congrArg Subtype.val he)
  have hh := Fintype.card_le_of_injective j hj
  have hc : Fintype.card {x : X // x ∈ xs} = xs.toFinset.card :=
    Fintype.card_of_subtype xs.toFinset (by intro x; exact List.mem_toFinset)
  rw [hc] at hh
  exact hh.trans (List.toFinset_card_le xs)

/-- Source03's summation bound on a disk, before any separator existence or
small-fragment estimate is used. This is a literal finite-side identity. -/
theorem sum_relative_boundary_le (xs : List X)
    (ha : ∀ x, active x ↔ x ∉ xs) :
    (∑ i, Fintype.card (RelativePartBoundary P active part i)) ≤
      xs.length + 2 * Fintype.card (RelativeCutContact P active part) := by
  rw [sum_relative_part_boundary]
  exact Nat.add_le_add_right (outside_contacts_le_length P active xs ha) _

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SetoidGlue
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
attribute [local instance] Classical.propDecidable

/-- Identifying two classes, without making any other identifications. -/
def glue {D : Type*} (s : Setoid D) (a b : D) : Setoid D := by
  classical
  exact Setoid.ker (fun x => if (Quotient.mk s x : Quotient s) = Quotient.mk s b
    then Quotient.mk s a else Quotient.mk s x)

variable {D : Type*} (s : Setoid D) (a b : D)

lemma glue_iff (x y : D) : glue s a b x y ↔
    (if s x b then (Quotient.mk s a : Quotient s) else Quotient.mk s x) =
    (if s y b then (Quotient.mk s a : Quotient s) else Quotient.mk s y) := by
  classical
  change ((if (Quotient.mk s x : Quotient s) = Quotient.mk s b then Quotient.mk s a else Quotient.mk s x) =
    (if (Quotient.mk s y : Quotient s) = Quotient.mk s b then Quotient.mk s a else Quotient.mk s y)) ↔ _
  simp only [Quotient.eq]

lemma le_glue : s ≤ glue s a b := by
  classical
  intro x y h
  rw [glue_iff]
  have ee : (Quotient.mk s x : Quotient s) = Quotient.mk s y := Quotient.sound h
  have hh : s x b ↔ s y b := ⟨fun hx => s.trans' (s.symm' h) hx,fun hy => s.trans' h hy⟩
  simp only [hh,ee]

lemma glue_pair : glue s a b a b := by
  classical
  rw [glue_iff]
  simp

lemma glue_le {t : Setoid D} (hs : s ≤ t) (hab : t a b) : glue s a b ≤ t := by
  classical
  intro x y h
  rw [glue_iff] at h
  split_ifs at h with hx hy hy
  · exact t.trans' (hs hx) (t.symm' (hs hy))
  · exact t.trans' (t.trans' (hs hx) (t.symm' hab)) (hs (Quotient.exact h))
  · exact t.trans' (t.trans' (hs (Quotient.exact h)) hab) (t.symm' (hs hy))
  · exact hs (Quotient.exact h)

lemma glue_eq_of_rel (h : s a b) : glue s a b = s :=
  le_antisymm (glue_le s a b le_rfl h) (le_glue s a b)

lemma glue_monotone {t : Setoid D} (h : s ≤ t) : glue s a b ≤ glue t a b :=
  glue_le s a b (h.trans (le_glue t a b)) (glue_pair t a b)

section Finite
variable [Finite D]

/-- Exactly one component is lost when previously distinct classes are glued. -/
theorem card_glue_of_not_rel (h : ¬ s a b) :
    Nat.card (Quotient (glue s a b)) + 1 = Nat.card (Quotient s) := by
  classical
  let qa : Quotient s := Quotient.mk s a
  let qb : Quotient s := Quotient.mk s b
  have hn : qa ≠ qb := fun he => h (Quotient.exact he)
  let f : D → {q : Quotient s // q ≠ qb} := fun x =>
    ⟨if (Quotient.mk s x : Quotient s) = qb then qa else Quotient.mk s x,
      by split_ifs with hx <;> assumption⟩
  have hf : Function.Surjective f := by
    rintro ⟨q,hq⟩
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    refine ⟨x,Subtype.ext ?_⟩
    exact ite_eq_right hq
  have hk : Setoid.ker f = glue s a b := by
    ext x y
    change (f x = f y) ↔ ((if (Quotient.mk s x : Quotient s) = qb then qa else Quotient.mk s x) =
      (if (Quotient.mk s y : Quotient s) = qb then qa else Quotient.mk s y))
    simp only [f,Subtype.mk.injEq]
  have hc := Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)
  rw [hk] at hc
  rw [hc]
  let := Fintype.ofFinite (Quotient s)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have hpos : 0 < Fintype.card (Quotient s) := Fintype.card_pos_iff.mpr ⟨qa⟩
  simp only [Fintype.card_unique]
  omega

/-- A uniformly phrased count, including the already-related case. -/
theorem card_glue : (Nat.card (Quotient (glue s a b)) : ℤ) =
    Nat.card (Quotient s) - if s a b then 0 else 1 := by
  classical
  by_cases h : s a b
  · rw [glue_eq_of_rel s a b h,ite_eq_left h,sub_zero]
  · rw [ite_eq_right h]
    have hc := card_glue_of_not_rel s a b h
    omega

end Finite
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PermEuler
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] in
lemma sameCycle_le_of_apply {p : Perm D} {s : Setoid D}
    (h : ∀ x, s x (p x)) : SameCycle.setoid p ≤ s := by
  intro a b hab
  obtain ⟨n,rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact s.trans' ih (h _)

lemma sameCycle_swap_le {s : Setoid D} {a b : D} (h : s a b) :
    SameCycle.setoid (swap a b) ≤ s := by
  apply sameCycle_le_of_apply
  intro x
  by_cases ha : x = a
  · subst x; simpa using h
  by_cases hb : x = b
  · subst x; simpa using s.symm' h
  · simp [swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq D] in
lemma sameCycle_mul_le {s : Setoid D} {p q : Perm D}
    (hp : SameCycle.setoid p ≤ s) (hq : SameCycle.setoid q ≤ s) :
    SameCycle.setoid (p*q) ≤ s := by
  apply sameCycle_le_of_apply
  intro x
  exact s.trans' (hq (SameCycle.rfl.apply_right)) (hp (SameCycle.rfl.apply_right))

lemma sameCycle_glue {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s) (a b : D) :
    SameCycle.setoid (p * swap a b) ≤ glue s a b :=
  sameCycle_mul_le (h.trans (le_glue s a b)) (sameCycle_swap_le (glue_pair s a b))

/-- The Euler potential increases by at most one on adjoining a paired side.
If the side joins different components, the face cycles merge and the bound
is an equality. This is the combinatorial source of the genus inequality. -/
lemma potential_step {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (a b : D) :
    cycles (p * swap a b) - 2 * (Nat.card (Quotient (glue s a b)) : ℤ) ≤
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + 1 := by
  rw [card_glue]
  by_cases hs : s a b
  · rw [ite_eq_left hs,sub_zero]
    by_cases hab : a = b
    · subst b
      have he : swap a a = (1 : Perm D) := swap_self a
      rw [he,mul_one]
      omega
    by_cases hp : p.SameCycle a b
    · rw [cycles_split_right p hab hp]
      omega
    · have hc := cycles_merge_right p hp
      omega
  · rw [ite_eq_right hs]
    have hp : ¬ p.SameCycle a b := fun hp => hs (h hp)
    have hc := cycles_merge_right p hp
    omega

/-- Components after adjoining a finite list of side pairings. -/
def joins (s : Setoid D) : List (D × D) → Setoid D
  | [] => s
  | (a,b)::l => joins (glue s a b) l

def swaps (l : List (D × D)) : Perm D := (l.map (fun ab => swap ab.1 ab.2)).prod

omit [DecidableEq D] [Fintype D] in
lemma le_joins (s : Setoid D) (l : List (D × D)) : s ≤ joins s l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons ab l ih => exact (le_glue s ab.1 ab.2).trans (ih _)

omit [DecidableEq D] [Fintype D] in
lemma joins_le (s t : Setoid D) (l : List (D × D)) (hs : s ≤ t)
    (hl : ∀ ab ∈ l, t ab.1 ab.2) : joins s l ≤ t := by
  induction l generalizing s with
  | nil => exact hs
  | cons ab l ih =>
    exact ih _ (glue_le s ab.1 ab.2 hs (hl ab (by simp)))
      (fun cd hc => hl cd (by simp [hc]))

lemma sameCycle_joins {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (l : List (D × D)) : SameCycle.setoid (p * swaps l) ≤ joins s l := by
  induction l generalizing p s with
  | nil => simpa [swaps,joins] using h
  | cons ab l ih =>
    simpa [swaps,joins,← mul_assoc] using ih (sameCycle_glue h ab.1 ab.2)

/-- The full finite combinatorial Euler inequality before identifying the
final components with a particular surface. -/
theorem potential_list {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (l : List (D × D)) :
    cycles (p * swaps l) - 2 * (Nat.card (Quotient (joins s l)) : ℤ) ≤
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + l.length := by
  induction l generalizing p s with
  | nil => simp [swaps,joins]
  | cons ab l ih =>
    have hh := ih (sameCycle_glue h ab.1 ab.2)
    have hs := potential_step h ab.1 ab.2
    simp only [swaps,List.map_cons,List.prod_cons,← mul_assoc,joins] at *
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ColoredApex
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] [Fintype D] in
lemma sameCycle_subtypePerm_iff {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) (a b : Subtype P) :
    (p.subtypePerm hp).SameCycle a b ↔ p.SameCycle a.val b.val := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h := congrArg Subtype.val hn
    simpa only [subtypePerm_zpow,subtypePerm_apply] using h
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    apply Subtype.ext
    simpa only [subtypePerm_zpow,subtypePerm_apply] using hn

namespace PictureMap
variable (c : D → Bool) (M : PictureMap D)

def apexCount : ℕ := Nat.card (Quotient ((SameCycle.setoid M.vertex).comap
  (Subtype.val : {x : D // c x = true} → D)))

def apexPerm (h : ∀ x, c (M.vertex x) = c x) : Perm {x : D // c x = true} :=
  M.vertex.subtypePerm (fun x => by rw [h x])

lemma apexCount_eq (h : ∀ x, c (M.vertex x) = c x) :
    (M.apexCount c : ℤ) = cycles (M.apexPerm c h) := by
  rw [cycles_eq_card_classes]
  congr 1
  apply Nat.card_congr
  exact Quotient.congrRight (fun a b => (sameCycle_subtypePerm_iff M.vertex _ a b).symm)

omit [DecidableEq D] in
lemma color_of_sameCycle (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (hab : M.vertex.SameCycle a b) : c a = c b := by
  exact (sameCycle_le_of_apply (s := Setoid.ker c) (fun x => (h x).symm)) hab

omit [DecidableEq D] in
lemma radial_far {a b : D} (h : ∀ x, c (M.vertex x) = c x)
    (ha : c a = true) (hb : c (M.edge b) = false) :
    ¬ M.vertex.SameCycle a (M.edge b) := by
  intro he
  have hc := M.color_of_sameCycle c h he
  rw [ha,hb] at hc
  exact Bool.noConfusion hc

omit [Fintype D] in
lemma switch_color (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (hab : c a = c b) (hfar : c (M.edge a) = c (M.edge b)) :
    ∀ x, c ((M.switch a b).vertex x) = c x := by
  intro x
  rw [M.vertex_switch]
  simp only [mul_apply,h,Equiv.apply_swap_eq_self hfar,Equiv.apply_swap_eq_self hab]

omit [Fintype D] in
lemma apexPerm_switch (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (ha : c a = true) (hb : c b = true)
    (hfa : c (M.edge a) = false) (hfb : c (M.edge b) = false) :
    (M.switch a b).apexPerm c (M.switch_color c h (ha.trans hb.symm) (hfa.trans hfb.symm)) =
      M.apexPerm c h * swap (⟨a,ha⟩ : {x : D // c x = true}) ⟨b,hb⟩ := by
  ext x
  simp only [apexPerm,subtypePerm_apply,mul_apply]
  rw [M.vertex_switch]
  simp only [mul_apply]
  have hv : (swap (⟨a,ha⟩ : {x : D // c x = true}) ⟨b,hb⟩ x).val = swap a b x.val :=
    (Subtype.val_injective.swap_apply ⟨a,ha⟩ ⟨b,hb⟩ x).symm
  rw [hv]
  have hc : c (swap a b x.val) = true := by
    rw [Equiv.apply_swap_eq_self (ha.trans hb.symm)]
    exact x.property
  have hna : swap a b x.val ≠ M.edge a := by
    intro he; rw [he,hfa] at hc; exact Bool.noConfusion hc
  have hnb : swap a b x.val ≠ M.edge b := by
    intro he; rw [he,hfb] at hc; exact Bool.noConfusion hc
  rw [swap_apply_of_ne_of_ne hna hnb]

/-- The termination measure counts actual apex vertex instances, rather than
all vertices: at each repeated radial-label switch this increases by one. -/
theorem switch_apexCount (h : ∀ x, c (M.vertex x) = c x) {a b : D}
    (hne : a ≠ b) (hv : M.vertex.SameCycle a b)
    (ha : c a = true) (hb : c b = true)
    (hfa : c (M.edge a) = false) (hfb : c (M.edge b) = false) :
    (M.switch a b).apexCount c = M.apexCount c + 1 := by
  have hc : ∀ x, c ((M.switch a b).vertex x) = c x :=
    M.switch_color c h (ha.trans hb.symm) (hfa.trans hfb.symm)
  have hs : (M.apexPerm c h).SameCycle ⟨a,ha⟩ ⟨b,hb⟩ :=
    (sameCycle_subtypePerm_iff M.vertex _ _ _).mpr hv
  have hn : (⟨a,ha⟩ : {x : D // c x = true}) ≠ ⟨b,hb⟩ :=
    fun he => hne (congrArg Subtype.val he)
  have he := cycles_split_right (M.apexPerm c h) hn hs
  rw [← M.apexPerm_switch c h ha hb hfa hfb] at he
  rw [← (M.switch a b).apexCount_eq c hc,← M.apexCount_eq c h] at he
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
