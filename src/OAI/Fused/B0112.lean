-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0064
import OAI.Fused.B0008
import OAI.Fused.B0011

-- SOURCE OAI.Geometry.HyperbolicGroups.PictureGenus
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma sameCycle_after_swap_right (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : (p * swap a b).SameCycle a b := by
  by_contra hn
  have h1 := cycles_merge_right p h
  have h2 := cycles_merge_right (p * swap a b) hn
  simp only [mul_assoc,swap_mul_self,mul_one] at h2
  omega

namespace PictureMap
variable (M : PictureMap D)

lemma components_le_glue_switch (a b : D) :
    M.components ≤ glue (M.switch a b).components a b := by
  let s := glue (M.switch a b).components a b
  have hs : (M.switch a b).components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    exact hs ((M.switch a b).face_le_components SameCycle.rfl.apply_right)
  · intro x
    have hx := hs ((M.switch a b).edge_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    have hh := s.trans' (ht x) (s.trans' hx (ht ((M.switch a b).edge (swap a b x))))
    simpa only [switch,mul_apply,swap_apply_self] using hh

lemma switch_components_le_glue (a b : D) :
    (M.switch a b).components ≤ glue M.components a b := by
  let s := glue M.components a b
  have hs : M.components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply (M.switch a b).components_le
  · intro x
    exact hs (M.face_le_components SameCycle.rfl.apply_right)
  · intro x
    have hx := hs (M.edge_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    exact s.trans' (ht x) (s.trans' hx (ht (M.edge (swap a b x))))

/-- Restoring a single connection between the two new apex instances recovers
exactly the previous surface components. In particular a switch can split
only the affected component, into at most two components. -/
theorem switch_components_glue (a b : D) (hv : M.vertex.SameCycle a b) :
    glue (M.switch a b).components a b = M.components := by
  have hab : M.components a b := M.vertex_le_components hv
  have hnew : (M.switch a b).components ≤ M.components := by
    have h := M.switch_components_le_glue a b
    rwa [glue_eq_of_rel _ _ _ hab] at h
  exact le_antisymm (glue_le _ _ _ hnew hab) (M.components_le_glue_switch a b)

theorem switch_components_card (a b : D) (hv : M.vertex.SameCycle a b) :
    (Nat.card (Quotient (M.switch a b).components) : ℤ) =
      Nat.card (Quotient M.components) +
        if (M.switch a b).components a b then 0 else 1 := by
  have h := card_glue (M.switch a b).components a b
  rw [M.switch_components_glue a b hv] at h
  omega

omit [Fintype D] in
lemma switch_edge_a (a b : D)
    (hfar : ¬ M.vertex.SameCycle a (M.edge b)) :
    (M.switch a b).edge a = M.edge b := by
  have ha : M.edge b ≠ a := fun he => hfar (he.symm.sameCycle M.vertex)
  simp only [switch,mul_apply,swap_apply_left,
    swap_apply_of_ne_of_ne ha (M.edge_ne b)]

omit [Fintype D] in
lemma switch_edge_b (a b : D) (hv : M.vertex.SameCycle a b)
    (hfar : ¬ M.vertex.SameCycle a (M.edge a)) :
    (M.switch a b).edge b = M.edge a := by
  have hb : M.edge a ≠ b := fun he => hfar (he.symm ▸ hv)
  simp only [switch,mul_apply,swap_apply_right,
    swap_apply_of_ne_of_ne (M.edge_ne a) hb]

/-- When the far vertices were distinct, their merged link still joins both
switched edges. Thus no component is split in this case. -/
theorem switch_components_eq_of_far_distinct (a b : D)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b))
    (hne : ¬ M.vertex.SameCycle (M.edge a) (M.edge b)) :
    (M.switch a b).components = M.components := by
  let q := M.vertex * swap (M.edge a) (M.edge b)
  have hq : q.SameCycle (M.edge a) (M.edge b) := sameCycle_after_swap_right _ hne
  have hqab : q.SameCycle a b := (sameCycle_right_swap_away _ hfar₁ hfar₂).mpr hv
  have hqa : ¬ q.SameCycle (M.edge a) a := fun h =>
    hfar₁ ((sameCycle_right_swap_away _ hfar₁ hfar₂).mp h.symm)
  have hqb : ¬ q.SameCycle (M.edge a) b := fun h => hqa (h.trans hqab.symm)
  have hnew : (M.switch a b).vertex.SameCycle (M.edge a) (M.edge b) := by
    rw [M.vertex_switch]
    exact (sameCycle_right_swap_away q hqa hqb).mpr hq
  have ha : (M.switch a b).components a (M.edge b) := by
    rw [← M.switch_edge_a a b hfar₂]
    exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
  have hb : (M.switch a b).components b (M.edge a) := by
    rw [← M.switch_edge_b a b hv hfar₁]
    exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
  have hab : (M.switch a b).components a b :=
    (M.switch a b).components.trans' ha
      ((M.switch a b).components.trans' ((M.switch a b).vertex_le_components hnew.symm)
        ((M.switch a b).components.symm' hb))
  have h := M.switch_components_glue a b hv
  rwa [glue_eq_of_rel _ _ _ hab] at h

/-- Genus-zero preservation under radial-label normalization.
Counts refer to actual permutation cycles and their actual
component quotient; Euler's bound was proved without surface classification. -/
theorem switch_genusZero (hM : M.GenusZero) (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b)) : (M.switch a b).GenusZero := by
  have hE := M.switch_euler a b hab hv hfar₁ hfar₂
  change M.euler = _ at hM
  change (M.switch a b).euler = _
  by_cases hf : M.vertex.SameCycle (M.edge a) (M.edge b)
  · rw [ite_eq_left hf,hM] at hE
    have hC := M.switch_components_card a b hv
    have hbound := (M.switch a b).euler_le
    split_ifs at hC <;> omega
  · rw [ite_eq_right hf,hM] at hE
    rw [M.switch_components_eq_of_far_distinct a b hv hfar₁ hfar₂ hf]
    omega

/-- In the same-far-vertex case there are exactly TWO descendants of the old
component (globally, the component count increases by one). -/
theorem switch_card_of_far_same (hM : M.GenusZero) (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b))
    (hf : M.vertex.SameCycle (M.edge a) (M.edge b)) :
    Nat.card (Quotient (M.switch a b).components) = Nat.card (Quotient M.components) + 1 := by
  have hG := M.switch_genusZero hM a b hab hv hfar₁ hfar₂
  have hE := M.switch_euler a b hab hv hfar₁ hfar₂
  rw [ite_eq_left hf] at hE
  change M.euler = _ at hM
  change (M.switch a b).euler = _ at hG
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


-- SOURCE OAI.Geometry.HyperbolicGroups.MappedPicture
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap

omit [DecidableEq D] [Fintype D] in
@[ext] lemma ext {M N : PictureMap D} (hf : M.face = N.face) (he : M.edge = N.edge) : M = N := by
  cases M
  cases N
  cases hf
  cases he
  rfl

instance : Finite (PictureMap D) :=
  Finite.of_injective (fun M : PictureMap D => (M.face,M.edge))
    (fun _ _ h => PictureMap.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

variable {L V : Type*}

/-- Literal oriented-edge and vertex labels into any target one-skeleton.
The vertex label of a dart is the initial vertex of its oriented edge label.
No filling or normal-form conclusion is included in this compatibility. -/
def Respects (M : PictureMap D) (label : D → L) (start : L → V) (rev : L → L) : Prop :=
  (∀ d, start (label (M.vertex d)) = start (label d)) ∧
    ∀ d, label (M.edge d) = rev (label d)

omit [Fintype D] in
lemma switch_respects {M : PictureMap D} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) {a b : D} (hab : label a = label b) :
    (M.switch a b).Respects label start rev := by
  constructor
  · intro x
    have hfar : start (label (M.edge a)) = start (label (M.edge b)) := by
      rw [hM.2 a,hM.2 b,hab]
    have hnear : start (label a) = start (label b) := congrArg start hab
    rw [M.vertex_switch]
    simp only [mul_apply,hM.1]
    change (start ∘ label) (swap (M.edge a) (M.edge b) (swap a b x)) = (start ∘ label) x
    rw [Equiv.apply_swap_eq_self (v := start ∘ label) hfar,
      Equiv.apply_swap_eq_self (v := start ∘ label) hnear]
  · intro x
    change label (swap a b (M.edge (swap a b x))) = rev (label x)
    rw [Equiv.apply_swap_eq_self hab,hM.2,Equiv.apply_swap_eq_self hab]

/-- A finite normalizing producer for radial labels on actual side-pairings.
The same darts, face cycles and mapped oriented edge labels are retained.
Thus all face maps/lifted face chains remain unchanged. Genus zero is retained
by the checked switch theorem, not assumed of the output.

`radial` is the target incidence fact: every edge starting at an apex ends at
an ordinary vertex. The conclusion says each outgoing radial label occurs
at most once in each actual apex vertex-link cycle. -/
theorem normalize_radial {M : PictureMap D} {label : D → L} {start : L → V} {rev : L → L}
    (isApex : V → Bool) (hM : M.Respects label start rev) (hG : M.GenusZero)
    (radial : ∀ d, isApex (start (label d)) = true →
      isApex (start (rev (label d))) = false) :
    ∃ N : PictureMap D, N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero ∧
      ∀ a b, isApex (start (label a)) = true → N.vertex.SameCycle a b →
        label a = label b → a = b := by
  classical
  let c : D → Bool := fun d => isApex (start (label d))
  let good : PictureMap D → Prop := fun N => N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨rfl,hM,hG⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => N.apexCount c) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  refine ⟨N,hn.1,hn.2.1,hn.2.2,?_⟩
  intro a b ha hv hl
  by_contra hne
  have hc : ∀ x, c (N.vertex x) = c x := fun x => congrArg isApex (hn.2.1.1 x)
  have hb : c b = true := by change isApex (start (label b)) = true; rw [← hl]; exact ha
  have hfa : c (N.edge a) = false := by
    change isApex (start (label (N.edge a))) = false
    rw [hn.2.1.2 a]
    exact radial a ha
  have hfb : c (N.edge b) = false := by
    change isApex (start (label (N.edge b))) = false
    rw [hn.2.1.2 b]
    exact radial b hb
  have hs : good (N.switch a b) := ⟨hn.1,switch_respects hn.2.1 hl,
    N.switch_genusZero hn.2.2 a b hne hv
      (N.radial_far c hc ha hfa) (N.radial_far c hc ha hfb)⟩
  have hmem : N.switch a b ∈ s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]; exact hs
  have hbound := hmax (N.switch a b) hmem
  have hinc := N.switch_apexCount c hc hne hv ha hb hfa hfb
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


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureMapFurther
section
namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]

namespace PictureMap
variable (M : PictureMap D) (P : D → Prop)

/-- A union of whole polygonal components can be kept, discarding the others.
This is a literal restriction of both permutations. -/
def restrict (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    PictureMap (Subtype P) where
  face := M.face.subtypePerm hf
  edge := M.edge.subtypePerm he
  edge_sq := by
    ext x
    exact M.edge_edge x.val
  edge_ne := by
    intro x hx
    exact M.edge_ne x.val (congrArg Subtype.val hx)

omit [Fintype D] in
lemma restrict_vertex (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).vertex = M.vertex.subtypePerm (fun x => (hf (M.edge x)).trans (he x)) := by
  ext x
  rfl

lemma restrict_components (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).components = M.components.comap (Subtype.val : Subtype P → D) := by
  rw [components,restrict_vertex,components]
  have hv : ∀ x, P (M.vertex x) ↔ P x := fun x => (hf (M.edge x)).trans (he x)
  rw [comap_sup_of_invariant _ _ P (invariant_of_sameCycle M.vertex hv)
    (invariant_of_sameCycle M.edge he)]
  congr 1
  · ext x y
    exact sameCycle_subtypePerm_iff M.vertex hv x y
  · ext x y
    exact sameCycle_subtypePerm_iff M.edge he x y

lemma component_invariant (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x)
    {x y : D} (h : M.components x y) : P x ↔ P y := by
  have hh : M.components ≤ Setoid.ker P :=
    M.components_le (fun x => propext (hf x).symm) (fun x => propext (he x).symm)
  exact Iff.of_eq (hh h)

lemma components_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    Nat.card (Quotient M.components) =
      Nat.card (Quotient (M.restrict P hf he).components) +
      Nat.card (Quotient (M.restrict (fun x => ¬ P x)
        (fun x => not_congr (hf x)) (fun x => not_congr (he x))).components) := by
  rw [restrict_components,restrict_components]
  exact card_quotient_split M.components P (M.component_invariant P hf he)

variable [DecidableEq D]

lemma card_darts_even (M : PictureMap D) : ∃ n : ℤ, (Fintype.card D : ℤ) = 2*n := by
  obtain ⟨l,_,hc,_⟩ := involution_pairs M.edge M.edge_sq
  have hs : M.edge.support = Finset.univ := by ext x; simp [mem_support,M.edge_ne]
  rw [hs,Finset.card_univ] at hc
  exact ⟨l.length,by exact_mod_cast hc.symm⟩

/-- The Euler characteristic is additive over actual invariant dart subsets. -/
theorem euler_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    M.euler = (M.restrict P hf he).euler + (M.restrict (fun x => ¬ P x)
      (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler := by
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at hc
  obtain ⟨n,hn⟩ := (M.restrict P hf he).card_darts_even
  obtain ⟨m,hm⟩ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).card_darts_even
  have hv := cycles_subtype_split M.vertex (fun x => (hf (M.edge x)).trans (he x))
  have hface := cycles_subtype_split M.face hf
  simp only [euler]
  rw [M.restrict_vertex P hf he,M.restrict_vertex (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))]
  dsimp only [restrict]
  have hc' : (Fintype.card D : ℤ) = Fintype.card (Subtype P) + Fintype.card {x : D // ¬ P x} := by
    exact_mod_cast hc.symm
  omega

/-- Discarding components of a genus-zero picture preserves genus zero. This
justifies keeping the disk component and deleting sphere components after
crosswise switches, at the level of the actual finite side-pairing. -/
theorem restrict_genusZero (hM : M.GenusZero)
    (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).GenusZero := by
  have hE := M.euler_split P hf he
  have hC := M.components_split P hf he
  have h₁ := (M.restrict P hf he).euler_le
  have h₂ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler_le
  change M.euler = _ at hM
  change (M.restrict P hf he).euler = _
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


-- SOURCE OAI.Geometry.HyperbolicGroups.GeneralSwitch
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace PictureMap
variable (M : PictureMap D)

lemma switch_opposite (a : D) : M.switch a (M.edge a) = M := by
  refine PictureMap.ext (M := M.switch a (M.edge a)) (N := M) rfl ?_
  change swap a (M.edge a) * M.edge * swap a (M.edge a) = M.edge
  rw [mul_assoc,mul_swap_eq_swap_mul M.edge a (M.edge a),M.edge_edge,swap_comm (M.edge a) a]
  rw [← mul_assoc,swap_mul_self,one_mul]

lemma switch_edge_a_of_ne (a b : D) (hn : M.edge b ≠ a) :
    (M.switch a b).edge a = M.edge b := by
  simp only [switch,mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hn (M.edge_ne b)]

lemma switch_edge_b_of_ne (a b : D) (hn : M.edge a ≠ b) :
    (M.switch a b).edge b = M.edge a := by
  simp only [switch,mul_apply,swap_apply_right,swap_apply_of_ne_of_ne (M.edge_ne a) hn]

lemma vertex_switch_order (a b : D) (hne : b ≠ M.edge a) :
    (M.switch a b).vertex = (M.vertex * swap a b) * swap (M.edge a) (M.edge b) := by
  have hab : a ≠ M.edge b := by
    intro he
    apply hne
    rw [he,M.edge_edge]
  have hdis : (swap (M.edge a) (M.edge b)).Disjoint (swap a b) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases ha : x = a
    · subst x
      exact Or.inl (swap_apply_of_ne_of_ne (M.edge_ne a).symm hab)
    by_cases hb : x = b
    · subst x
      exact Or.inl (swap_apply_of_ne_of_ne hne (M.edge_ne b).symm)
    exact Or.inr (swap_apply_of_ne_of_ne ha hb)
  rw [M.vertex_switch,mul_assoc,hdis.commute.eq,← mul_assoc]

variable [Fintype D]

/-- Genus-zero is preserved by ANY cross-pairing of two outgoing edges at a
single actual source vertex, even when some far vertex is the same source
vertex. This includes the switches used in elementary disk cancellation.
The radial case is the disjoint-far-vertices special case. -/
theorem switch_genusZero_general (hM : M.GenusZero) (a b : D)
    (hv : M.vertex.SameCycle a b) : (M.switch a b).GenusZero := by
  by_cases heq : a = b
  · subst b
    have hs : M.switch a a = M := by
      apply PictureMap.ext (M := M.switch a a) (N := M) rfl
      change swap a a * M.edge * swap a a = M.edge
      rw [swap_self]
      change (1 : Perm D) * M.edge * 1 = M.edge
      simp only [one_mul,mul_one]
    rwa [hs]
  by_cases hop : b = M.edge a
  · subst b
    rwa [M.switch_opposite]
  have hba : M.edge a ≠ b := Ne.symm hop
  have hab : M.edge b ≠ a := by
    intro he
    apply hop
    have hh := congrArg M.edge he
    simpa only [M.edge_edge] using hh
  let q := M.vertex * swap a b
  have hq : cycles q = cycles M.vertex + 1 := cycles_split_right _ heq hv
  have hnew := M.vertex_switch_order a b hop
  have hC := M.switch_components_card a b hv
  change M.euler = _ at hM
  change (M.switch a b).euler = _
  by_cases hf : q.SameCycle (M.edge a) (M.edge b)
  · have hc := cycles_split_right q (M.edge.injective.ne heq) hf
    have hE : (M.switch a b).euler = M.euler + 2 := by
      simp only [euler,switch_face,hnew]
      change cycles (q * swap (M.edge a) (M.edge b)) + _ - _ = _
      rw [hc,hq]; ring
    have he := (M.switch a b).euler_le
    split_ifs at hC <;> omega
  · have hc := cycles_merge_right q hf
    have hE : (M.switch a b).euler = M.euler := by
      simp only [euler,switch_face,hnew]
      change cycles (q * swap (M.edge a) (M.edge b)) + _ - _ = _
      omega
    have hf' : (M.switch a b).vertex.SameCycle (M.edge a) (M.edge b) := by
      rw [hnew]
      exact sameCycle_after_swap_right q hf
    have h1 : (M.switch a b).components a (M.edge b) := by
      rw [← M.switch_edge_a_of_ne a b hab]
      exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
    have h2 : (M.switch a b).components b (M.edge a) := by
      rw [← M.switch_edge_b_of_ne a b hba]
      exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
    have hsame : (M.switch a b).components a b :=
      (M.switch a b).components.trans' h1 ((M.switch a b).components.trans'
        ((M.switch a b).vertex_le_components hf'.symm)
        ((M.switch a b).components.symm' h2))
    rw [ite_eq_left hsame] at hC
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


-- SOURCE OAI.Geometry.HyperbolicGroups.DipoleSwitch
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I L V : Type*}
namespace PictureMap

/-- Two oppositely oriented face boundaries, including their particular
cyclic parametrizations. The two occurrences are disjoint, even if the target
cell or some target boundary vertices coincide. -/
structure OppositeFaces (f : Perm D) (q : Perm I) (a b : I → D) : Prop where
  a_inj : Function.Injective a
  b_inj : Function.Injective b
  disjoint : ∀ i j, a i ≠ b j
  a_face : ∀ i, f (a i) = a (q i)
  b_face : ∀ i, f (b (q i)) = b i
  cyclic : ∀ i j, q.SameCycle i j

variable (M : PictureMap D) {q : Perm I} {a b : I → D}

lemma paired_reverse {i : I} (h : M.edge (a i) = b i) : M.edge (b i) = a i := by
  rw [← h,M.edge_edge]

lemma dipole_sameVertex (hF : OppositeFaces M.face q a b) {i : I}
    (hp : M.edge (a i) = b i) :
    M.vertex.SameCycle (a (q i)) (M.edge (b (q i))) := by
  have hy : M.vertex (M.edge (b (q i))) = b i := by
    change M.face (M.edge (M.edge (b (q i)))) = b i
    rw [M.edge_edge,hF.b_face]
  have hx : M.vertex (b i) = a (q i) := by
    change M.face (M.edge (b i)) = a (q i)
    rw [M.paired_reverse hp,hF.a_face]
  have hh : M.vertex.SameCycle (M.edge (b (q i)))
      (M.vertex (M.vertex (M.edge (b (q i))))) := SameCycle.rfl.apply_right.apply_right
  rw [hy,hx] at hh
  exact hh.symm

variable [DecidableEq D]

/-- The elementary cancellation switch pairs the next two boundary sides,
while retaining every already paired side of the two cancellation faces. -/
lemma dipole_switch_pairs (hF : OppositeFaces M.face q a b) (k : I) :
    (M.switch (a k) (M.edge (b k))).edge (a k) = b k ∧
      ∀ j, M.edge (a j) = b j → (M.switch (a k) (M.edge (b k))).edge (a j) = b j := by
  have hnew : (M.switch (a k) (M.edge (b k))).edge (a k) = b k := by
    rw [M.switch_edge_a_of_ne]
    · exact M.edge_edge (b k)
    · rw [M.edge_edge]
      exact (hF.disjoint k k).symm
  refine ⟨hnew,?_⟩
  intro j hj
  by_cases he : j = k
  · simpa only [he] using hnew
  have h₁ : a j ≠ a k := hF.a_inj.ne he
  have h₂ : a j ≠ M.edge (b k) := by
    intro h
    have hh := congrArg M.edge h
    rw [M.edge_edge,hj] at hh
    exact he (hF.b_inj hh)
  have h₃ : b j ≠ a k := (hF.disjoint k j).symm
  have h₄ : b j ≠ M.edge (b k) := by
    intro h
    have hh := congrArg M.edge h
    rw [M.edge_edge,M.paired_reverse hj] at hh
    exact hF.disjoint j k hh
  change swap (a k) (M.edge (b k)) (M.edge (swap (a k) (M.edge (b k)) (a j))) = b j
  rw [swap_apply_of_ne_of_ne h₁ h₂,hj,swap_apply_of_ne_of_ne h₃ h₄]

variable [Fintype D] [Fintype I]

/-- A complete dipole can be separated by finitely many genuine crosswise
side-pairing switches. This is the producer behind cancellation in a minimal
mapped sphere/disk picture. It preserves genus zero, the face permutation and
all original oriented side labels; it does NOT presuppose a normal picture. -/
theorem isolate_dipole (hF : OppositeFaces M.face q a b) (i₀ : I)
    (hseed : M.edge (a i₀) = b i₀) {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hG : M.GenusZero)
    (hinv : ∀ l, rev (rev l) = l) (hop : ∀ i, label (b i) = rev (label (a i))) :
    ∃ N : PictureMap D, N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero ∧
      (∀ i, M.edge (a i) = b i → N.edge (a i) = b i) ∧ ∀ i, N.edge (a i) = b i := by
  classical
  let good : PictureMap D → Prop := fun N => N.face = M.face ∧ N.Respects label start rev ∧
    N.GenusZero ∧ ∀ i, M.edge (a i) = b i → N.edge (a i) = b i
  let paired : PictureMap D → Finset I := fun N => Finset.univ.filter (fun i => N.edge (a i) = b i)
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,hM,hG,fun _ h => h⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => (paired N).card) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  have fn : OppositeFaces N.face q a b := by rw [hn.1]; exact hF
  have hadvance : ∀ i, N.edge (a i) = b i → N.edge (a (q i)) = b (q i) := by
    intro i hi
    by_contra hbad
    let T := N.switch (a (q i)) (N.edge (b (q i)))
    have hl : label (a (q i)) = label (N.edge (b (q i))) := by
      rw [hn.2.1.2,hop,hinv]
    have ht : good T := ⟨hn.1,switch_respects hn.2.1 hl,
      N.switch_genusZero_general hn.2.2.1 _ _ (N.dipole_sameVertex fn hi),
      fun j hj => (N.dipole_switch_pairs fn (q i)).2 j (hn.2.2.2 j hj)⟩
    have hsub : paired N ⊆ paired T := by
      intro j hj
      have hj' : N.edge (a j) = b j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(N.dipole_switch_pairs fn (q i)).2 j hj'⟩
    have hnew : q i ∈ paired T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(N.dipole_switch_pairs fn (q i)).1⟩
    have hold : q i ∉ paired N := by simpa only [paired,Finset.mem_filter,Finset.mem_univ,true_and] using hbad
    have hstrict : paired N ⊂ paired T := lt_of_le_of_ne hsub (fun he => hold (he ▸ hnew))
    have hlt := Finset.card_lt_card hstrict
    have hmem : T ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    have hle := hmax T hmem
    omega
  refine ⟨N,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,?_⟩
  intro i
  obtain ⟨n,rfl⟩ := (hF.cyclic i₀ i).exists_nat_pow_eq
  induction n with
  | zero => simpa only [pow_zero,one_apply] using hn.2.2.2 i₀ hseed
  | succ n ih =>
      rw [pow_succ',mul_apply]
      exact hadvance _ ih

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.DipoleRemove
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I : Type*}
namespace PictureMap

/-- The darts of the two particular face occurrences being cancelled. -/
def InDipole (a b : I → D) (x : D) : Prop := (∃ i, a i = x) ∨ ∃ i, b i = x

namespace OppositeFaces
variable {f : Perm D} {q : Perm I} {a b : I → D} (h : OppositeFaces f q a b)
include h

lemma range_a_invariant (x : D) : (∃ i, a i = f x) ↔ ∃ i, a i = x := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨q.symm i,f.injective ?_⟩
    rw [h.a_face,q.apply_symm_apply]
    exact hi
  · rintro ⟨i,rfl⟩
    exact ⟨q i,(h.a_face i).symm⟩

lemma range_b_invariant (x : D) : (∃ i, b i = f x) ↔ ∃ i, b i = x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨q i,f.injective ((h.b_face i).trans hi)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨q.symm i,by simpa only [q.apply_symm_apply] using (h.b_face (q.symm i)).symm⟩

lemma inDipole_face (x : D) : InDipole a b (f x) ↔ InDipole a b x :=
  or_congr (h.range_a_invariant x) (h.range_b_invariant x)

lemma a_sameCycle [Fintype I] (i j : I) : f.SameCycle (a i) (a j) := by
  have hh : SameCycle.setoid q ≤ (SameCycle.setoid f).comap a := by
    apply sameCycle_le_of_apply
    intro k
    change f.SameCycle (a k) (a (q k))
    rw [← h.a_face]
    exact SameCycle.rfl.apply_right
  exact hh (h.cyclic i j)

lemma b_sameCycle [Fintype I] (i j : I) : f.SameCycle (b i) (b j) := by
  have hh : SameCycle.setoid q ≤ (SameCycle.setoid f).comap b := by
    apply sameCycle_le_of_apply
    intro k
    change f.SameCycle (b k) (b (q k))
    rw [← h.b_face]
    exact SameCycle.rfl.apply_left
  exact hh (h.cyclic i j)

lemma not_sameCycle_ab [Fintype D] (i j : I) : ¬ f.SameCycle (a i) (b j) := by
  intro hab
  have hh := invariant_of_sameCycle (P := fun x => ∃ i, a i = x) f h.range_a_invariant hab
  obtain ⟨k,hk⟩ := hh.mp ⟨i,rfl⟩
  exact h.disjoint k j hk

/-- Exactly the two face classes, not an arbitrary assumed two-cell subset. -/
def dipoleClassesEquiv [Fintype D] [Fintype I] (i₀ : I) : Bool ≃
    Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D)) := by
  let g : Bool → Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D)) :=
    fun t => if t then Quotient.mk _ ⟨b i₀,Or.inr ⟨i₀,rfl⟩⟩ else Quotient.mk _ ⟨a i₀,Or.inl ⟨i₀,rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    cases x <;> cases y
    · rfl
    · exact False.elim (h.not_sameCycle_ab i₀ i₀ (Quotient.exact hxy))
    · exact False.elim (h.not_sameCycle_ab i₀ i₀ (Quotient.exact hxy.symm))
    · rfl
  · intro x
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x.property with ⟨i,hi⟩ | ⟨i,hi⟩
      · refine ⟨false,Quotient.sound ?_⟩
        change f.SameCycle (a i₀) x.val
        rw [← hi]
        exact h.a_sameCycle i₀ i
      · refine ⟨true,Quotient.sound ?_⟩
        change f.SameCycle (b i₀) x.val
        rw [← hi]
        exact h.b_sameCycle i₀ i

lemma cycles_dipole [DecidableEq D] [Fintype D] [Fintype I] (i₀ : I) :
    cycles (f.subtypePerm h.inDipole_face) = 2 := by
  rw [cycles_eq_card_classes]
  have he : Nat.card (Quotient (SameCycle.setoid (f.subtypePerm h.inDipole_face))) =
      Nat.card (Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D))) :=
    Nat.card_congr (Quotient.congrRight (sameCycle_subtypePerm_iff f h.inDipole_face))
  rw [he,← Nat.card_congr (h.dipoleClassesEquiv i₀)]
  norm_num

end OppositeFaces
variable (M : PictureMap D) {q : Perm I} {a b : I → D}

lemma inDipole_edge (hp : ∀ i, M.edge (a i) = b i) (x : D) :
    InDipole a b (M.edge x) ↔ InDipole a b x := by
  have hfwd : ∀ x, InDipole a b x → InDipole a b (M.edge x) := by
    intro x hx
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inr ⟨i,(hp i).symm⟩
    · exact Or.inl ⟨i,(M.paired_reverse (hp i)).symm⟩
  constructor
  · intro hx
    simpa only [M.edge_edge] using hfwd (M.edge x) hx
  · exact hfwd x

/-- Delete the isolated dipole; every unremoved face and dart retains its
original index, and every surviving side pairing is unchanged. -/
def removeDipole (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i) :
    PictureMap {x : D // ¬ InDipole a b x} :=
  M.restrict _ (fun x => not_congr (hF.inDipole_face x)) (fun x => not_congr (M.inDipole_edge hp x))

lemma removeDipole_genusZero [DecidableEq D] [Fintype D]
    (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i)
    (hG : M.GenusZero) : (M.removeDipole hF hp).GenusZero := by
  classical
  convert M.restrict_genusZero (fun x => ¬ InDipole a b x) hG
    (fun x => not_congr (hF.inDipole_face x))
    (fun x => not_congr (M.inDipole_edge hp x)) using 1
  rfl

lemma removeDipole_faces [DecidableEq D] [Fintype D] [Fintype I]
    (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i) (i₀ : I) :
    cycles (M.removeDipole hF hp).face = cycles M.face - 2 := by
  have hh := cycles_subtype_split M.face hF.inDipole_face
  rw [hF.cycles_dipole i₀] at hh
  change cycles (M.face.subtypePerm (fun x => not_congr (hF.inDipole_face x))) = _
  omega

lemma restrict_respects {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (P : D → Prop)
    (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).Respects (label ∘ Subtype.val) start rev := by
  constructor
  · intro x; exact hM.1 x.val
  · intro x; exact hM.2 x.val

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FaceSplice
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

/-- Splicing oriented boundary polygons at their outgoing corners. This is
connected sum at the outside faces when the two corners are in distinct
components; no edge or side map is changed. -/
def splice (a b : D) : PictureMap D where
  face := M.face * swap a b
  edge := M.edge
  edge_sq := M.edge_sq
  edge_ne := M.edge_ne

omit [Fintype D] in
lemma splice_vertex (a b : D) :
    (M.splice a b).vertex = M.vertex * swap (M.edge a) (M.edge b) := by
  rw [vertex,splice,vertex]
  have h : swap a b * M.edge = M.edge * swap (M.edge a) (M.edge b) := by
    rw [mul_swap_eq_swap_mul,M.edge_edge,M.edge_edge]
  rw [mul_assoc,h,← mul_assoc]

lemma splice_components_le (a b : D) :
    (M.splice a b).components ≤ glue M.components a b := by
  let s := glue M.components a b
  have hs : M.components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply (M.splice a b).components_le
  · intro x
    exact s.trans' (ht x) (hs (M.face_le_components (SameCycle.rfl (x := swap a b x)).apply_right))
  · intro x
    exact hs (M.edge_le_components SameCycle.rfl.apply_right)

lemma components_le_splice (a b : D) (h : (M.splice a b).components a b) :
    M.components ≤ (M.splice a b).components := by
  let s := (M.splice a b).components
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le h SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    have hf := (M.splice a b).face_le_components (SameCycle.rfl (x := swap a b x)).apply_right
    have he : (M.splice a b).face (swap a b x) = M.face x := by simp [splice]
    rw [he] at hf
    exact s.trans' (ht x) hf
  · intro x
    exact (M.splice a b).edge_le_components SameCycle.rfl.apply_right

/-- Two components are joined, with their actual new component equivalence
exactly the quotient gluing relation. -/
theorem splice_components (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).components = glue M.components a b := by
  have hf : ¬ M.face.SameCycle a b := fun hh => h (M.face_le_components hh)
  have hn : (M.splice a b).components a b :=
    (M.splice a b).face_le_components (sameCycle_after_swap_right M.face hf)
  apply le_antisymm (M.splice_components_le a b)
  exact glue_le _ _ _ (M.components_le_splice a b hn) hn

lemma splice_euler (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).euler + 2 = M.euler := by
  have hf : ¬ M.face.SameCycle a b := fun hh => h (M.face_le_components hh)
  have hv : ¬ M.vertex.SameCycle (M.edge a) (M.edge b) := by
    intro hh
    exact h (M.components.trans' (M.edge_le_components (SameCycle.rfl (x := a)).apply_right)
      (M.components.trans' (M.vertex_le_components hh)
        (M.components.symm' (M.edge_le_components (SameCycle.rfl (x := b)).apply_right))))
  have hF := cycles_merge_right M.face hf
  have hV := cycles_merge_right M.vertex hv
  rw [euler,euler,splice_vertex]
  change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ + 2 = _
  omega

/-- Joining two genus-zero components along the outside face preserves genus
zero. This is the finite combinatorial gluing used to assemble disk pictures. -/
theorem splice_genusZero (hM : M.GenusZero) (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).GenusZero := by
  have hE := M.splice_euler a b h
  have hC := card_glue M.components a b
  rw [ite_eq_right h] at hC
  rw [← M.splice_components a b h] at hC
  change M.euler = _ at hM
  change (M.splice a b).euler = _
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


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedFace
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

variable {D S : Type*}

/-- An indexed cellular face map. Commutation records EACH indexed side (not
just its edge label); injectivity on a face rules out wrapping a cell twice. -/
structure IndexedFaceMap (f : Perm D) (t : Perm S) (j : D → S) : Prop where
  commute : ∀ x, j (f x) = t (j x)
  injective : ∀ {x y}, f.SameCycle x y → j x = j y → x = y

lemma semiconj_perm_pow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℕ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',mul_apply,h,ih,pow_succ',mul_apply]

lemma semiconj_perm_inv {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (x : D) :
    j (f⁻¹ x) = t⁻¹ (j x) := by
  apply t.injective
  simpa only [Perm.inv_def,apply_symm_apply] using (h (f⁻¹ x)).symm

lemma semiconj_perm_zpow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℤ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  cases k with
  | ofNat k => simpa using semiconj_perm_pow h k x
  | negSucc k =>
    simpa only [zpow_negSucc,inv_pow] using
      semiconj_perm_pow (semiconj_perm_inv h) (k+1) x

lemma semiconj_perm_sameCycle {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) {a b : D} (hab : f.SameCycle a b) :
    t.SameCycle (j a) (j b) := by
  obtain ⟨k,rfl⟩ := hab
  exact ⟨k,(semiconj_perm_zpow h k a).symm⟩

namespace IndexedFaceMap
variable {f : Perm D} {t : Perm S} {j : D → S} (h : IndexedFaceMap f t j)
include h

/-- Every indexed face maps ONTO its full target side cycle as well. -/
lemma orbit_surjective (a : D) {s : S} (hs : t.SameCycle (j a) s) :
    ∃ b, f.SameCycle a b ∧ j b = s := by
  obtain ⟨k,rfl⟩ := hs
  exact ⟨(f^k) a,SameCycle.rfl.zpow_right,semiconj_perm_zpow h.commute k a⟩

def orbitEquiv (a : D) : {x : D // f.SameCycle a x} ≃ {s : S // t.SameCycle (j a) s} :=
  Equiv.ofBijective (fun x => ⟨j x.val,semiconj_perm_sameCycle h.commute x.property⟩) (by
    constructor
    · intro x y he
      exact Subtype.ext (h.injective (x.property.symm.trans y.property) (congrArg Subtype.val he))
    · intro s
      obtain ⟨b,hb,he⟩ := h.orbit_surjective a s.property
      exact ⟨⟨b,hb⟩,Subtype.ext he⟩)

@[simp] lemma orbitEquiv_val (a : D) (x : {x : D // f.SameCycle a x}) :
    (h.orbitEquiv a x).val = j x.val := rfl

/-- Opposite target sides, including their INDEX, determine opposite complete
source face parametrizations. In particular, this derives cancellation data
from a cellular map rather than taking opposite copies as an extra normality
assumption. Target cycles of opposite orientations are disjoint. -/
theorem opposite_faces [DecidableEq D] [Fintype D]
    (r : Perm S) (hr : r * r = 1)
    (hrev : ∀ s, r (t s) = t⁻¹ (r s))
    (hdisj : ∀ s, ¬ t.SameCycle s (r s))
    (a b : D) (hab : j b = r (j a)) :
    ∃ q : Perm {x : D // f.SameCycle a x},
      ∃ v : {x : D // f.SameCycle a x} → D,
        PictureMap.OppositeFaces f q Subtype.val v ∧
        v ⟨a,SameCycle.rfl⟩ = b ∧ ∀ x, j (v x) = r (j x.val) := by
  classical
  let I := {x : D // f.SameCycle a x}
  let q : Perm I := f.subtypePerm (fun x => sameCycle_apply_right)
  have hr' (s : S) : r (r s) = s := congrArg (fun p : Perm S => p s) hr
  have hv (x : I) : ∃ y, f.SameCycle b y ∧ j y = r (j x.val) := by
    apply h.orbit_surjective b
    rw [hab]
    exact (semiconj_perm_sameCycle hrev
      (semiconj_perm_sameCycle h.commute x.property)).of_inv
  let v : I → D := fun x => (hv x).choose
  have v_cycle (x : I) : f.SameCycle b (v x) := (hv x).choose_spec.1
  have v_map (x : I) : j (v x) = r (j x.val) := (hv x).choose_spec.2
  have v_inj : Function.Injective v := by
    intro x y he
    apply Subtype.ext
    apply h.injective (x.property.symm.trans y.property)
    apply r.injective
    rw [← v_map,← v_map,he]
  have v_disj (x y : I) : x.val ≠ v y := by
    intro he
    have hc : f.SameCycle a b := x.property.trans (he ▸ (v_cycle y).symm)
    have ht := semiconj_perm_sameCycle h.commute hc
    rw [hab] at ht
    exact hdisj (j a) ht
  have v_face (x : I) : f (v (q x)) = v x := by
    apply h.injective ((v_cycle (q x)).apply_right.symm.trans (v_cycle x))
    rw [h.commute,v_map,v_map]
    change t (r (j (f x.val))) = r (j x.val)
    rw [h.commute,hrev,Perm.inv_def,apply_symm_apply]
  refine ⟨q,v,⟨Subtype.val_injective,v_inj,v_disj,fun _ => rfl,v_face,?_⟩,?_,v_map⟩
  · intro x y
    exact (sameCycle_subtypePerm).mpr (x.property.symm.trans y.property)
  · apply h.injective (v_cycle ⟨a,SameCycle.rfl⟩).symm
    exact (v_map ⟨a,SameCycle.rfl⟩).trans hab.symm

end IndexedFaceMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureSum
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [DecidableEq D] [DecidableEq E] [Fintype D] [Fintype E]

lemma cycles_sum (p : Perm D) (q : Perm E) :
    cycles (Equiv.sumCongr p q) = cycles p + cycles q := by
  let j : D ⊕ E → Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hc : ∀ x y, SameCycle (Equiv.sumCongr p q) x y ↔ j x = j y := by
    intro x y
    constructor
    · intro h
      apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q)))) (j := j) ?_ h)
      intro z; cases z with
      | inl z =>
        exact congrArg Sum.inl (Quotient.sound (SameCycle.rfl (f := p) (x := z)).apply_left)
      | inr z =>
        exact congrArg Sum.inr (Quotient.sound (SameCycle.rfl (f := q) (x := z)).apply_left)
    · cases x with
      | inl x => cases y with
        | inl y =>
          intro h
          exact semiconj_perm_sameCycle (f := p) (t := Equiv.sumCongr p q)
            (j := Sum.inl) (fun _ => rfl) (Quotient.exact (Sum.inl.inj h))
        | inr y =>
          intro h
          exact False.elim (Sum.inl_ne_inr (by exact h))
      | inr x => cases y with
        | inl y =>
          intro h
          exact False.elim (Sum.inr_ne_inl (by exact h))
        | inr y =>
          intro h
          exact semiconj_perm_sameCycle (f := q) (t := Equiv.sumCongr p q)
            (j := Sum.inr) (fun _ => rfl) (Quotient.exact (Sum.inr.inj h))
  have hj : Function.Surjective j := by
    intro z; cases z with
    | inl z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inl x,rfl⟩
    | inr z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inr x,rfl⟩
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ j hc hj,Nat.card_sum,
    Nat.cast_add,← cycles_eq_card_classes,← cycles_eq_card_classes]

namespace PictureMap
variable (M : PictureMap D) (N : PictureMap E)

/-- Literal disjoint union of polygon side-pairings. -/
def sum : PictureMap (D ⊕ E) where
  face := Equiv.sumCongr M.face N.face
  edge := Equiv.sumCongr M.edge N.edge
  edge_sq := by
    apply Equiv.ext
    intro x; cases x <;> simp [M.edge_edge,N.edge_edge]
  edge_ne := by
    intro x h; cases x with
    | inl x => exact M.edge_ne x (Sum.inl.inj h)
    | inr x => exact N.edge_ne x (Sum.inr.inj h)

omit [DecidableEq D] [DecidableEq E] [Fintype D] [Fintype E] in
lemma sum_vertex : (M.sum N).vertex = Equiv.sumCongr M.vertex N.vertex := by
  apply Equiv.ext
  intro x; cases x <;> rfl

def sumClassifier : D ⊕ E → Quotient M.components ⊕ Quotient N.components :=
  Sum.map (Quotient.mk _) (Quotient.mk _)

omit [DecidableEq D] [DecidableEq E] in
lemma sum_components : ∀ x y, (M.sum N).components x y ↔ M.sumClassifier N x = M.sumClassifier N y := by
  have hleft : M.components ≤ ((M.sum N).components.comap Sum.inl) := by
    apply M.components_le
    · intro x
      exact (M.sum N).face_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
    · intro x
      exact (M.sum N).edge_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
  have hright : N.components ≤ ((M.sum N).components.comap Sum.inr) := by
    apply N.components_le
    · intro x
      exact (M.sum N).face_le_components (SameCycle.rfl (x := Sum.inr x)).apply_right
    · intro x
      exact (M.sum N).edge_le_components (SameCycle.rfl (x := Sum.inr x)).apply_right
  have hk : (M.sum N).components ≤ Setoid.ker (M.sumClassifier N) := by
    apply (M.sum N).components_le
    · intro x; cases x with
      | inl x => exact congrArg Sum.inl (Quotient.sound (M.face_le_components SameCycle.rfl.apply_right))
      | inr x => exact congrArg Sum.inr (Quotient.sound (N.face_le_components SameCycle.rfl.apply_right))
    · intro x; cases x with
      | inl x => exact congrArg Sum.inl (Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right))
      | inr x => exact congrArg Sum.inr (Quotient.sound (N.edge_le_components SameCycle.rfl.apply_right))
  intro x y
  refine ⟨fun h => hk h,?_⟩
  cases x with
  | inl x => cases y with
    | inl y => intro h; exact hleft (Quotient.exact (Sum.inl.inj h))
    | inr y => intro h; exact False.elim (Sum.inl_ne_inr (by exact h))
  | inr x => cases y with
    | inl y => intro h; exact False.elim (Sum.inr_ne_inl (by exact h))
    | inr y => intro h; exact hright (Quotient.exact (Sum.inr.inj h))

omit [DecidableEq D] [DecidableEq E] in
lemma sum_components_card : Nat.card (Quotient (M.sum N).components) =
    Nat.card (Quotient M.components) + Nat.card (Quotient N.components) := by
  rw [card_quotient_of_classifier _ (M.sumClassifier N) (M.sum_components N) ?_,Nat.card_sum]
  intro z; cases z with
  | inl z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inl x,rfl⟩
  | inr z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inr x,rfl⟩

omit [DecidableEq D] [DecidableEq E] in
lemma sum_not_components (x : D) (y : E) : ¬ (M.sum N).components (Sum.inl x) (Sum.inr y) := by
  rw [M.sum_components N]
  exact Sum.inl_ne_inr

lemma sum_euler : (M.sum N).euler = M.euler + N.euler := by
  obtain ⟨n,hn⟩ := M.card_darts_even
  obtain ⟨m,hm⟩ := N.card_darts_even
  rw [euler,euler,euler,sum_vertex,cycles_sum]
  change cycles M.vertex + cycles N.vertex + cycles (Equiv.sumCongr M.face N.face) - _ = _
  rw [cycles_sum,Fintype.card_sum,Nat.cast_add]
  omega

theorem sum_genusZero (hM : M.GenusZero) (hN : N.GenusZero) : (M.sum N).GenusZero := by
  change (M.sum N).euler = _
  rw [M.sum_euler N,M.sum_components_card N]
  change M.euler = _ at hM
  change N.euler = _ at hN
  rw [hM,hN,Nat.cast_add,mul_add]

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureTriangulation
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D)

/-- Three individually indexed sides for each old side: its old edge, and
two radii to the new center of the old face. This is literal face starring. -/
abbrev StarDart (D : Type*) := D ⊕ (D ⊕ D)

def starFace : Perm (StarDart D) where
  toFun := fun x => match x with
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inl x
  invFun := fun x => match x with
    | .inl x => .inr (.inr x)
    | .inr (.inl x) => .inl x
    | .inr (.inr x) => .inr (.inl x)
  left_inv := by rintro (x | (x | x)) <;> rfl
  right_inv := by rintro (x | (x | x)) <;> rfl

def starEdgeFun : StarDart D → StarDart D
  | .inl x => .inl (M.edge x)
  | .inr (.inl x) => .inr (.inr (M.face x))
  | .inr (.inr x) => .inr (.inl (M.face⁻¹ x))

lemma starEdge_sq (x : StarDart D) : M.starEdgeFun (M.starEdgeFun x) = x := by
  rcases x with x | (x | x) <;> simp only [starEdgeFun,M.edge_edge,Perm.inv_def,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def starEdge : Perm (StarDart D) where
  toFun := M.starEdgeFun
  invFun := M.starEdgeFun
  left_inv := M.starEdge_sq
  right_inv := M.starEdge_sq

/-- A triangular rotation system obtained by starring every face; old edge
copies are preserved, and each old face has a distinct new center. -/
def triangulation : PictureMap (StarDart D) where
  face := starFace
  edge := M.starEdge
  edge_sq := by ext x; exact M.starEdge_sq x
  edge_ne := by
    rintro (x | (x | x)) h
    · exact M.edge_ne x (Sum.inl.inj h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact Sum.inl_ne_inr (Sum.inr.inj h)

@[simp] lemma triangulation_face_left (x : D) :
    M.triangulation.face (.inl x) = .inr (.inl x) := rfl
@[simp] lemma triangulation_face_middle (x : D) :
    M.triangulation.face (.inr (.inl x)) = .inr (.inr x) := rfl
@[simp] lemma triangulation_face_right (x : D) :
    M.triangulation.face (.inr (.inr x)) = .inl x := rfl
@[simp] lemma triangulation_vertex_left (x : D) :
    M.triangulation.vertex (.inl x) = .inr (.inl (M.edge x)) := rfl
@[simp] lemma triangulation_vertex_middle (x : D) :
    M.triangulation.vertex (.inr (.inl x)) = .inl (M.face x) := rfl
@[simp] lemma triangulation_vertex_right (x : D) :
    M.triangulation.vertex (.inr (.inr x)) = .inr (.inr (M.face⁻¹ x)) := rfl

def starIndex : StarDart D → D := Sum.elim id (Sum.elim id id)

lemma star_face_to_left (x : StarDart D) :
    M.triangulation.face.SameCycle x (.inl (starIndex x)) := by
  rcases x with x | (x | x)
  · exact SameCycle.rfl
  · exact (SameCycle.rfl (x := Sum.inl x)).apply_left
  · exact (SameCycle.rfl (x := Sum.inr (Sum.inr x))).apply_right

lemma triangulation_face_cycle (x y : StarDart D) :
    M.triangulation.face.SameCycle x y ↔ starIndex x = starIndex y := by
  constructor
  · intro h
    apply sameCycle_one.mp (semiconj_perm_sameCycle
      (t := (1 : Perm D)) (j := starIndex) ?_ h)
    rintro (z | (z | z)) <;> rfl
  · intro h
    exact (M.star_face_to_left x).trans (by rw [h]; exact (M.star_face_to_left y).symm)

variable [DecidableEq D] [Fintype D]

lemma triangulation_face_cycles : cycles M.triangulation.face = (Fintype.card D : ℤ) := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ starIndex M.triangulation_face_cycle ?_]
  · rw [Nat.card_eq_fintype_card]
  · intro x; exact ⟨.inl x,rfl⟩

/-- All new faces have exactly three sides, including when the old map had
loops, multiple edges, or monogons. -/
lemma triangulation_face_degree (x : StarDart D) :
    Fintype.card {y : StarDart D // M.triangulation.face.SameCycle x y} = 3 := by
  rw [Fintype.card_of_subtype
    ({.inl (starIndex x),.inr (.inl (starIndex x)),.inr (.inr (starIndex x))} : Finset (StarDart D))
    (by
      rintro (y | (y | y)) <;> rw [M.triangulation_face_cycle] <;>
        simp [starIndex,eq_comm])]
  simp

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonSphereFurther
section
namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D B : Type*}

namespace PolygonSphere
variable {I : Type*} (q : Perm I)

def turn : Perm (Bool × I) where
  toFun x := (x.1,if x.1 then q x.2 else q⁻¹ x.2)
  invFun x := (x.1,if x.1 then q⁻¹ x.2 else q x.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]
  right_inv := by rintro ⟨b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]

def flip : Perm (Bool × I) where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> rfl

/-- The sphere obtained by pairing a polygon with a reversed copy. It is the
literal base case of a cellular disk picture after adjoining its outside. -/
def pairing : PictureMap (Bool × I) where
  face := turn q
  edge := flip
  edge_sq := by apply Equiv.ext; rintro ⟨b,i⟩; cases b <;> rfl
  edge_ne := by rintro ⟨b,i⟩ he; cases b <;> exact Bool.noConfusion (congrArg Prod.fst he)

lemma turn_orientation (x : Bool × I) : (turn q x).1 = x.1 := rfl

lemma face_sameCycle_pos {i j : I} (h : q.SameCycle i j) :
    (turn q).SameCycle (true,i) (true,j) :=
  semiconj_perm_sameCycle (j := fun i => (true,i)) (fun _ => rfl) h

lemma face_sameCycle_neg {i j : I} (h : q.SameCycle i j) :
    (turn q).SameCycle (false,i) (false,j) :=
  semiconj_perm_sameCycle (j := fun i => (false,i)) (fun _ => rfl) h.inv

lemma face_classes (hq : ∀ i j, q.SameCycle i j) (x y : Bool × I) :
    (turn q).SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm Bool))
      (j := Prod.fst) (turn_orientation q) h)
  · rcases x with ⟨b,i⟩; rcases y with ⟨c,j⟩
    intro h
    cases h
    cases b
    · exact face_sameCycle_neg q (hq i j)
    · exact face_sameCycle_pos q (hq i j)

/-- Vertex classifier for the doubled boundary: vertices are NOT assumed as
incidence fields; they are computed from face-turn times side-pairing. -/
def vertexIndex (x : Bool × I) : I := if x.1 then x.2 else q x.2

lemma vertex_index (x : Bool × I) : vertexIndex q ((pairing q).vertex x) = vertexIndex q x := by
  rcases x with ⟨b,i⟩; cases b <;> simp [vertexIndex,PictureMap.vertex,pairing,turn,flip]

lemma vertex_classes (x y : Bool × I) :
    (pairing q).vertex.SameCycle x y ↔ vertexIndex q x = vertexIndex q y := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm I))
      (j := vertexIndex q) (vertex_index q) h)
  · rcases x with ⟨b,i⟩; rcases y with ⟨c,j⟩
    cases b <;> cases c <;> intro h
    · have he : i = j := q.injective h
      subst j
      exact SameCycle.rfl
    · have he : q i = j := h
      subst j
      exact SameCycle.rfl.apply_right
    · have he : i = q j := h
      subst i
      have h' : (pairing q).vertex (true,q j) = (false,j) := by
        simp [PictureMap.vertex,pairing,turn,flip]
      exact h' ▸ (SameCycle.rfl (x := (true,q j))).apply_right
    · have he : i = j := h
      subst j
      exact SameCycle.rfl

variable [Fintype I]

lemma connected (hq : ∀ i j, q.SameCycle i j) (x y : Bool × I) :
    (pairing q).components x y := by
  have h₁ : (pairing q).components x (true,y.2) := by
    rcases x with ⟨b,i⟩
    cases b
    · exact (pairing q).components.trans'
        ((pairing q).edge_le_components (SameCycle.rfl (x := (false,i))).apply_right)
        ((pairing q).face_le_components (face_sameCycle_pos q (hq i y.2)))
    · exact (pairing q).face_le_components (face_sameCycle_pos q (hq i y.2))
  have h₂ : (pairing q).components (true,y.2) y := by
    rcases y with ⟨b,j⟩; cases b
    · exact (pairing q).edge_le_components (SameCycle.rfl (x := (true,j))).apply_right
    · exact (pairing q).components.refl' _
  exact (pairing q).components.trans' h₁ h₂

theorem genusZero [DecidableEq I] (hq : ∀ i j, q.SameCycle i j) (i₀ : I) : (pairing q).GenusZero := by
  have hf : cycles (pairing q).face = 2 := by
    change cycles (turn q) = 2
    have h := cycles_of_classifier (turn q) Prod.fst (face_classes q hq) (fun b => ⟨(b,i₀),rfl⟩)
    simpa using h
  have hv : cycles (pairing q).vertex = Fintype.card I :=
    cycles_of_classifier _ (vertexIndex q) (vertex_classes q) (fun i => ⟨(true,i),rfl⟩)
  have hc : Nat.card (Quotient (pairing q).components) = 1 := by
    have h := card_quotient_of_classifier (pairing q).components (fun _ => ())
      (fun x y => ⟨fun _ => rfl,fun _ => connected q hq x y⟩) (fun _ => ⟨(true,i₀),rfl⟩)
    simpa using h
  change (pairing q).euler = 2 * (Nat.card (Quotient (pairing q).components) : ℤ)
  rw [PictureMap.euler,hf,hv,hc,Fintype.card_prod,Fintype.card_bool]
  push_cast
  omega

end PolygonSphere
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PlanarEdgeOrdering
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
lemma joins_append (s : Setoid D) (l r : List (D × D)) :
    joins s (l ++ r) = joins (joins s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons ab l ih => exact ih _

omit [Fintype D] in
lemma swaps_append (l r : List (D × D)) : swaps (l ++ r) = swaps l * swaps r := by
  simp only [swaps,List.map_append,List.prod_append]

/-- Equality in the Euler potential propagates to every initial segment.
It therefore rules out a hidden handle in every sub-pairing, not only in the
fully glued surface. -/
lemma potential_prefix_eq {p : Perm D} {s : Setoid D}
    (hp : SameCycle.setoid p ≤ s) (l r : List (D × D))
    (he : cycles (p * swaps (l ++ r)) - 2 * (Nat.card (Quotient (joins s (l ++ r))) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + (l ++ r).length) :
    cycles (p * swaps l) - 2 * (Nat.card (Quotient (joins s l)) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + l.length := by
  have h₁ := potential_list hp l
  have h₂ := potential_list (sameCycle_joins hp l) r
  rw [swaps_append,joins_append,← mul_assoc,List.length_append,Nat.cast_add] at he
  omega

/-- At an Euler-equality step, an edge already in a connected component MUST
split a boundary cycle. Merging two boundary cycles within that component
would create a handle and strictly lose two units of Euler potential. -/
lemma potential_step_sameCycle {p : Perm D} {s : Setoid D}
    (hp : SameCycle.setoid p ≤ s) (a b : D)
    (he : cycles (p * swap a b) - 2 * (Nat.card (Quotient (glue s a b)) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + 1) :
    p.SameCycle a b ↔ s a b := by
  refine ⟨fun h => hp h,?_⟩
  intro hs
  by_contra hn
  rw [glue_eq_of_rel _ _ _ hs] at he
  have hc := cycles_merge_right p hn
  omega

namespace PictureMap
variable (M : PictureMap D)

lemma paired_joins (l : List (D × D)) (hl : swaps l = M.edge)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    joins (SameCycle.setoid M.vertex) l = M.components := by
  apply le_antisymm
  · apply joins_le _ _ _ M.vertex_le_components
    intro ab hab
    apply M.edge_le_components
    rw [← hpairs ab hab]
    exact SameCycle.rfl.apply_right
  · apply sup_le
    · exact le_joins _ _
    · have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
        intro a b hab
        exact (hab.eq_of_left rfl).sameCycle M.vertex
      have h := sameCycle_joins h₁ l
      simpa only [one_mul,hl] using h

lemma paired_potential_eq (hG : M.GenusZero) (l : List (D × D))
    (hl : swaps l = M.edge) (hn : 2 * l.length = Fintype.card D)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    cycles (M.vertex * swaps l) -
      2 * (Nat.card (Quotient (joins (SameCycle.setoid M.vertex) l)) : ℤ) =
      cycles M.vertex - 2 * (Nat.card (Quotient (SameCycle.setoid M.vertex)) : ℤ) + l.length := by
  rw [M.paired_joins l hl hpairs,hl]
  have hv : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hv,← cycles_eq_card_classes]
  have he : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler]
    omega
  change M.euler = _ at hG
  omega

/-- Every actual genus-zero side pairing admits an edge ordering in which
EVERY partial gluing is maximally planar. This is a finite-permutation
consequence of the actual Euler definition, not a planarity assumption. -/
theorem planar_pairing_order (hG : M.GenusZero) :
    ∃ l : List (D × D), swaps l = M.edge ∧ 2 * l.length = Fintype.card D ∧
      (∀ ab ∈ l, ab.1 ≠ ab.2 ∧ M.edge ab.1 = ab.2) ∧
      ∀ (r t : List (D × D)) (a b : D), l = r ++ (a,b)::t →
        ((M.vertex * swaps r).SameCycle a b ↔ joins (SameCycle.setoid M.vertex) r a b) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs M.edge M.edge_sq
  have hsupp : M.edge.support = Finset.univ := by
    ext x; simp only [mem_support,Finset.mem_univ,iff_true]; exact M.edge_ne x
  rw [hsupp,Finset.card_univ] at hn
  refine ⟨l,hl,hn,hpairs,?_⟩
  intro r t a b he
  have hfull := M.paired_potential_eq hG l hl hn (fun ab hab => (hpairs ab hab).2)
  rw [he] at hfull
  have hr := potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl r ((a,b)::t) hfull
  have hmid : cycles (M.vertex * swaps (r ++ [(a,b)])) -
      2 * (Nat.card (Quotient (joins (SameCycle.setoid M.vertex) (r ++ [(a,b)]))) : ℤ) =
      cycles M.vertex - 2 * (Nat.card (Quotient (SameCycle.setoid M.vertex)) : ℤ) + (r ++ [(a,b)]).length := by
    apply potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl (r ++ [(a,b)]) t
    simpa only [List.append_assoc,List.singleton_append] using hfull
  apply potential_step_sameCycle (sameCycle_joins (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl r) a b
  rw [swaps_append,show swaps [(a,b)] = swap a b from by simp only [swaps,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one],← mul_assoc,joins_append] at hmid
  simp only [joins,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at hmid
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


-- SOURCE OAI.Geometry.HyperbolicGroups.PlanarSubpairing
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma joins_pairing (p q : Perm D) (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    joins (SameCycle.setoid p) l = SameCycle.setoid p ⊔ SameCycle.setoid q := by
  apply le_antisymm
  · apply joins_le _ _ _ le_sup_left
    intro ab hab
    apply (show SameCycle.setoid q ≤ SameCycle.setoid p ⊔ SameCycle.setoid q from le_sup_right)
    rw [← hpairs ab hab]; exact SameCycle.rfl.apply_right
  · apply sup_le (le_joins _ _)
    have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid p := by
      intro a b hab; exact (hab.eq_of_left rfl).sameCycle p
    have h := sameCycle_joins h₁ l
    simpa only [one_mul,hl] using h

namespace PictureMap
variable (M : PictureMap D) (q : Perm D)
variable (hsub : ∀ x, q x = x ∨ q x = M.edge x)
include hsub

omit [DecidableEq D] [Fintype D] in
lemma subpairing_edge (x : D) : q (M.edge x) = M.edge (q x) := by
  rcases hsub x with hx | hx
  · rw [hx]
    rcases hsub (M.edge x) with he | he
    · exact he
    · rw [M.edge_edge] at he
      have hh := q.injective (he.trans hx.symm)
      exact False.elim (M.edge_ne x hh)
  · rw [hx,M.edge_edge]
    rcases hsub (M.edge x) with he | he
    · have hh := q.injective (hx.trans he.symm)
      exact False.elim ((M.edge_ne x) hh.symm)
    · simpa only [M.edge_edge] using he

omit [DecidableEq D] [Fintype D] in
lemma subpairing_sq : q * q = 1 := by
  ext x
  change q (q x) = x
  rcases hsub x with hx | hx
  · rw [hx,hx]
  · rw [hx,M.subpairing_edge q hsub x,hx,M.edge_edge]

omit [DecidableEq D] [Fintype D] in
lemma complement_subpairing (x : D) : (q * M.edge) x = x ∨ (q * M.edge) x = M.edge x := by
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · exact Or.inr (congrArg M.edge hx)
  · exact Or.inl ((congrArg M.edge hx).trans (M.edge_edge x))

lemma complement_support : (q * M.edge).support = Finset.univ \ q.support := by
  ext x
  simp only [mem_support,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · rw [hx]; exact ⟨fun _ => rfl,fun _ => M.edge_ne x⟩
  · rw [hx,M.edge_edge]
    simp only [ne_eq,not_true_eq_false]
    exact iff_of_false (fun h => h) (M.edge_ne x)

/-- Literal edge-subgraph planarity with retained vertex slots. Fixed points
of q are unpaired stubs, so support/2 counts ONLY remaining edges. This
Euler equation is proved for EVERY chosen subset of actual edges, and is the
subgraph input needed in a recursive planar separator construction. -/
theorem subpairing_euler (hG : M.GenusZero) :
    cycles M.vertex + cycles (M.vertex * q) - (q.support.card : ℤ) / 2 =
      2 * (Nat.card (Quotient (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q)) : ℤ) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs q (M.subpairing_sq q hsub)
  let r := q * M.edge
  have hrsub := M.complement_subpairing q hsub
  obtain ⟨t,ht,htn,htpairs⟩ := involution_pairs r (M.subpairing_sq r hrsub)
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hsub]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hh
    omega
  have hprod : swaps (l ++ t) = M.edge := by
    rw [swaps_append,show swaps l = q from hl,show swaps t = r from ht]
    change q * (q * M.edge) = M.edge
    rw [← mul_assoc,M.subpairing_sq q hsub,one_mul]
  have hlen : 2 * (l ++ t).length = Fintype.card D := by
    rw [List.length_append]; omega
  have hact : ∀ ab ∈ l ++ t, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases List.mem_append.mp hab with hab | hab
    · obtain ⟨hne,he⟩ := hpairs ab hab
      rcases hsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
    · obtain ⟨hne,he⟩ := htpairs ab hab
      rcases hrsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
  have hfull := M.paired_potential_eq hG (l ++ t) hprod hlen hact
  have hp := potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l t hfull
  rw [joins_pairing M.vertex q l hl (fun ab hab => (hpairs ab hab).2),
    show swaps l = q from hl,← cycles_eq_card_classes] at hp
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


-- SOURCE OAI.Geometry.HyperbolicGroups.FaceSplit
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

lemma components_le_glue_splice (a b : D) :
    M.components ≤ glue (M.splice a b).components a b := by
  let s := glue (M.splice a b).components a b
  have hs : (M.splice a b).components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    have hf := hs ((M.splice a b).face_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    have he : (M.splice a b).face (swap a b x) = M.face x := by simp [splice]
    rw [he] at hf
    exact s.trans' (ht x) hf
  · intro x
    exact hs ((M.splice a b).edge_le_components SameCycle.rfl.apply_right)

lemma split_components_glue (a b : D) (hf : M.face.SameCycle a b) :
    glue (M.splice a b).components a b = M.components := by
  have hab : M.components a b := M.face_le_components hf
  have hnew : (M.splice a b).components ≤ M.components := by
    have h := M.splice_components_le a b
    rwa [glue_eq_of_rel _ _ _ hab] at h
  exact le_antisymm (glue_le _ _ _ hnew hab) (M.components_le_glue_splice a b)

lemma split_components_card (a b : D) (hf : M.face.SameCycle a b) :
    (Nat.card (Quotient (M.splice a b).components) : ℤ) =
      Nat.card (Quotient M.components) +
        if (M.splice a b).components a b then 0 else 1 := by
  have h := card_glue (M.splice a b).components a b
  rw [M.split_components_glue a b hf] at h
  omega

/-- Split a face at ANY two of its corners, identifying their endpoint
regions. Neither an embedded boundary nor distinct source endpoints is
required. If the endpoints were already equal the affected sphere can
split into two; otherwise the number of components is unchanged. -/
theorem split_genusZero (hM : M.GenusZero) (a b : D)
    (hne : a ≠ b) (hf : M.face.SameCycle a b) : (M.splice a b).GenusZero := by
  have hF := cycles_split_right M.face hne hf
  have hC := M.split_components_card a b hf
  have hV := M.splice_vertex a b
  change M.euler = _ at hM
  change (M.splice a b).euler = _
  by_cases hv : M.vertex.SameCycle (M.edge a) (M.edge b)
  · have hc := cycles_split_right M.vertex (M.edge.injective.ne hne) hv
    have hE : (M.splice a b).euler = M.euler + 2 := by
      rw [euler,euler,hV]
      change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ = _
      rw [hc,hF]; ring
    have he := (M.splice a b).euler_le
    split_ifs at hC <;> omega
  · have hc := cycles_merge_right M.vertex hv
    have hE : (M.splice a b).euler = M.euler := by
      rw [euler,euler,hV]
      change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ = _
      omega
    have hv' : (M.splice a b).vertex.SameCycle (M.edge a) (M.edge b) := by
      rw [hV]
      exact sameCycle_after_swap_right M.vertex hv
    have hsame : (M.splice a b).components a b := by
      apply (M.splice a b).components.trans' ((M.splice a b).edge_le_components (SameCycle.rfl (x := a)).apply_right)
      exact (M.splice a b).components.trans' ((M.splice a b).vertex_le_components hv')
        ((M.splice a b).components.symm' ((M.splice a b).edge_le_components (SameCycle.rfl (x := b)).apply_right))
    rw [ite_eq_left hsame] at hC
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
