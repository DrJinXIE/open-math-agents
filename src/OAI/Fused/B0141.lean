-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0112
import OAI.Fused.B0113
import OAI.Fused.B0008
import OAI.Fused.B0064

-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeMerge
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
variable (M : PictureMap D) {a b : D}

/-- The common side of two distinct, non-monogon faces. These are local
incidence hypotheses, not any normalization or genus conclusion. -/
structure MergeSide (a b : D) : Prop where
  paired : M.edge a = b
  distinct_faces : ¬ M.face.SameCycle a b
  left_nonmonogon : M.face a ≠ a
  right_nonmonogon : M.face b ≠ b

namespace MergeSide
variable {M} (h : M.MergeSide a b)
include h
lemma ne : a ≠ b := fun he => M.edge_ne a (h.paired.trans he.symm)
lemma paired_back : M.edge b = a := by rw [← h.paired,M.edge_edge]
lemma face_left_ne_right : M.face a ≠ b := by
  intro he
  exact h.distinct_faces (he ▸ (SameCycle.rfl (x := a)).apply_right)
lemma face_right_ne_left : M.face b ≠ a := by
  intro he
  exact h.distinct_faces ((he ▸ (SameCycle.rfl (x := b)).apply_right).symm)
lemma edge_invariant (x : D) : OffPair a b (M.edge x) ↔ OffPair a b x := by
  change (M.edge x ≠ a ∧ M.edge x ≠ b) ↔ (x ≠ a ∧ x ≠ b)
  have h₁ : M.edge x = a ↔ x = b := by rw [← h.paired_back]; exact M.edge.apply_eq_iff_eq
  have h₂ : M.edge x = b ↔ x = a := by rw [← h.paired]; exact M.edge.apply_eq_iff_eq
  simp only [ne_eq,h₁,h₂,and_comm]

variable [DecidableEq D]

omit h in
lemma crossed_a : (M.face * swap a b) a = M.face b := by simp
lemma crossed_b : bypass (M.face * swap a b) a b = M.face a := by
  rw [bypass_away _ _ _ h.ne.symm]
  simp only [mul_apply,swap_apply_right,ite_eq_right h.left_nonmonogon]
omit [DecidableEq D] in
lemma vertex_a : M.vertex a = M.face b := by rw [vertex,mul_apply,h.paired]
lemma vertex_b : bypass M.vertex a b = M.face a := by
  rw [bypass_away _ _ _ h.ne.symm]
  have hb : M.vertex b = M.face a := by rw [vertex,mul_apply,h.paired_back]
  rw [hb,ite_eq_right h.left_nonmonogon]

/-- The exact permutation identity underlying deletion of a shared edge:
face cycles merge; the two endpoint vertex cycles only bypass the deleted
corners. Other contacts between the faces are immaterial. -/
lemma erase_identity :
    bypassPair (M.face * swap a b) a b * (swap a b * M.edge) =
      bypassPair M.vertex a b := by
  change swap b (bypass (M.face * swap a b) a b) *
    (swap a ((M.face * swap a b) a) * (M.face * swap a b)) * (swap a b * M.edge) =
    swap b (bypass M.vertex a b) * (swap a (M.vertex a) * M.vertex)
  rw [h.crossed_b,crossed_a,h.vertex_b,h.vertex_a]
  simp only [vertex,mul_assoc]
  rw [← mul_assoc (swap a b),swap_mul_self,one_mul]
end MergeSide

variable [DecidableEq D]

/-- Delete the paired sides and join the remaining oriented boundaries.
Unlike cancellation of an entire equal pair of cells, this works when the
remaining boundaries differ. -/
def mergeEdge (h : M.MergeSide a b) : PictureMap {x // OffPair a b x} where
  face := erasePair (M.face * swap a b) h.ne
  edge := M.edge.subtypePerm h.edge_invariant
  edge_sq := by ext x; exact M.edge_edge x.val
  edge_ne := by intro x he; exact M.edge_ne x.val (congrArg Subtype.val he)

lemma mergeEdge_vertex (h : M.MergeSide a b) :
    (M.mergeEdge h).vertex = erasePair M.vertex h.ne := by
  ext x
  change bypassPair (M.face * swap a b) a b (M.edge x.val) = bypassPair M.vertex a b x.val
  have hx := (h.edge_invariant x.val).mpr x.property
  have he := congrArg (fun p : Perm D => p x.val) h.erase_identity
  simpa only [mul_apply,swap_apply_of_ne_of_ne hx.1 hx.2] using he

variable [Fintype D]

lemma mergeEdge_faces (h : M.MergeSide a b) :
    cycles (M.mergeEdge h).face + 1 = cycles M.face := by
  have ha : (M.face * swap a b) a ≠ a := by rw [MergeSide.crossed_a]; exact h.face_right_ne_left
  have hb : bypass (M.face * swap a b) a b ≠ b := by rw [h.crossed_b]; exact h.face_left_ne_right
  change cycles (erasePair (M.face * swap a b) h.ne) + 1 = _
  rw [erasePair_cycles _ h.ne ha hb]
  exact cycles_merge_right M.face h.distinct_faces

lemma mergeEdge_vertices (h : M.MergeSide a b) :
    cycles (M.mergeEdge h).vertex = cycles M.vertex := by
  rw [mergeEdge_vertex]
  apply erasePair_cycles _ h.ne
  · rw [h.vertex_a]; exact h.face_right_ne_left
  · rw [h.vertex_b]; exact h.face_left_ne_right

lemma mergeEdge_euler (h : M.MergeSide a b) : (M.mergeEdge h).euler = M.euler := by
  have hf := M.mergeEdge_faces h
  have hv := M.mergeEdge_vertices h
  have hd := card_offPair h.ne
  have hde := M.card_darts_even
  have hde' := (M.mergeEdge h).card_darts_even
  rw [euler,euler,hv]
  obtain ⟨k,hk⟩ := hde
  obtain ⟨l,hl⟩ := hde'
  have hn : (Fintype.card {x // OffPair a b x} : ℤ) + 2 = Fintype.card D := by exact_mod_cast hd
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


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeMergeComponents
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
variable {M : PictureMap D} {a b : D} (h : M.MergeSide a b)
namespace MergeSide
include h

lemma old_face_le_crossed : SameCycle.setoid M.face ≤ SameCycle.setoid (M.face * swap a b) := by
  have hab : (M.face * swap a b).SameCycle a b := sameCycle_after_swap_right M.face h.distinct_faces
  apply sameCycle_le_of_apply
  intro x
  have ht := sameCycle_swap_le (s := SameCycle.setoid (M.face * swap a b)) hab (SameCycle.rfl (x := x)).apply_right
  have hf := (SameCycle.rfl (f := M.face * swap a b) (x := swap a b x)).apply_right
  have he : (M.face * swap a b) (swap a b x) = M.face x := by simp
  rw [he] at hf
  exact ht.trans hf

lemma crossed_le_components : SameCycle.setoid (M.face * swap a b) ≤ M.components := by
  apply sameCycle_mul_le M.face_le_components
  apply sameCycle_swap_le
  rw [← h.paired]
  exact M.edge_le_components SameCycle.rfl.apply_right

def representative (x : D) : {x // OffPair a b x} :=
  if hx : OffPair a b x then ⟨x,hx⟩ else
    ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩

omit [DecidableEq D] [Fintype D] in
lemma representative_kept (x : {x // OffPair a b x}) : h.representative x.val = x := by
  simp only [representative,dite_eq_left x.property]
omit [DecidableEq D] [Fintype D] in
lemma representative_a : h.representative a = ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩ := by
  simp [representative,OffPair]
omit [DecidableEq D] [Fintype D] in
lemma representative_b : h.representative b = ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩ := by
  simp [representative,OffPair]

lemma representative_crossed (x : D) :
    (M.face * swap a b).SameCycle x (h.representative x).val := by
  by_cases hx : OffPair a b x
  · simp only [representative,dite_eq_left hx]; exact SameCycle.rfl
  · have hh : x = a ∨ x = b := by unfold OffPair at hx; tauto
    rcases hh with rfl|rfl
    · rw [h.representative_a]
      exact h.old_face_le_crossed SameCycle.rfl.apply_right
    · rw [h.representative_b]
      exact (sameCycle_after_swap_right M.face h.distinct_faces).symm.trans
        (h.old_face_le_crossed SameCycle.rfl.apply_right)

lemma representative_face (x : D) :
    (M.mergeEdge h).face.SameCycle (h.representative x) (h.representative (M.face x)) := by
  change (erasePair (M.face * swap a b) h.ne).SameCycle _ _
  rw [erasePair_orbits]
  exact (h.representative_crossed x).symm.trans
    ((h.old_face_le_crossed SameCycle.rfl.apply_right).trans (h.representative_crossed (M.face x)))

omit [Fintype D] in
lemma representative_edge (x : D) :
    (M.mergeEdge h).components (h.representative x) (h.representative (M.edge x)) := by
  by_cases hx : OffPair a b x
  · have he := (h.edge_invariant x).mpr hx
    have hr : h.representative (M.edge x) = (M.mergeEdge h).edge (h.representative x) := by
      apply Subtype.ext
      simp only [representative,dite_eq_left hx,dite_eq_left he,mergeEdge,subtypePerm_apply]
    rw [hr]
    exact (M.mergeEdge h).edge_le_components SameCycle.rfl.apply_right
  · have hh : x = a ∨ x = b := by unfold OffPair at hx; tauto
    rcases hh with rfl|rfl
    · rw [h.paired,h.representative_a,h.representative_b]
      try exact (M.mergeEdge h).components.refl' _
    · rw [h.paired_back,h.representative_a,h.representative_b]
      try exact (M.mergeEdge h).components.refl' _

lemma retained_components :
    (M.mergeEdge h).components ≤ M.components.comap (Subtype.val : {x // OffPair a b x} → D) := by
  apply (M.mergeEdge h).components_le
  · intro x
    apply h.crossed_le_components
    apply (erasePair_orbits (M.face * swap a b) h.ne x ((M.mergeEdge h).face x)).mp
    exact SameCycle.rfl.apply_right
  · intro x
    exact M.edge_le_components (SameCycle.rfl (x := x.val)).apply_right

/-- No component is created or lost by deleting a common side of distinct
faces, even when their boundaries also touch elsewhere. -/
theorem component_card : Nat.card (Quotient (M.mergeEdge h).components) = Nat.card (Quotient M.components) := by
  let N := M.mergeEdge h
  let j : D → Quotient N.components := fun x => Quotient.mk _ (h.representative x)
  have hforward : M.components ≤ Setoid.ker j := by
    apply M.components_le
    · intro x
      exact Quotient.sound (N.face_le_components (h.representative_face x))
    · intro x
      exact Quotient.sound (h.representative_edge x)
  have hrel (x y : D) : M.components x y ↔ j x = j y := by
    constructor
    · intro hh; exact hforward hh
    · intro he
      have hn : N.components (h.representative x) (h.representative y) := Quotient.exact he
      have hh := h.retained_components hn
      exact M.components.trans' (h.crossed_le_components (h.representative_crossed x))
        (M.components.trans' hh (M.components.symm' (h.crossed_le_components (h.representative_crossed y))))
  have hj : Function.Surjective j := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨x.val,?_⟩
      change Quotient.mk N.components (h.representative x.val) = Quotient.mk N.components x
      rw [h.representative_kept]
  exact (card_quotient_of_classifier M.components j hrel hj).symm
end MergeSide

/-- The connected edge-cancellation surgery preserves literal genus zero
and removes exactly one face and two darts. -/
theorem mergeEdge_genusZero (hG : M.GenusZero) : (M.mergeEdge h).GenusZero := by
  change (M.mergeEdge h).euler = _
  rw [M.mergeEdge_euler h,h.component_card]
  exact hG

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeErase
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D) (a : D)

omit [DecidableEq D] [Fintype D] in
lemma eraseEdge_invariant (x : D) :
    OffPair a (M.edge a) (M.edge x) ↔ OffPair a (M.edge a) x := by
  have h₁ : M.edge x = a ↔ x = M.edge a := by
    constructor
    · intro h; simpa only [M.edge_edge] using congrArg M.edge h
    · intro h; rw [h,M.edge_edge]
  have h₂ : M.edge x = M.edge a ↔ x = a := M.edge.apply_eq_iff_eq
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

/-- Deletion of an actual paired edge: its incident face boundaries are
spliced and the two indexed sides erased. No label or surface premise is
hidden in this finite permutation construction. -/
def eraseEdge : PictureMap {x // OffPair a (M.edge a) x} where
  face := erasePair (M.face * swap a (M.edge a)) (M.edge_ne a).symm
  edge := M.edge.subtypePerm (M.eraseEdge_invariant a)
  edge_sq := by ext x; change M.edge (M.edge x.val) = x.val; exact M.edge_edge _
  edge_ne := fun x he => M.edge_ne x.val (congrArg Subtype.val he)

omit [Fintype D] in
lemma eraseEdge_vertex (x : {x // OffPair a (M.edge a) x}) :
    ((M.eraseEdge a).vertex x).val = (erasePair M.vertex (M.edge_ne a).symm x).val := by
  change bypassPair (M.face * swap a (M.edge a)) a (M.edge a) (M.edge x.val) =
    bypassPair M.vertex a (M.edge a) x.val
  have hx := (M.eraseEdge_invariant a x.val).mpr x.property
  rw [bypassPair,bypassPair,bypass_away _ _ _ hx.2,bypass_away _ _ _ x.property.2,
    bypass_away _ _ _ hx.1,bypass_away _ _ _ x.property.1]
  simp only [vertex,mul_apply,swap_apply_of_ne_of_ne hx.1 hx.2,swap_apply_left]
  have hh : bypass (M.face * swap a (M.edge a)) a (M.edge a) =
      bypass (M.face * M.edge) a (M.edge a) := by
    simp only [bypass_away _ _ _ (M.edge_ne a),mul_apply,swap_apply_right,
      swap_apply_left,M.edge_edge]
  rw [hh]

lemma eraseEdge_face_orbits (x y : {x // OffPair a (M.edge a) x}) :
    (M.eraseEdge a).face.SameCycle x y ↔
      (M.face * swap a (M.edge a)).SameCycle x.val y.val :=
  erasePair_orbits _ (M.edge_ne a).symm _ _

omit [Fintype D] in
lemma eraseEdge_vertex_perm : (M.eraseEdge a).vertex =
    erasePair M.vertex (M.edge_ne a).symm := by
  ext x
  exact M.eraseEdge_vertex a x

end PictureMap
end HyperbolicObstruction.PictureSwitch
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseComponents
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (a : D)

/-- When the spliced face retains a side, deleting its paired edge cannot
create a new component. This is a quotient-of-darts proof, not a drawing. -/
lemma eraseEdge_components_le (c : {x // OffPair a (M.edge a) x})
    (ha : (M.face * swap a (M.edge a)).SameCycle a c.val)
    (hb : (M.face * swap a (M.edge a)).SameCycle (M.edge a) c.val) :
    Nat.card (Quotient (M.eraseEdge a).components) ≤ Nat.card (Quotient M.components) := by
  let rep : D → {x // OffPair a (M.edge a) x} :=
    fun x => if hx : OffPair a (M.edge a) x then ⟨x,hx⟩ else c
  let j : D → Quotient (M.eraseEdge a).components :=
    fun x => Quotient.mk _ (rep x)
  have hr (x : D) : (M.face * swap a (M.edge a)).SameCycle x (rep x).val := by
    by_cases hx : OffPair a (M.edge a) x
    · simp only [rep,dite_eq_left hx]; exact SameCycle.rfl
    · simp only [rep,dite_eq_right hx]
      have hx' : x = a ∨ x = M.edge a := by unfold OffPair at hx; tauto
      rcases hx' with rfl | rfl
      · exact ha
      · exact hb
  have hf : ∀ x y, (M.face * swap a (M.edge a)).SameCycle x y → j x = j y := by
    intro x y hxy
    apply Quotient.sound
    apply (M.eraseEdge a).face_le_components
    apply (M.eraseEdge_face_orbits a _ _).mpr
    exact (hr x).symm.trans (hxy.trans (hr y))
  have hrepA : rep a = c := dite_eq_right (fun h => h.1 rfl)
  have hrepB : rep (M.edge a) = c := dite_eq_right (fun h => h.2 rfl)
  have hswap : ∀ x, j (swap a (M.edge a) x) = j x := by
    intro x
    by_cases hxa : x = a
    · subst x
      rw [swap_apply_left]
      exact congrArg (Quotient.mk (M.eraseEdge a).components) (hrepB.trans hrepA.symm)
    by_cases hxb : x = M.edge a
    · subst x
      rw [swap_apply_right]
      exact congrArg (Quotient.mk (M.eraseEdge a).components) (hrepA.trans hrepB.symm)
    · rw [swap_apply_of_ne_of_ne hxa hxb]
  have he : ∀ x, j x = j (M.edge x) := by
    intro x
    by_cases hx : OffPair a (M.edge a) x
    · have hx' := (M.eraseEdge_invariant a x).mpr hx
      simp only [j,rep,dite_eq_left hx,dite_eq_left hx']
      apply Quotient.sound
      exact (M.eraseEdge a).edge_le_components (SameCycle.rfl (f := (M.eraseEdge a).edge) (x := ⟨x,hx⟩)).apply_right
    · have hx' : ¬ OffPair a (M.edge a) (M.edge x) :=
        fun h => hx ((M.eraseEdge_invariant a x).mp h)
      simp only [j,rep,dite_eq_right hx,dite_eq_right hx']
  have hj : M.components ≤ Setoid.ker j := by
    apply M.components_le
    · intro x
      have hh := hf (swap a (M.edge a) x) (M.face x) (by
        have hz := (SameCycle.rfl (f := M.face * swap a (M.edge a))
          (x := swap a (M.edge a) x)).apply_right
        simpa only [mul_apply,swap_apply_self] using hz)
      exact (hswap x).symm.trans hh
    · exact he
  let q : Quotient M.components → Quotient (M.eraseEdge a).components :=
    Quotient.lift j (fun _ _ h => hj h)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    refine ⟨Quotient.mk _ x.val,?_⟩
    change j x.val = Quotient.mk _ x
    simp only [j,rep,dite_eq_left x.property]
  let : Fintype (Quotient M.components) := Fintype.ofFinite _
  let : Fintype (Quotient (M.eraseEdge a).components) := Fintype.ofFinite _
  simpa only [← Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective q hq

lemma eraseEdge_component_witness (hne : ¬ M.face.SameCycle a (M.edge a))
    (hfixed : ¬ (M.face a = a ∧ M.face (M.edge a) = M.edge a)) :
    ∃ c : {x // OffPair a (M.edge a) x},
      (M.face * swap a (M.edge a)).SameCycle a c.val ∧
      (M.face * swap a (M.edge a)).SameCycle (M.edge a) c.val := by
  have hab : (M.face * swap a (M.edge a)).SameCycle a (M.edge a) :=
    sameCycle_after_swap_right M.face hne
  have hfa : M.face a ≠ M.edge a := by
    intro he; apply hne; rw [← he]; exact SameCycle.rfl.apply_right
  have hfb : M.face (M.edge a) ≠ a := by
    intro he
    have hh := (SameCycle.rfl (f := M.face) (x := M.edge a)).apply_right
    rw [he] at hh
    exact hne hh.symm
  by_cases haa : M.face a = a
  · have hbb : M.face (M.edge a) ≠ M.edge a := fun h => hfixed ⟨haa,h⟩
    have hc : (M.face * swap a (M.edge a)).SameCycle a (M.face (M.edge a)) := by
      simpa only [mul_apply,swap_apply_left] using
        (SameCycle.rfl (f := M.face * swap a (M.edge a)) (x := a)).apply_right
    exact ⟨⟨M.face (M.edge a),hfb,hbb⟩,hc,hab.symm.trans hc⟩
  · have hc : (M.face * swap a (M.edge a)).SameCycle (M.edge a) (M.face a) := by
      simpa only [mul_apply,swap_apply_right] using
        (SameCycle.rfl (f := M.face * swap a (M.edge a)) (x := M.edge a)).apply_right
    exact ⟨⟨M.face a,haa,hfa⟩,hab.trans hc,hc⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseGenus
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (a : D)

lemma eraseEdge_euler (hne : ¬ M.face.SameCycle a (M.edge a))
    (hfixed : ¬ (M.face a = a ∧ M.face (M.edge a) = M.edge a)) :
    (M.eraseEdge a).euler = M.euler := by
  have hfa : M.face a ≠ M.edge a := by
    intro he; apply hne; rw [← he]; exact SameCycle.rfl.apply_right
  have hfb : M.face (M.edge a) ≠ a := by
    intro he
    have hh := (SameCycle.rfl (f := M.face) (x := M.edge a)).apply_right
    rw [he] at hh
    exact hne hh.symm
  have hv : M.vertex a ≠ a := hfb
  have hf : (M.face * swap a (M.edge a)) a ≠ a := by
    simpa only [mul_apply,swap_apply_left] using hfb
  have hbvp : bypass M.vertex a (M.edge a) ≠ M.edge a := by
    rw [bypass_away _ _ _ (M.edge_ne a)]
    simp only [vertex,mul_apply,M.edge_edge]
    by_cases h : M.face a = a
    · rw [ite_eq_left h]; exact fun hb => hfixed ⟨h,hb⟩
    · rw [ite_eq_right h]; exact hfa
  have hbfp : bypass (M.face * swap a (M.edge a)) a (M.edge a) ≠ M.edge a := by
    simpa only [bypass_away _ _ _ (M.edge_ne a),vertex,mul_apply,M.edge_edge,
      swap_apply_right,swap_apply_left] using hbvp
  have hcV := erasePair_cycles M.vertex (M.edge_ne a).symm hv hbvp
  have hcF := erasePair_cycles (M.face * swap a (M.edge a)) (M.edge_ne a).symm hf hbfp
  have hm := cycles_merge_right M.face hne
  have hD := card_offPair (M.edge_ne a).symm
  rw [euler,euler,M.eraseEdge_vertex_perm a,hcV]
  change cycles M.vertex + cycles (erasePair (M.face * swap a (M.edge a)) (M.edge_ne a).symm) - _ = _
  rw [hcF]
  omega

/-- Deleting an edge separating two distinct face cycles preserves actual
combinatorial genus zero, including the component consisting of two monogons. -/
theorem eraseEdge_genusZero (hG : M.GenusZero)
    (hne : ¬ M.face.SameCycle a (M.edge a)) : (M.eraseEdge a).GenusZero := by
  by_cases hfixed : M.face a = a ∧ M.face (M.edge a) = M.edge a
  · have hinv := offPair_invariant hfixed.1 hfixed.2
    have heq : M.eraseEdge a = M.restrict (OffPair a (M.edge a)) hinv (M.eraseEdge_invariant a) := by
      apply PictureMap.ext
      · ext x
        change bypassPair (M.face * swap a (M.edge a)) a (M.edge a) x.val = M.face x.val
        have hx := (hinv x.val).mpr x.property
        rw [bypassPair,bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
        simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,
          ite_eq_right hx.1,ite_eq_right hx.2]
      · rfl
    rw [heq]
    exact M.restrict_genusZero _ hG hinv (M.eraseEdge_invariant a)
  · obtain ⟨c,ha,hb⟩ := M.eraseEdge_component_witness a hne hfixed
    have hc := M.eraseEdge_components_le a c ha hb
    have he := M.eraseEdge_euler a hne hfixed
    have hh := (M.eraseEdge a).euler_le
    change M.euler = _ at hG
    change (M.eraseEdge a).euler = _
    omega

end HyperbolicObstruction.PictureSwitch.PictureMap
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseCount
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma erasePair_cycles_le (p : Perm D) {a b : D} (hab : a ≠ b) :
    cycles (erasePair p hab) ≤ cycles p := by
  let q := bypassPair p a b
  have hqA : q a = a := bypassPair_a p hab
  have hqB : q b = b := bypassPair_b p a b
  let s := q.subtypePerm (p := fun x => ¬ OffPair a b x)
    (fun x => not_congr (offPair_invariant hqA hqB x))
  have hc : cycles q = cycles (erasePair p hab) + cycles s := by
    simpa only [cycles_eq_card_classes,erasePair,q,s] using
      (cycles_subtype_split (P := OffPair a b) q (offPair_invariant hqA hqB))
  have hs : s = 1 := by
    ext x
    change q x.val = x.val
    have hx : x.val = a ∨ x.val = b := by
      have hh := x.property
      unfold OffPair at hh
      tauto
    rcases hx with hx | hx
    · rw [hx,hqA]
    · rw [hx,hqB]
  have hcard : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have hsC : cycles s = 2 := by rw [hs]; simp [cycles,defect,hcard]
  have hqC : cycles q ≤ cycles p + 2 := by
    change cycles (bypass (bypass p a) b) ≤ _
    rw [bypass_cycles,bypass_cycles]
    split_ifs <;> omega
  rw [hsC] at hc
  omega

namespace PictureMap
lemma eraseEdge_faces_le (M : PictureMap D) (a : D)
    (hne : ¬ M.face.SameCycle a (M.edge a)) :
    cycles (M.eraseEdge a).face + 1 ≤ cycles M.face := by
  have h₁ := erasePair_cycles_le (M.face*swap a (M.edge a)) (M.edge_ne a).symm
  have h₂ := cycles_merge_right M.face hne
  change cycles (erasePair (M.face*swap a (M.edge a)) (M.edge_ne a).symm) + 1 ≤ _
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


-- SOURCE OAI.Geometry.HyperbolicGroups.FaceWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D C V : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap

/-- A literal closed target walk on each source face: the next side starts
where this side ends. This imposes no injectivity or normal form. -/
def FaceClosed (M : PictureMap D) (source target : D → V) : Prop :=
  ∀ x, source (M.face x) = target x

/-- The indexed target occurrence stays constant around each source face.
Distinct occurrence indices remain distinct even if their labels agree. -/
def FaceKind (M : PictureMap D) (kind : D → C) : Prop := ∀ x, kind (M.face x) = kind x

omit [DecidableEq D] in
lemma kind_cycle {M : PictureMap D} {kind : D → C} (hk : M.FaceKind kind)
    {a b : D} (h : M.face.SameCycle a b) : kind a = kind b := by
  exact (sameCycle_le_of_apply (s := Setoid.ker kind) (fun x => (hk x).symm)) h

omit [Fintype D] in
lemma splice_closed {M : PictureMap D} {source target : D → V}
    (hclosed : M.FaceClosed source target) {a b : D} (hab : target a = target b) :
    (M.splice a b).FaceClosed source target := by
  intro x
  change source (M.face (swap a b x)) = target x
  rw [hclosed,Equiv.apply_swap_eq_self hab]

omit [Fintype D] in
lemma splice_kind {M : PictureMap D} {kind : D → C} (hk : M.FaceKind kind)
    {a b : D} (hab : kind a = kind b) : (M.splice a b).FaceKind kind := by
  intro x
  change kind (M.face (swap a b x)) = kind x
  rw [hk,Equiv.apply_swap_eq_self hab]

/-- Split repeated vertex visits in selected kinds of closed polygon walks.
Only face permutations change; all oriented steps, occurrence indices, edge
pairings and therefore every additive cone-step chain are retained literally.
Unselected faces retain their entire cyclic parametrization. The normalization
is a finite maximization, not an assumed simple-polygon representative. -/
theorem normalize_simple_faces (M : PictureMap D) (hG : M.GenusZero)
    (source target : D → V) (hc : M.FaceClosed source target)
    (kind : D → C) (hk : M.FaceKind kind) (free : C → Bool) :
    ∃ N : PictureMap D,
      N.edge = M.edge ∧ N.GenusZero ∧ N.FaceClosed source target ∧ N.FaceKind kind ∧
      (∀ x, free (kind x) = false → N.face x = M.face x) ∧
      ∀ a b, free (kind a) = true → N.face.SameCycle a b → target a = target b → a = b := by
  classical
  let good : PictureMap D → Prop := fun N =>
    N.edge = M.edge ∧ N.GenusZero ∧ N.FaceClosed source target ∧ N.FaceKind kind ∧
      ∀ x, free (kind x) = false → N.face x = M.face x
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,hG,hc,hk,fun _ _ => rfl⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => cycles N.face) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  refine ⟨N,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,?_⟩
  intro a b ha hab ht
  by_contra hne
  have hk' : kind a = kind b := kind_cycle hn.2.2.2.1 hab
  have hsplit : good (N.splice a b) := by
    refine ⟨hn.1,N.split_genusZero hn.2.1 a b hne hab,
      splice_closed hn.2.2.1 ht,splice_kind hn.2.2.2.1 hk',?_⟩
    intro x hx
    have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
    have hxb : x ≠ b := by intro he; rw [he,← hk',ha] at hx; cases hx
    change N.face (swap a b x) = M.face x
    rw [swap_apply_of_ne_of_ne hxa hxb]
    exact hn.2.2.2.2 x hx
  have hmem : N.splice a b ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hsplit
  have hbound := hmax (N.splice a b) hmem
  have hinc := cycles_split_right N.face hne hab
  change cycles (N.face * swap a b) ≤ cycles N.face at hbound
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


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkCell
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r

/-- Indexed oriented steps in polygonal cells, with selected cells permitted
to have arbitrary closed template walks. In the cone target these are precisely
top-cone walks; all fan triangles and decoration disks are frozen. Template
vertices retain their occurrence index, while `vertex` is their actual image
in the target one-skeleton. These are incidence definitions, not diagram or
normal-form hypotheses. -/
structure WalkCellTarget (S : Type v) (C : Type w) (W : Type z) (L : Type k)
    (V : Type t) (A : Type r) [AddCommMonoid A] where
  kind : S → C
  free : C → Bool
  front : S → W
  back : S → W
  vertex : W → V
  label : S → L
  start : L → V
  rev : L → L
  rev_rev : ∀ l, rev (rev l) = l
  front_label : ∀ s, start (label s) = vertex (front s)
  back_label : ∀ s, start (rev (label s)) = vertex (back s)
  opposite : S → S
  opposite_kind : ∀ s, kind (opposite s) = kind s
  opposite_front : ∀ s, front (opposite s) = back s
  opposite_back : ∀ s, back (opposite s) = front s
  opposite_label : ∀ s, label (opposite s) = rev (label s)
  loopless : ∀ s, free (kind s) = true → front s ≠ back s
  simple : ∀ s t, free (kind s) = true → kind s = kind t →
    front s = front t → back s = back t → s = t
  weight : S → A
  opposite_weight : ∀ s, free (kind s) = true → weight s + weight (opposite s) = 0

variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

structure WalkPicture (T : WalkCellTarget S C W L V A) where
  Dart : Type u
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  index : Dart → S
  closed : pairing.FaceClosed (T.front ∘ index) (T.back ∘ index)
  kind : pairing.FaceKind (T.kind ∘ index)
  paired : ∀ x, T.label (index (pairing.edge x)) = T.rev (T.label (index x))
  genusZero : pairing.GenusZero
attribute [instance] WalkPicture.finite WalkPicture.decEq

namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

def chain : A := ∑ x : P.Dart, T.weight (P.index x)
def Simple : Prop := ∀ a b, T.free (T.kind (P.index a)) = true →
  P.pairing.face.SameCycle a b → T.back (P.index a) = T.back (P.index b) → a = b
def NoBigon : Prop := ∀ a, T.free (T.kind (P.index a)) = true →
  P.pairing.face (P.pairing.face a) ≠ a
def Reduced : Prop := ∀ a, T.free (T.kind (P.index a)) = true →
  P.index (P.pairing.edge a) ≠ T.opposite (P.index a)

/-- Retain every individual surviving step and EVERY frozen face. Only free
cone steps may disappear; on frozen faces the original cyclic indexing is
retained exactly, not just up to a word or a chain class. -/
structure Retains (Q : WalkPicture.{u} T) where
  map : Q.Dart → P.Dart
  injective : Function.Injective map
  index : ∀ x, Q.index x = P.index (map x)
  face : ∀ x, T.free (T.kind (Q.index x)) = false →
    map (Q.pairing.face x) = P.pairing.face (map x)
  complete : ∀ x, T.free (T.kind (P.index x)) = false → ∃ y, map y = x

def Retains.refl : P.Retains P :=
  ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl,fun x _ => ⟨x,rfl⟩⟩

def Retains.trans {Q R : WalkPicture.{u} T} (hPQ : P.Retains Q) (hQR : Q.Retains R) :
    P.Retains R := by
  refine ⟨hPQ.map ∘ hQR.map,hPQ.injective.comp hQR.injective,?_,?_,?_⟩
  · intro x; exact (hQR.index x).trans (hPQ.index (hQR.map x))
  · intro x hx
    change hPQ.map (hQR.map (R.pairing.face x)) = _
    rw [hQR.face x hx]
    exact hPQ.face (hQR.map x) (by rw [← hQR.index]; exact hx)
  · intro x hx
    obtain ⟨y,hy⟩ := hPQ.complete x hx
    obtain ⟨z,hz⟩ := hQR.complete y (by rw [hPQ.index,hy]; exact hx)
    exact ⟨z,by simp only [Function.comp_apply,hz,hy]⟩

lemma respects : P.pairing.Respects (T.label ∘ P.index) T.start T.rev := by
  constructor
  · intro x
    change T.start (T.label (P.index (P.pairing.face (P.pairing.edge x)))) = _
    have hc := P.closed (P.pairing.edge x)
    dsimp only [Function.comp_apply] at hc
    rw [T.front_label,hc,← T.back_label,P.paired,T.rev_rev]
    rfl
  · exact P.paired

lemma nonmonogon {x : P.Dart} (hx : T.free (T.kind (P.index x)) = true) :
    P.pairing.face x ≠ x := by
  intro he
  have hc := P.closed x
  change T.front (P.index (P.pairing.face x)) = T.back (P.index x) at hc
  rw [he] at hc
  exact T.loopless (P.index x) hx hc

lemma free_face {x : P.Dart} (hx : T.free (T.kind (P.index x)) = true) :
    T.free (T.kind (P.index (P.pairing.face x))) = true := by
  change T.free ((T.kind ∘ P.index) (P.pairing.face x)) = true
  rw [P.kind]; exact hx

lemma bigon_opposite {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) :
    P.index (P.pairing.face a) = T.opposite (P.index a) := by
  apply T.simple _ _ (P.free_face ha)
  · exact (P.kind a).trans (T.opposite_kind (P.index a)).symm
  · exact (P.closed a).trans (T.opposite_front (P.index a)).symm
  · have hc := P.closed (P.pairing.face a)
    dsimp only [Function.comp_apply] at hc
    rw [← hc,h₂,T.opposite_back]

/-- The finite splitting producer acts on template vertices, NOT quotient
letter vertices. Consequently a top can never acquire a false repeated
visit merely because several numerical generator labels coincide. -/
theorem makeSimple : ∃ Q : WalkPicture.{u} T,
    Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.chain = P.chain := by
  obtain ⟨N,hE,hG,hC,hK,hF,hS⟩ := P.pairing.normalize_simple_faces P.genusZero
    (T.front ∘ P.index) (T.back ∘ P.index) P.closed (T.kind ∘ P.index) P.kind T.free
  let Q : WalkPicture.{u} T := {
    Dart := P.Dart
    pairing := N
    index := P.index
    closed := hC
    kind := hK
    paired := by intro x; rw [hE]; exact P.paired x
    genusZero := hG }
  exact ⟨Q,⟨⟨id,Function.injective_id,fun _ => rfl,hF,fun x _ => ⟨x,rfl⟩⟩⟩,hS,rfl⟩

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MergeWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D C L V : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable {M : PictureMap D} {a b : D} (h : M.MergeSide a b)

lemma mergeEdge_respects {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) :
    (M.mergeEdge h).Respects (label ∘ Subtype.val) start rev := by
  constructor
  · intro x
    have hc : M.vertex.SameCycle x.val ((M.mergeEdge h).vertex x).val := by
      apply (erasePair_orbits M.vertex h.ne x ((M.mergeEdge h).vertex x)).mp
      rw [← M.mergeEdge_vertex h]
      exact SameCycle.rfl.apply_right
    exact ((sameCycle_le_of_apply (s := Setoid.ker (start ∘ label))
      (fun x => (hM.1 x).symm)) hc).symm
  · intro x
    exact hM.2 x.val

lemma mergeEdge_kind {kind : D → C} (hk : M.FaceKind kind) (hab : kind a = kind b) :
    (M.mergeEdge h).FaceKind (kind ∘ Subtype.val) := by
  intro x
  have hc : (M.splice a b).face.SameCycle x.val ((M.mergeEdge h).face x).val := by
    exact (erasePair_orbits (M.face * swap a b) h.ne x ((M.mergeEdge h).face x)).mp SameCycle.rfl.apply_right
  exact (kind_cycle (splice_kind hk hab) hc).symm

omit [Fintype D] in
lemma mergeEdge_face_of_away (x : {x // OffPair a b x})
    (ha : M.face x.val ≠ a) (hb : M.face x.val ≠ b) :
    ((M.mergeEdge h).face x).val = M.face x.val := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face x.val
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,ite_eq_right ha,ite_eq_right hb]

omit [Fintype D] in
lemma mergeEdge_face_hit_left (x : {x // OffPair a b x})
    (hx : M.face x.val = a) : ((M.mergeEdge h).face x).val = M.face b := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face b
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,hx,ite_eq_left,
    swap_apply_left,ite_eq_right h.right_nonmonogon]

omit [Fintype D] in
lemma mergeEdge_face_hit_right (x : {x // OffPair a b x})
    (hx : M.face x.val = b) : ((M.mergeEdge h).face x).val = M.face a := by
  change bypass (bypass (M.face * swap a b) a) b x.val = M.face a
  rw [bypass_away _ _ _ x.property.2,bypass_away _ _ _ x.property.1]
  simp only [mul_apply,swap_apply_of_ne_of_ne x.property.1 x.property.2,hx,ite_eq_right h.ne.symm,ite_eq_left]
  exact h.crossed_b

omit [Fintype D] in
/-- Closure in indexed template vertices is retained even though adjacent
polygons belonging to OTHER occurrences use different template vertex types.
Only the two cancelling sides need agree as opposite template steps. -/
lemma mergeEdge_closed_local {source target : D → V} (hc : M.FaceClosed source target)
    (ha : source a = target b) (hb : source b = target a) :
    (M.mergeEdge h).FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) := by
  intro x
  change source ((M.mergeEdge h).face x).val = target x.val
  by_cases hxa : M.face x.val = a
  · rw [mergeEdge_face_hit_left h x hxa,hc,← ha]
    exact (congrArg source hxa).symm.trans (hc x.val)
  by_cases hxb : M.face x.val = b
  · rw [mergeEdge_face_hit_right h x hxb,hc,← hb]
    exact (congrArg source hxb).symm.trans (hc x.val)
  · rw [mergeEdge_face_of_away h x hxa hxb,hc]

omit [Fintype D] in
/-- Any frozen kind disjoint from the cancelled kind retains its complete
face cycles and side indices under the common-side cancellation. -/
lemma mergeEdge_face_frozen {kind : D → C} (hk : M.FaceKind kind)
    (free : C → Bool) (ha : free (kind a) = true) (hb : free (kind b) = true)
    (x : {x // OffPair a b x}) (hx : free (kind x.val) = false) :
    ((M.mergeEdge h).face x).val = M.face x.val := by
  apply mergeEdge_face_of_away h x
  · intro he
    have hh := congrArg free (hk x.val)
    rw [he,ha,hx] at hh
    cases hh
  · intro he
    have hh := congrArg free (hk x.val)
    rw [he,hb,hx] at hh
    cases hh

/-- Closed target face walks remain closed after deleting the common side.
This uses only edge reversal and original closure, and is unaffected by any
other common vertices or edges of the two polygons. -/
lemma mergeEdge_closed {source target : D → V} (hc : M.FaceClosed source target)
    (he : ∀ x, source (M.edge x) = target x) :
    (M.mergeEdge h).FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) := by
  have hv : ∀ x, source (M.vertex x) = source x := by
    intro x
    change source (M.face (M.edge x)) = source x
    rw [hc,← he,M.edge_edge]
  intro x
  let y := (M.mergeEdge h).edge x
  have hcyc : M.vertex.SameCycle y.val ((M.mergeEdge h).vertex y).val := by
    apply (erasePair_orbits M.vertex h.ne y ((M.mergeEdge h).vertex y)).mp
    rw [← M.mergeEdge_vertex h]
    exact SameCycle.rfl.apply_right
  have hs := (sameCycle_le_of_apply (s := Setoid.ker source) (fun x => (hv x).symm)) hcyc
  have hface : (M.mergeEdge h).vertex y = (M.mergeEdge h).face x := by
    change (M.mergeEdge h).face ((M.mergeEdge h).edge ((M.mergeEdge h).edge x)) = _
    rw [edge_edge]
  change source ((M.mergeEdge h).face x).val = target x.val
  rw [hface] at hs
  exact hs.symm.trans (he x.val)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BigonRemove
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
variable {M : PictureMap D} {a b : D}

structure Bigon (a b : D) : Prop where
  ne : a ≠ b
  forward : M.face a = b
  backward : M.face b = a

namespace Bigon
variable (h : M.Bigon a b)
include h

lemma face_invariant (x : D) : OffPair a b (M.face x) ↔ OffPair a b x := by
  have h₁ : M.face x = a ↔ x = b := by rw [← h.backward]; exact M.face.apply_eq_iff_eq
  have h₂ : M.face x = b ↔ x = a := by rw [← h.forward]; exact M.face.apply_eq_iff_eq
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

lemma switching_vertex : M.vertex.SameCycle a (M.edge b) := by
  have hh : M.vertex (M.edge b) = a := by rw [vertex,mul_apply,M.edge_edge,h.backward]
  exact (hh ▸ (SameCycle.rfl (x := M.edge b)).apply_right).symm

variable [DecidableEq D]

lemma switched_pair : (M.switch a (M.edge b)).edge a = b := by
  change swap a (M.edge b) (M.edge (swap a (M.edge b) a)) = b
  rw [swap_apply_left,M.edge_edge,swap_apply_of_ne_of_ne h.ne.symm (M.edge_ne b).symm]

lemma switched_back : (M.switch a (M.edge b)).edge b = a := by
  have hh := congrArg (M.switch a (M.edge b)).edge h.switched_pair
  simpa only [edge_edge] using hh.symm

lemma edge_invariant (x : D) : OffPair a b ((M.switch a (M.edge b)).edge x) ↔ OffPair a b x := by
  have h₁ : (M.switch a (M.edge b)).edge x = a ↔ x = b := by
    simpa only [h.switched_back] using ((M.switch a (M.edge b)).edge.apply_eq_iff_eq (x := x) (y := b))
  have h₂ : (M.switch a (M.edge b)).edge x = b ↔ x = a := by
    simpa only [h.switched_pair] using ((M.switch a (M.edge b)).edge.apply_eq_iff_eq (x := x) (y := a))
  simp only [OffPair,ne_eq,h₁,h₂,and_comm]

/-- The zero-chain backtracking bigon is first pinched off by a legal vertex
switch and then deleted as a whole component. Its other edge contacts need
not initially meet one another. -/
def remove : PictureMap {x // OffPair a b x} :=
  (M.switch a (M.edge b)).restrict (OffPair a b) h.face_invariant h.edge_invariant

lemma remove_face (x : {x // OffPair a b x}) : (h.remove.face x).val = M.face x.val := rfl

lemma remove_genusZero [Fintype D] (hG : M.GenusZero) : h.remove.GenusZero := by
  exact (M.switch a (M.edge b)).restrict_genusZero (OffPair a b)
    (M.switch_genusZero_general hG a (M.edge b) h.switching_vertex)
    h.face_invariant h.edge_invariant

lemma remove_respects {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hab : label a = rev (label b)) :
    h.remove.Respects (label ∘ Subtype.val) start rev := by
  have hs := switch_respects hM (a := a) (b := M.edge b) (hab.trans (hM.2 b).symm)
  exact ⟨fun x => hs.1 x.val,fun x => hs.2 x.val⟩

lemma remove_closed {V : Type*} {source target : D → V}
    (hc : M.FaceClosed source target) : h.remove.FaceClosed (source ∘ Subtype.val) (target ∘ Subtype.val) :=
  fun x => hc x.val

lemma remove_kind {C : Type*} {kind : D → C} (hk : M.FaceKind kind) :
    h.remove.FaceKind (kind ∘ Subtype.val) := fun x => hk x.val

end Bigon
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkCancel
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma free_of_opposite {a b : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hab : P.index b = T.opposite (P.index a)) : T.free (T.kind (P.index b)) = true := by
  rw [hab,T.opposite_kind]; exact ha

lemma reverse_label {a b : P.Dart} (hab : P.index b = T.opposite (P.index a)) :
    T.label (P.index a) = T.rev (T.label (P.index b)) := by
  rw [hab,T.opposite_label,T.rev_rev]

def deletedBigon {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) : WalkPicture.{u} T := by
  let h : P.pairing.Bigon a (P.pairing.face a) :=
    ⟨(P.nonmonogon ha).symm,rfl,h₂⟩
  exact {
    Dart := {x : P.Dart // OffPair a (P.pairing.face a) x}
    pairing := h.remove
    index := P.index ∘ Subtype.val
    closed := h.remove_closed P.closed
    kind := h.remove_kind P.kind
    paired := (h.remove_respects P.respects (P.reverse_label (P.bigon_opposite ha h₂))).2
    genusZero := h.remove_genusZero P.genusZero }

lemma deletedBigon_retains {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) :
    Nonempty (P.Retains (P.deletedBigon ha h₂)) := by
  refine ⟨⟨Subtype.val,Subtype.val_injective,fun _ => rfl,fun _ _ => rfl,?_⟩⟩
  intro x hx
  have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
  have hxb : x ≠ P.pairing.face a := by intro he; rw [he,P.free_face ha] at hx; cases hx
  exact ⟨⟨x,hxa,hxb⟩,rfl⟩

lemma deletedBigon_chain {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) : (P.deletedBigon ha h₂).chain = P.chain := by
  change (∑ x : {x : P.Dart // OffPair a (P.pairing.face a) x}, T.weight (P.index x.val)) =
    ∑ x : P.Dart, T.weight (P.index x)
  apply sum_offPair (P.nonmonogon ha).symm (T.weight ∘ P.index)
  change T.weight (P.index a) + T.weight (P.index (P.pairing.face a)) = 0
  rw [P.bigon_opposite ha h₂]
  exact T.opposite_weight _ ha

lemma mergeSide {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    P.pairing.MergeSide a (P.pairing.edge a) :=
  ⟨rfl,hf,P.nonmonogon ha,P.nonmonogon (P.free_of_opposite ha hop)⟩

def cancelledSide {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) : WalkPicture.{u} T := by
  let h := P.mergeSide ha hop hf
  exact {
    Dart := {x : P.Dart // OffPair a (P.pairing.edge a) x}
    pairing := P.pairing.mergeEdge h
    index := P.index ∘ Subtype.val
    closed := PictureMap.mergeEdge_closed_local h P.closed
      (by change T.front (P.index a) = T.back (P.index (P.pairing.edge a)); rw [hop,T.opposite_back])
      (by change T.front (P.index (P.pairing.edge a)) = T.back (P.index a); rw [hop,T.opposite_front])
    kind := PictureMap.mergeEdge_kind h P.kind
      (by change T.kind (P.index a) = T.kind (P.index (P.pairing.edge a)); rw [hop,T.opposite_kind])
    paired := (PictureMap.mergeEdge_respects h P.respects).2
    genusZero := P.pairing.mergeEdge_genusZero h P.genusZero }

lemma cancelledSide_retains {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    Nonempty (P.Retains (P.cancelledSide ha hop hf)) := by
  refine ⟨⟨Subtype.val,Subtype.val_injective,fun _ => rfl,?_,?_⟩⟩
  · intro x hx
    exact PictureMap.mergeEdge_face_frozen (P.mergeSide ha hop hf) P.kind T.free ha
      (P.free_of_opposite ha hop) x hx
  · intro x hx
    have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
    have hxb : x ≠ P.pairing.edge a := by
      intro he; rw [he,P.free_of_opposite ha hop] at hx; cases hx
    exact ⟨⟨x,hxa,hxb⟩,rfl⟩

lemma cancelledSide_chain {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a))
    (hf : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    (P.cancelledSide ha hop hf).chain = P.chain := by
  change (∑ x : {x : P.Dart // OffPair a (P.pairing.edge a) x}, T.weight (P.index x.val)) =
    ∑ x : P.Dart, T.weight (P.index x)
  apply sum_offPair (P.pairing.edge_ne a).symm (T.weight ∘ P.index)
  change T.weight (P.index a) + T.weight (P.index (P.pairing.edge a)) = 0
  rw [hop]
  exact T.opposite_weight _ ha

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkNormal
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma simple_front (hs : P.Simple) {a b : P.Dart}
    (ha : T.free (T.kind (P.index a)) = true)
    (hab : P.pairing.face.SameCycle a b)
    (he : T.front (P.index a) = T.front (P.index b)) : a = b := by
  apply P.pairing.face.symm.injective
  apply hs
  · have hk := P.kind (P.pairing.face.symm a)
    dsimp only [Function.comp_apply] at hk
    rw [Equiv.apply_symm_apply] at hk
    rw [← hk]; exact ha
  · exact hab.symm_apply_left.symm_apply_right
  · have hca := P.closed (P.pairing.face.symm a)
    have hcb := P.closed (P.pairing.face.symm b)
    dsimp only [Function.comp_apply] at hca hcb
    rw [Equiv.apply_symm_apply] at hca hcb
    exact hca.symm.trans (he.trans hcb)

lemma opposite_distinct_faces (hs : P.Simple) (hn : P.NoBigon) {a : P.Dart}
    (ha : T.free (T.kind (P.index a)) = true)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a)) :
    ¬ P.pairing.face.SameCycle a (P.pairing.edge a) := by
  intro hf
  have h₁ : P.pairing.face a = P.pairing.edge a := by
    apply P.simple_front hs (P.free_face ha) hf.apply_left
    exact (P.closed a).trans (by change T.back (P.index a) = _; rw [hop,T.opposite_front])
  have h₂ : P.pairing.face (P.pairing.edge a) = a := by
    apply P.simple_front hs (P.free_face (P.free_of_opposite ha hop)) hf.symm.apply_left
    exact (P.closed (P.pairing.edge a)).trans (by change T.back (P.index (P.pairing.edge a)) = _; rw [hop,T.opposite_back])
  exact hn a ha (by rw [h₁,h₂])

/-- Top-walk surgery terminates on actual corner cardinality. It splits
repeated template vertices, removes free backtracks and cancels a shared
macro side of one occurrence even when the surrounding simple polygons
are different. There is no assumed minimality or desired normal form here.
All frozen faces and their individual side indices survive the surgery,
and the exact signed elementary cone chain is unchanged. -/
theorem normalize : ∃ Q : WalkPicture.{u} T,
    Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧ Q.Reduced ∧ Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      ∃ Q : WalkPicture.{u} T,
        Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧ Q.Reduced ∧ Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn
      obtain ⟨P',⟨hret⟩,hs,hc⟩ := P.makeSimple
      have hle : Fintype.card P'.Dart ≤ n := by
        rw [← hn]
        exact Fintype.card_le_of_injective _ hret.injective
      by_cases hnb : P'.NoBigon
      · by_cases hred : P'.Reduced
        · exact ⟨P',⟨hret⟩,hs,hnb,hred,hc⟩
        · obtain ⟨a,ha⟩ := not_forall.mp hred
          have ha : T.free (T.kind (P'.index a)) = true ∧
              P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := by
            simpa only [Classical.not_imp,not_not] using ha
          have hf := P'.opposite_distinct_faces hs hnb ha.1 ha.2
          let P₀ := P'.cancelledSide ha.1 ha.2 hf
          have hsmall : Fintype.card P₀.Dart < n := by
            apply lt_of_lt_of_le _ hle
            exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
          obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqc⟩ := ih _ hsmall P₀ rfl
          obtain ⟨hcancel⟩ := P'.cancelledSide_retains ha.1 ha.2 hf
          exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hcancel hq)⟩,hqs,hqn,hqr,
            hqc.trans ((P'.cancelledSide_chain ha.1 ha.2 hf).trans hc)⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hnb
        have ha : T.free (T.kind (P'.index a)) = true ∧
            P'.pairing.face (P'.pairing.face a) = a := by
          simpa only [Classical.not_imp,not_not] using ha
        let P₀ := P'.deletedBigon ha.1 ha.2
        have hsmall : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le _ hle
          exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
        obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqc⟩ := ih _ hsmall P₀ rfl
        obtain ⟨hdel⟩ := P'.deletedBigon_retains ha.1 ha.2
        exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hdel hq)⟩,hqs,hqn,hqr,
          hqc.trans ((P'.deletedBigon_chain ha.1 ha.2).trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkRadial
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

def RadialInjective (apex : V → Bool) : Prop := ∀ a b,
  apex (T.start (T.label (P.index a))) = true → P.pairing.vertex.SameCycle a b →
    T.label (P.index a) = T.label (P.index b) → a = b

lemma makeSimpleRadial (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧
      Q.Simple ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
  obtain ⟨P',⟨hret⟩,hs,hc⟩ := P.makeSimple
  obtain ⟨N,hf,hN,hG,hinj⟩ := PictureMap.normalize_radial apex P'.respects P'.genusZero
    (fun x => hr (P'.index x))
  let Q : WalkPicture.{u} T := {
    Dart := P'.Dart
    pairing := N
    index := P'.index
    closed := by unfold PictureMap.FaceClosed; rw [hf]; exact P'.closed
    kind := by unfold PictureMap.FaceKind; rw [hf]; exact P'.kind
    paired := hN.2
    genusZero := hG }
  have hRQ : P'.Retains Q := {
    map := id
    injective := Function.injective_id
    index := fun _ => rfl
    face := fun x _ => congrArg (fun p : Perm P'.Dart => p x) hf
    complete := fun x _ => ⟨x,rfl⟩ }
  refine ⟨Q,⟨Retains.trans P hret hRQ⟩,?_,hinj,hc⟩
  change ∀ a b, _ → N.face.SameCycle a b → _ → a = b
  rw [hf]; exact hs

/-- Simultaneous macro simplicity, top-side cancellation, and radial-label
injectivity. Cross-pairing radial sides may create new cancellable macro
adjacencies; the induction re-tests and removes them rather than silently
assuming old reducedness survives a switch. -/
theorem normalize_radial (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧
      Q.Reduced ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧
        Q.Reduced ∧ Q.RadialInjective apex ∧ Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn
      obtain ⟨P',⟨hret⟩,hs,hrad,hc⟩ := P.makeSimpleRadial apex hr
      have hle : Fintype.card P'.Dart ≤ n := by
        rw [← hn]
        exact Fintype.card_le_of_injective _ hret.injective
      by_cases hnb : P'.NoBigon
      · by_cases hred : P'.Reduced
        · exact ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩
        · obtain ⟨a,ha⟩ := not_forall.mp hred
          have ha : T.free (T.kind (P'.index a)) = true ∧
              P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := by
            simpa only [Classical.not_imp,not_not] using ha
          have hf := P'.opposite_distinct_faces hs hnb ha.1 ha.2
          let P₀ := P'.cancelledSide ha.1 ha.2 hf
          have hsmall : Fintype.card P₀.Dart < n := by
            apply lt_of_lt_of_le _ hle
            exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
          obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqd,hqc⟩ := ih _ hsmall P₀ rfl
          obtain ⟨hcancel⟩ := P'.cancelledSide_retains ha.1 ha.2 hf
          exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hcancel hq)⟩,hqs,hqn,hqr,hqd,
            hqc.trans ((P'.cancelledSide_chain ha.1 ha.2 hf).trans hc)⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hnb
        have ha : T.free (T.kind (P'.index a)) = true ∧
            P'.pairing.face (P'.pairing.face a) = a := by
          simpa only [Classical.not_imp,not_not] using ha
        let P₀ := P'.deletedBigon ha.1 ha.2
        have hsmall : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le _ hle
          exact Fintype.card_subtype_lt (x := a) (by intro h; exact h.1 rfl)
        obtain ⟨Q,⟨hq⟩,hqs,hqn,hqr,hqd,hqc⟩ := ih _ hsmall P₀ rfl
        obtain ⟨hdel⟩ := P'.deletedBigon_retains ha.1 ha.2
        exact ⟨Q,⟨Retains.trans P hret (Retains.trans P' hdel hq)⟩,hqs,hqn,hqr,hqd,
          hqc.trans ((P'.deletedBigon_chain ha.1 ha.2).trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkClasses
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

abbrev Face := Quotient (SameCycle.setoid P.pairing.face)
abbrev Vertex := Quotient (SameCycle.setoid P.pairing.vertex)
noncomputable instance : Fintype P.Face := Fintype.ofFinite _
noncomputable instance : Fintype P.Vertex := Fintype.ofFinite _

def faceClass (x : P.Dart) : P.Face := Quotient.mk _ x
def vertexClass (x : P.Dart) : P.Vertex := Quotient.mk _ x

lemma faceClass_eq {x y : P.Dart} : P.faceClass x = P.faceClass y ↔ P.pairing.face.SameCycle x y :=
  Quotient.eq
lemma vertexClass_eq {x y : P.Dart} : P.vertexClass x = P.vertexClass y ↔ P.pairing.vertex.SameCycle x y :=
  Quotient.eq

lemma faceClass_out (x : P.Face) : P.faceClass x.out = x := Quotient.out_eq _
lemma vertexClass_out (x : P.Vertex) : P.vertexClass x.out = x := Quotient.out_eq _

lemma kind_cycle {x y : P.Dart} (h : P.pairing.face.SameCycle x y) :
    T.kind (P.index x) = T.kind (P.index y) := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm C)) P.kind h)

def faceKind : P.Face → C := Quotient.lift (T.kind ∘ P.index) (fun _ _ h => P.kind_cycle h)
lemma faceKind_mk (x : P.Dart) : P.faceKind (P.faceClass x) = T.kind (P.index x) := rfl

abbrev Link (z : P.Vertex) := {x : P.Dart // P.vertexClass x = z}

def linkNext (z : P.Vertex) : Perm (P.Link z) := P.pairing.vertex⁻¹.subtypePerm (by
  intro x
  have he : P.vertexClass (P.pairing.vertex⁻¹ x) = P.vertexClass x :=
    (P.vertexClass_eq).mpr (sameCycle_inv.mp ((SameCycle.rfl (x := x)).apply_left))
  rw [he])

lemma linkNext_val (z : P.Vertex) (x : P.Link z) : (P.linkNext z x).val = P.pairing.vertex⁻¹ x.val := rfl

lemma link_cyclic (z : P.Vertex) (x y : P.Link z) : ∃ k : ℕ, (P.linkNext z ^ k) x = y := by
  have hh : P.pairing.vertex⁻¹.SameCycle x.val y.val :=
    sameCycle_inv.mpr ((P.vertexClass_eq).mp (x.property.trans y.property.symm))
  have h : (P.linkNext z).SameCycle x y := hh.subtypePerm
  obtain ⟨k,_,_,hk⟩ := h.exists_pow_eq
  exact ⟨k,hk⟩

lemma link_card (z : P.Vertex) :
    Fintype.card (P.Link z) = Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle z.out x} := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.vertexClass_eq,P.vertexClass_out]
  exact eq_comm

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryFold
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
variable (M : PictureMap D) {a b : D} (hab : a ≠ b) (hnext : M.face a = b)

/-- Pinch the two consecutive boundary sides off as a genuine bigon. The
other side pairs are unchanged, and the remaining boundary bypasses them. -/
def boundaryPinch (_ : a ≠ b) (_ : M.face a = b) : PictureMap D := M.splice b (M.face⁻¹ a)

omit [Fintype D] in
lemma boundaryPinch_bigon : (M.boundaryPinch hab hnext).Bigon a b := by
  have har : a ≠ M.face⁻¹ a := by
    intro h
    have hh := congrArg M.face h
    simp only [Perm.inv_def,Equiv.apply_symm_apply] at hh
    exact hab (hnext.symm.trans hh).symm
  refine ⟨hab,?_,?_⟩
  · change M.face (swap b (M.face⁻¹ a) a) = b
    rw [swap_apply_of_ne_of_ne hab har,hnext]
  · change M.face (swap b (M.face⁻¹ a) b) = a
    rw [swap_apply_left,Perm.inv_def,Equiv.apply_symm_apply]

lemma boundaryPinch_genusZero (hG : M.GenusZero) : (M.boundaryPinch hab hnext).GenusZero := by
  by_cases he : b = M.face⁻¹ a
  · have he' : M.boundaryPinch hab hnext = M := by
      apply PictureMap.ext
      · ext x
        simp [boundaryPinch,splice,he]
      · rfl
    rwa [he']
  · apply M.split_genusZero hG b (M.face⁻¹ a) he
    have h₁ : M.face.SameCycle a b := hnext ▸ (SameCycle.rfl (f := M.face) (x := a)).apply_right
    have h₂ : M.face.SameCycle (M.face⁻¹ a) a := by
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using (SameCycle.rfl (f := M.face) (x := M.face⁻¹ a)).apply_right
    exact h₁.symm.trans h₂.symm

variable {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}

omit [Fintype D] in
lemma boundaryPinch_respects (hM : M.Respects label start rev)
    (hc : label a = rev (label b)) :
    (M.boundaryPinch hab hnext).Respects label start rev := by
  have hr : start (label (M.edge (M.face⁻¹ a))) = start (label a) := by
    have h := hM.1 (M.edge (M.face⁻¹ a))
    simpa only [vertex,mul_apply,M.edge_edge,Perm.inv_def,Equiv.apply_symm_apply] using h.symm
  have hv : start (label (M.edge b)) = start (label (M.edge (M.face⁻¹ a))) := by
    rw [hr,hM.2 b,← hc]
  constructor
  · intro x
    rw [boundaryPinch,M.splice_vertex,mul_apply,hM.1]
    exact Equiv.apply_swap_eq_self (v := start ∘ label) hv x
  · exact hM.2

/-- Literal free boundary cancellation, valid even when either canceled
side was paired to an interior side or to another part of the outside.
It is a genus-zero operation, not an assumed disk replacement. -/
def boundaryFold : PictureMap {x // OffPair a b x} :=
  (M.boundaryPinch_bigon hab hnext).remove

lemma boundaryFold_genusZero (hG : M.GenusZero) : (M.boundaryFold hab hnext).GenusZero :=
  (M.boundaryPinch_bigon hab hnext).remove_genusZero (M.boundaryPinch_genusZero hab hnext hG)

omit [Fintype D] in
lemma boundaryFold_respects (hM : M.Respects label start rev)
    (hc : label a = rev (label b)) :
    (M.boundaryFold hab hnext).Respects (label ∘ Subtype.val) start rev :=
  (M.boundaryPinch_bigon hab hnext).remove_respects (M.boundaryPinch_respects hab hnext hM hc) hc

omit [Fintype D] in
lemma boundaryFold_face (x : {x // OffPair a b x}) :
    (M.boundaryFold hab hnext).face x = erasePair M.face hab x := by
  apply Subtype.ext
  change M.face (swap b (M.face⁻¹ a) x.val) = bypassPair M.face a b x.val
  rw [bypassPair,bypass_away _ b x.val x.property.2,bypass_away M.face a x.val x.property.1]
  by_cases hx : M.face x.val = a
  · have hxr : x.val = M.face⁻¹ a := M.face.injective (by simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx)
    have hba : M.face b ≠ a := by
      intro h
      exact x.property.2 (M.face.injective (hx.trans h.symm))
    rw [ite_eq_left hx,hnext,ite_eq_left rfl,bypass_away M.face a b hab.symm,ite_eq_right hba,
      hxr,swap_apply_right]
  · have hxr : x.val ≠ M.face⁻¹ a := by intro h; apply hx; rw [h,Perm.inv_def,Equiv.apply_symm_apply]
    have hxb : M.face x.val ≠ b := by
      intro h
      exact x.property.1 (M.face.injective (h.trans hnext.symm))
    rw [swap_apply_of_ne_of_ne x.property.2 hxr,ite_eq_right hx,ite_eq_right hxb]

lemma boundaryFold_face_orbits (x y : {x // OffPair a b x}) :
    (M.boundaryFold hab hnext).face.SameCycle x y ↔ M.face.SameCycle x.val y.val := by
  have he : (M.boundaryFold hab hnext).face = erasePair M.face hab := by
    apply Equiv.ext
    exact M.boundaryFold_face hab hnext
  rw [he]
  exact erasePair_orbits M.face hab x y

omit [Fintype D] in
/-- No cell-side index on another face changes. This is the compatibility
needed to turn algebraic free reduction into an actual mapped disk picture. -/
lemma boundaryFold_other_face (x : {x // OffPair a b x})
    (hx : ¬ M.face.SameCycle a x.val) :
    ((M.boundaryFold hab hnext).face x).val = M.face x.val := by
  change M.face (swap b (M.face⁻¹ a) x.val) = M.face x.val
  apply congrArg M.face
  apply swap_apply_of_ne_of_ne x.property.2
  intro he
  apply hx
  rw [he]
  have hr : M.face.SameCycle (M.face⁻¹ a) a := by
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
      (SameCycle.rfl (f := M.face) (x := M.face⁻¹ a)).apply_right
  exact hr.symm

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FrozenWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

/-- Additional literal boundary indexing for the cells which are not free
macro walks. No normalization property is packaged into this data. -/
structure FrozenTarget (T : WalkCellTarget S C W L V A) where
  next : Perm S
  reverse : Perm S
  reverse_eq : ∀ s, reverse s = T.opposite s
  reverse_sq : reverse * reverse = 1
  reverse_next : ∀ s, reverse (next s) = next⁻¹ (reverse s)
  opposite_cycle : ∀ s, ¬ next.SameCycle s (reverse s)
  opposite_weight : ∀ s, T.weight s + T.weight (reverse s) = 0

namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

abbrev FrozenDart := {x : P.Dart // T.free (T.kind (P.index x)) = false}

def frozenFace : Perm P.FrozenDart := P.pairing.face.subtypePerm (by
  intro x
  change T.free ((T.kind ∘ P.index) (P.pairing.face x)) = false ↔ _
  rw [P.kind]; rfl)

lemma frozenFace_val (x : P.FrozenDart) : (P.frozenFace x).val = P.pairing.face x.val := rfl

/-- Frozen source faces use one complete indexed side cycle, without wrapping.
This property is imposed on raw cellular face maps, not on their reducedness. -/
def FrozenMapped (B : FrozenTarget T) : Prop :=
  IndexedFaceMap P.frozenFace B.next (P.index ∘ Subtype.val)

/-- Retain every surviving step, without changing any surviving frozen face.
Unlike the stronger `Retains`, this permits cancellation of entire frozen
faces. Protected outside faces will be retained separately at that boundary. -/
structure Survives (Q : WalkPicture.{u} T) where
  map : Q.Dart → P.Dart
  injective : Function.Injective map
  index : ∀ x, Q.index x = P.index (map x)
  face : ∀ x, T.free (T.kind (Q.index x)) = false →
    map (Q.pairing.face x) = P.pairing.face (map x)

variable {P}
def Retains.survives {Q : WalkPicture.{u} T} (h : P.Retains Q) : P.Survives Q :=
  ⟨h.map,h.injective,h.index,h.face⟩

variable (P)
def Survives.refl : P.Survives P :=
  ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl⟩

def Survives.trans {Q R : WalkPicture.{u} T} (hPQ : P.Survives Q) (hQR : Q.Survives R) :
    P.Survives R := by
  refine ⟨hPQ.map ∘ hQR.map,hPQ.injective.comp hQR.injective,?_,?_⟩
  · intro x; exact (hQR.index x).trans (hPQ.index (hQR.map x))
  · intro x hx
    change hPQ.map (hQR.map (R.pairing.face x)) = _
    rw [hQR.face x hx]
    exact hPQ.face (hQR.map x) (by rw [← hQR.index]; exact hx)

lemma Survives.frozenMapped {Q : WalkPicture.{u} T} (h : P.Survives Q)
    (B : FrozenTarget T) (hm : P.FrozenMapped B) : Q.FrozenMapped B := by
  let j : Q.FrozenDart → P.FrozenDart := fun x =>
    ⟨h.map x.val,by rw [← h.index]; exact x.property⟩
  have hj : ∀ x, j (Q.frozenFace x) = P.frozenFace (j x) := by
    intro x; apply Subtype.ext; exact h.face x.val x.property
  constructor
  · intro x
    change Q.index (Q.pairing.face x.val) = B.next (Q.index x.val)
    rw [h.index,h.face x.val x.property,h.index x.val]
    exact hm.commute (j x)
  · intro x y hxy he
    apply Subtype.ext
    apply h.injective
    have hh := hm.injective (semiconj_perm_sameCycle hj hxy)
    apply congrArg Subtype.val (hh ?_)
    change P.index (h.map x.val) = P.index (h.map y.val)
    rw [← h.index,← h.index]
    exact he

lemma opposite_frozen {a b : P.Dart} (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index b = T.opposite (P.index a)) : T.free (T.kind (P.index b)) = false := by
  rw [hop,T.opposite_kind]; exact ha

/-- Opposite frozen indexed sides determine the COMPLETE opposite faces,
inside the ambient mixed free/frozen picture. -/
theorem frozen_opposite_faces (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (a b : P.Dart) (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index b = T.opposite (P.index a)) :
    let a' : P.FrozenDart := ⟨a,ha⟩
    let I := {x : P.FrozenDart // P.frozenFace.SameCycle a' x}
    ∃ q : Perm I, ∃ v : I → P.Dart,
      PictureMap.OppositeFaces P.pairing.face q (fun x => x.val.val) v ∧
      v ⟨a',SameCycle.rfl⟩ = b ∧ ∀ x, P.index (v x) = T.opposite (P.index x.val.val) := by
  dsimp only
  let a' : P.FrozenDart := ⟨a,ha⟩
  let b' : P.FrozenDart := ⟨b,P.opposite_frozen ha hop⟩
  obtain ⟨q,v,hF,hb,hv⟩ := hm.opposite_faces B.reverse B.reverse_sq B.reverse_next
    B.opposite_cycle a' b' (by change P.index b = B.reverse (P.index a); rw [B.reverse_eq]; exact hop)
  refine ⟨q,fun x => (v x).val,?_,congrArg Subtype.val hb,?_⟩
  · refine ⟨Subtype.val_injective.comp Subtype.val_injective,
      Subtype.val_injective.comp hF.b_inj,?_,?_,?_,hF.cyclic⟩
    · intro x y he
      exact hF.disjoint x y (Subtype.ext he)
    · intro x
      exact congrArg Subtype.val (hF.a_face x)
    · intro x
      exact congrArg Subtype.val (hF.b_face x)
  · intro x
    exact (hv x).trans (B.reverse_eq _)

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
