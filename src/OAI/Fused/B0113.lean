-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0064
import OAI.Fused.B0008
import OAI.Fused.B0027
import OAI.Fused.B0063
import OAI.Fused.B0030
import OAI.Fused.B0101

-- SOURCE OAI.Geometry.HyperbolicGroups.PermErase
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma sameCycle_setoid_merge_left [Fintype D] (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) :
    SameCycle.setoid (swap a b * p) = glue (SameCycle.setoid p) a b := by
  let q := swap a b * p
  have hq : q.SameCycle a b := sameCycle_after_swap p h
  have hle : SameCycle.setoid p ≤ SameCycle.setoid q := by
    apply sameCycle_le_of_apply
    intro x
    have ht : SameCycle.setoid q (q x) (swap a b (q x)) :=
      sameCycle_swap_le hq SameCycle.rfl.apply_right
    have he : swap a b (q x) = p x := by simp [q]
    rw [he] at ht
    exact SameCycle.rfl.apply_right.trans ht
  apply le_antisymm
  · exact sameCycle_mul_le (sameCycle_swap_le (glue_pair _ a b)) (le_glue _ a b)
  · exact glue_le _ a b hle hq

/-- Fix the punctured point and bypass it in its original cycle. Restricting
this permutation to the complement literally erases that indexed corner. -/
def bypass (p : Perm D) (a : D) : Perm D := swap a (p a) * p

@[simp] lemma bypass_fixed (p : Perm D) (a : D) : bypass p a a = a := by
  simp [bypass]

lemma bypass_away (p : Perm D) (a x : D) (hx : x ≠ a) :
    bypass p a x = if p x = a then p a else p x := by
  by_cases he : p x = a
  · simp [bypass,he]
  · simp [bypass,swap_apply_of_ne_of_ne he (p.injective.ne hx),he]

lemma bypass_invariant (p : Perm D) (a x : D) : bypass p a x ≠ a ↔ x ≠ a := by
  have h := (bypass p a).apply_eq_iff_eq (x := x) (y := a)
  rw [bypass_fixed] at h
  exact not_congr h

def erase (p : Perm D) (a : D) : Perm {x : D // x ≠ a} :=
  (bypass p a).subtypePerm (bypass_invariant p a)

variable [Fintype D]

lemma bypass_orbits (p : Perm D) (a x y : D) (hx : x ≠ a) (hy : y ≠ a) :
    (bypass p a).SameCycle x y ↔ p.SameCycle x y := by
  by_cases ha : p a = a
  · simp only [bypass,ha,swap_self,← Equiv.Perm.one_def,one_mul]
  · have hq : ¬ (bypass p a).SameCycle (p a) a := by
      intro h
      exact ha (h.eq_of_right (bypass_fixed p a))
    have hmerge := sameCycle_setoid_merge_left (bypass p a) hq
    have he : swap (p a) a * bypass p a = p := by
      rw [bypass,swap_comm (p a) a,← mul_assoc,swap_mul_self,one_mul]
    rw [he] at hmerge
    have hxa : ¬ (bypass p a).SameCycle x a := fun h => hx (h.eq_of_right (bypass_fixed p a))
    have hya : ¬ (bypass p a).SameCycle y a := fun h => hy (h.eq_of_right (bypass_fixed p a))
    change SameCycle.setoid (bypass p a) x y ↔ SameCycle.setoid p x y
    rw [hmerge,glue_iff]
    have hxq : ¬ (SameCycle.setoid (bypass p a)) x a := hxa
    have hyq : ¬ (SameCycle.setoid (bypass p a)) y a := hya
    simp only [hxq,hyq,ite_false,Quotient.eq]

lemma erase_orbits (p : Perm D) (a : D) (x y : {x : D // x ≠ a}) :
    (erase p a).SameCycle x y ↔ p.SameCycle x.val y.val := by
  rw [erase,sameCycle_subtypePerm]
  exact bypass_orbits p a x.val y.val x.property y.property

lemma bypass_cycles (p : Perm D) (a : D) :
    cycles (bypass p a) = cycles p + if p a = a then 0 else 1 := by
  by_cases h : p a = a
  · simp only [bypass,h,swap_self,← Equiv.Perm.one_def,one_mul,ite_eq_left,add_zero]
  · rw [ite_eq_right h,bypass]
    exact cycles_split p (Ne.symm h) SameCycle.rfl.apply_right

lemma erase_cycles (p : Perm D) (a : D) :
    cycles (erase p a) = cycles p - if p a = a then 1 else 0 := by
  let s := (bypass p a).subtypePerm (p := fun x => ¬ x ≠ a)
    (fun x => not_congr (bypass_invariant p a x))
  have hc : cycles (bypass p a) = cycles (erase p a) + cycles s := by
    simpa only [cycles_eq_card_classes,erase,s] using
      (cycles_subtype_split (P := fun x => x ≠ a) (bypass p a) (bypass_invariant p a))
  have hs : s = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change bypass p a x.val = x.val
    have hx : x.val = a := by simpa using x.property
    rw [hx,bypass_fixed]
  have hsingle : cycles s = 1 := by
    let : Unique {x : D // ¬ x ≠ a} :=
      ⟨⟨a,by simp⟩,fun x => Subtype.ext (by simpa using x.property)⟩
    rw [hs]
    simp [cycles,defect]
  rw [hsingle,bypass_cycles] at hc
  split_ifs at hc ⊢ <;> omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PermErasePair
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}

def OffPair (a b x : D) : Prop := x ≠ a ∧ x ≠ b

lemma offPair_invariant {p : Perm D} {a b : D} (ha : p a = a) (hb : p b = b) (x : D) :
    OffPair a b (p x) ↔ OffPair a b x := by
  change (p x ≠ a ∧ p x ≠ b) ↔ (x ≠ a ∧ x ≠ b)
  have h₁ : p x = a ↔ x = a := by simpa only [ha] using (p.apply_eq_iff_eq (x := x) (y := a))
  have h₂ : p x = b ↔ x = b := by simpa only [hb] using (p.apply_eq_iff_eq (x := x) (y := b))
  simp only [ne_eq,h₁,h₂]

variable [DecidableEq D]

lemma bypass_keeps_fixed (p : Perm D) {a b : D} (hab : a ≠ b) (hb : p b = b) :
    bypass p a b = b := by
  rw [bypass_away p a b hab.symm,hb,ite_eq_right hab.symm]

def bypassPair (p : Perm D) (a b : D) : Perm D := bypass (bypass p a) b

lemma bypassPair_a (p : Perm D) {a b : D} (hab : a ≠ b) : bypassPair p a b a = a :=
  bypass_keeps_fixed (bypass p a) hab.symm (bypass_fixed p a)
lemma bypassPair_b (p : Perm D) (a b : D) : bypassPair p a b b = b := bypass_fixed _ _

def erasePair (p : Perm D) {a b : D} (hab : a ≠ b) : Perm {x // OffPair a b x} :=
  (bypassPair p a b).subtypePerm (offPair_invariant (bypassPair_a p hab) (bypassPair_b p a b))

variable [Fintype D]

lemma erasePair_orbits (p : Perm D) {a b : D} (hab : a ≠ b)
    (x y : {x // OffPair a b x}) :
    (erasePair p hab).SameCycle x y ↔ p.SameCycle x.val y.val := by
  rw [erasePair,sameCycle_subtypePerm]
  change (bypass (bypass p a) b).SameCycle x.val y.val ↔ _
  rw [bypass_orbits _ _ _ _ x.property.2 y.property.2,
    bypass_orbits _ _ _ _ x.property.1 y.property.1]

lemma card_offPair {a b : D} (hab : a ≠ b) :
    Fintype.card {x : D // OffPair a b x} + 2 = Fintype.card D := by
  have hc : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have h := Fintype.card_subtype_compl (OffPair a b)
  omega

lemma erasePair_cycles (p : Perm D) {a b : D} (hab : a ≠ b)
    (ha : p a ≠ a) (hb : bypass p a b ≠ b) : cycles (erasePair p hab) = cycles p := by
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
    rcases hx with hx|hx
    · rw [hx,hqA]
    · rw [hx,hqB]
  have hcard : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have hsC : cycles s = 2 := by rw [hs]; simp [cycles,defect,hcard]
  have hqC : cycles q = cycles p + 2 := by
    change cycles (bypass (bypass p a) b) = _
    rw [bypass_cycles,bypass_cycles,ite_eq_right hb,ite_eq_right ha]
    omega
  rw [hsC,hqC] at hc
  omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.StepChain
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D A : Type*} [DecidableEq D] [Fintype D] [AddCommMonoid A]

/-- Common-side cancellation and backtrack removal retain the EXACT sum of
oriented elementary cone triangles, with arbitrary additive coefficients. -/
lemma sum_offPair {a b : D} (hab : a ≠ b) (q : D → A) (hq : q a + q b = 0) :
    ∑ x : {x // OffPair a b x}, q x.val = ∑ x : D, q x := by
  have hs := Finset.sum_compl_add_sum ({a,b} : Finset D) q
  have hc : ∑ x ∈ ({a,b} : Finset D), q x = 0 := by simp [hab,hq]
  rw [hc,add_zero] at hs
  rw [← hs]
  symm
  exact Finset.sum_subtype _ (by intro x; simp [OffPair]) q

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureUnderlyingGraph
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

/-- The vertices of the actual rotation system, without collapsing darts or
parallel edge copies. Only the associated simple adjacency ignores loops. -/
abbrev GraphVertex := Quotient (SameCycle.setoid M.vertex)

def vertexClass (x : D) : M.GraphVertex := Quotient.mk _ x

omit [DecidableEq D] [Fintype D] in
lemma vertexClass_eq_iff (x y : D) :
    M.vertexClass x = M.vertexClass y ↔ M.vertex.SameCycle x y :=
  Quotient.eq

/-- The underlying simple graph used in the planar-separator argument.
Its adjacency is induced by real edge copies of the rotation system. -/
def underlyingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (M.edge x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    exact ⟨hne.symm,M.edge x,he,by rw [M.edge_edge]; exact hx⟩⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

omit [DecidableEq D] [Fintype D] in
lemma underlying_adj_iff (v w : M.GraphVertex) :
    M.underlyingGraph.Adj v w ↔ v ≠ w ∧ ∃ x : D,
      M.vertexClass x = v ∧ M.vertexClass (M.edge x) = w := Iff.rfl

omit [DecidableEq D] in
/-- Distinct neighbors inject into actual incident darts. This is the exact
reason the multigraph valence bound also bounds the underlying simple degree. -/
theorem underlying_neighbor_card_le (v : M.GraphVertex) :
    Nat.card (M.underlyingGraph.neighborSet v) ≤ Nat.card {x : D // M.vertexClass x = v} := by
  let f : M.underlyingGraph.neighborSet v → {x : D // M.vertexClass x = v} := fun w =>
    ⟨w.property.2.choose,w.property.2.choose_spec.1⟩
  apply Nat.card_le_card_of_injective f
  intro a b hab
  apply Subtype.ext
  have hx : (f a).val = (f b).val := congrArg Subtype.val hab
  exact a.property.2.choose_spec.2.symm.trans
    ((congrArg (fun x => M.vertexClass (M.edge x)) hx).trans b.property.2.choose_spec.2)

def vertex_fiber_equiv (x : D) :
    {y : D // M.vertexClass y = M.vertexClass x} ≃ {y : D // M.vertex.SameCycle x y} :=
  Equiv.subtypeEquivRight fun y => (M.vertexClass_eq_iff y x).trans sameCycle_comm

lemma underlying_neighbor_card_le_cycle (x : D) :
    Nat.card (M.underlyingGraph.neighborSet (M.vertexClass x)) ≤
      Fintype.card {y : D // M.vertex.SameCycle x y} := by
  have h := M.underlying_neighbor_card_le (M.vertexClass x)
  rw [Nat.card_congr (M.vertex_fiber_equiv x)] at h
  simpa only [Nat.card_eq_fintype_card] using h

omit [DecidableEq D] in
lemma components_le_underlying_reachable :
    M.components ≤ Setoid.comap M.vertexClass M.underlyingGraph.reachableSetoid := by
  apply sup_le
  · intro x y h
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y)
    rw [(M.vertexClass_eq_iff x y).mpr h]
  · apply sameCycle_le_of_apply
    intro x
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass (M.edge x))
    by_cases h : M.vertexClass x = M.vertexClass (M.edge x)
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h,x,rfl,rfl⟩

/-- Sending each rotation vertex to its true connected component. -/
def graphComponent : M.GraphVertex → Quotient M.components :=
  Quotient.map id (fun _ _ h => M.vertex_le_components h)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_adj {v w : M.GraphVertex} (h : M.underlyingGraph.Adj v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨hne,x,rfl,rfl⟩ := h
  exact Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_reachable {v w : M.GraphVertex} (h : M.underlyingGraph.Reachable v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (M.graphComponent_adj h).trans ih

omit [DecidableEq D] in
/-- Simple-graph reachability is exactly connectivity of the actual side
identifications, not an additional assumption about a planar drawing. -/
theorem underlying_reachable_iff (x y : D) :
    M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y) ↔ M.components x y := by
  constructor
  · intro h
    exact Quotient.exact (M.graphComponent_reachable h)
  · intro h; exact M.components_le_underlying_reachable h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureBoundaryParity
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

/-- A cyclic word cannot have just one change of color. The colors need not
be Boolean; the proof counts the occurrences of the color at the exceptional
position. This is the literal rotation-system boundary conservation law. -/
lemma perm_transition_not_unique {C : Type*} (p : Perm D) (color : D → C) (x : D)
    (hx : color (p x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ p.SameCycle x y ∧ color (p y) ≠ color y := by
  classical
  by_contra h
  push Not at h
  let V := {y : D // p.SameCycle x y}
  let z : V := ⟨x,SameCycle.rfl⟩
  let r : Perm V := p.subtypePerm (fun y => sameCycle_apply_right)
  let f : V → ℕ := fun y => if color y.val = color x then 1 else 0
  have hz : f z = 1 := by simp [f,z]
  have hrz : f (r z) = 0 := by
    change (if color (p x) = color x then 1 else 0) = 0
    simp only [ite_eq_right hx]
  have hrest : ∀ y ∈ (Finset.univ : Finset V).erase z, f (r y) = f y := by
    intro y hy
    have hne : y.val ≠ x := fun he => (Finset.mem_erase.mp hy).1 (Subtype.ext he)
    have hc := h y.val hne y.property
    change (if color (p y.val) = color x then 1 else 0) =
      (if color y.val = color x then 1 else 0)
    rw [hc]
  have hs := Equiv.sum_comp r f
  have hs₁ := Finset.sum_erase_add (Finset.univ : Finset V) (f ∘ r) (Finset.mem_univ z)
  have hs₂ := Finset.sum_erase_add (Finset.univ : Finset V) f (Finset.mem_univ z)
  have he : ∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y =
      ∑ y ∈ (Finset.univ : Finset V).erase z, f y := by
    apply Finset.sum_congr rfl
    exact hrest
  change (∑ y ∈ (Finset.univ : Finset V).erase z, (f ∘ r) y) + f (r z) = _ at hs₁
  rw [he,hrz] at hs₁
  rw [hz] at hs₂
  change (∑ y : V, f (r y)) = ∑ y : V, f y at hs
  simp only [Function.comp_apply] at hs₁
  omega

namespace PictureMap
variable (M : PictureMap D)

/-- If a coloring is constant around faces, every vertex incident to a
color-boundary edge has at least TWO distinct incident boundary darts.
Parallel edges and loops are retained; there is no simple-graph assumption. -/
theorem boundary_dart_not_unique {C : Type*} (color : D → C)
    (hface : ∀ x, color (M.face x) = color x) (x : D)
    (hx : color (M.edge x) ≠ color x) :
    ∃ y : D, y ≠ x ∧ M.vertexClass y = M.vertexClass x ∧
      color (M.edge y) ≠ color y := by
  have hv : ∀ y, color (M.vertex y) = color (M.edge y) := by
    intro y
    exact hface (M.edge y)
  obtain ⟨y,hne,hcycle,hy⟩ := perm_transition_not_unique M.vertex color x (by rwa [hv])
  refine ⟨y,hne,(M.vertexClass_eq_iff y x).mpr hcycle.symm,?_⟩
  rwa [hv] at hy

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureVertexCut
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I : Type*} [DecidableEq D] [Fintype D] [Fintype I]
namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma incident_darts_card (S : Finset M.GraphVertex) :
    Nat.card {x : D // M.vertexClass x ∈ S} =
      ∑ v : S, Nat.card {x : D // M.vertexClass x = v.val} := by
  let e : {x : D // M.vertexClass x ∈ S} ≃
      (v : S) × {x : D // M.vertexClass x = v.val} := {
    toFun := fun x => ⟨⟨M.vertexClass x.val,x.property⟩,x.val,rfl⟩
    invFun := fun x => ⟨x.2.val,by rw [x.2.property]; exact x.1.property⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨v,hv⟩,x,hx⟩; cases hx; rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

omit [DecidableEq D] [Fintype I] in
/-- Recover the true multigraph cut count from a vertex separator in the
underlying simple graph. Every unordered edge copy is retained; multiple
contacts inject into distinct incident darts of separator vertices. -/
theorem relative_cuts_le_separator (active : D → Prop) (part : M.GraphVertex → I)
    (S : Finset M.GraphVertex) (d : ℕ)
    (hdegree : ∀ v ∈ S, Nat.card {x : D // M.vertexClass x = v} ≤ d)
    (hhit : ∀ x, active x → active (M.edge x) →
      part (M.vertexClass x) ≠ part (M.vertexClass (M.edge x)) →
      M.vertexClass x ∈ S ∨ M.vertexClass (M.edge x) ∈ S) :
    Fintype.card (RelativeCutContact M active (part ∘ M.vertexClass)) ≤ d * S.card := by
  let f : RelativeCutContact M active (part ∘ M.vertexClass) →
      {x : D // M.vertexClass x ∈ S} := fun x =>
    if h : M.vertexClass x.val ∈ S then ⟨x.val,h⟩ else
      ⟨M.edge x.val,(hhit x.val x.property.1 x.property.2.1 x.property.2.2.1).resolve_left h⟩
  have hf : Function.Injective f := by
    intro x y heq
    have he := congrArg Subtype.val heq
    apply Subtype.ext
    dsimp only [f] at he
    split_ifs at he with hx hy hy
    · exact he
    · have hxlt := x.property.2.2.2
      have hylt := y.property.2.2.2
      change x.val = M.edge y.val at he
      have hh : M.number (M.edge y.val) < M.number y.val := by
        simpa only [he,M.edge_edge] using hxlt
      exact (lt_asymm hylt hh).elim
    · have hxlt := x.property.2.2.2
      have hylt := y.property.2.2.2
      change M.edge x.val = y.val at he
      have hh : M.number (M.edge x.val) < M.number x.val := by
        simpa only [← he,M.edge_edge] using hylt
      exact (lt_asymm hxlt hh).elim
    · exact M.edge.injective he
  have h1 := Nat.card_le_card_of_injective f hf
  have h2 : Nat.card {x : D // M.vertexClass x ∈ S} ≤ d * S.card := by
    rw [M.incident_darts_card]
    calc
      _ ≤ ∑ _v : S, d := Finset.sum_le_sum (fun v _ => hdegree v.val v.property)
      _ = d * S.card := by simp [mul_comm]
  simpa only [Nat.card_eq_fintype_card] using h1.trans h2

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SubpairingGraph
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [Fintype D] in
lemma swaps_fix_of_outside (l : List (D × D)) (x : D)
    (h : ∀ ab ∈ l, x ≠ ab.1 ∧ x ≠ ab.2) : swaps l x = x := by
  induction l with
  | nil => rfl
  | cons ab l ih =>
    change swap ab.1 ab.2 (swaps l x) = x
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact swap_apply_of_ne_of_ne (h ab List.mem_cons_self).1
      (h ab List.mem_cons_self).2

namespace PictureMap
variable (M : PictureMap D) (q : Perm D) (hq : q*q = 1)

def subpairingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (q x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    refine ⟨hne.symm,q x,he,?_⟩
    have hh : q (q x) = x := congrArg (fun p : Perm D => p x) hq
    rw [hh]; exact hx⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

omit [DecidableEq D] in
lemma subpairing_reachable (x y : D)
    (h : (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q) x y) :
    (M.subpairingGraph q hq).Reachable (M.vertexClass x) (M.vertexClass y) := by
  have hle : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤
      Setoid.comap M.vertexClass (M.subpairingGraph q hq).reachableSetoid := by
    apply sup_le
    · intro a b hab
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass b)
      rw [(M.vertexClass_eq_iff a b).mpr hab]
    · apply sameCycle_le_of_apply
      intro a
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass (q a))
      by_cases he : M.vertexClass a = M.vertexClass (q a)
      · rw [he]
      · exact SimpleGraph.Adj.reachable ⟨he,a,rfl,rfl⟩
  exact hle h

omit [DecidableEq D] in
lemma subpairing_connected [Nonempty D]
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤) :
    (M.subpairingGraph q hq).Connected := by
  have : Nonempty M.GraphVertex := ⟨M.vertexClass (Classical.arbitrary D)⟩
  apply SimpleGraph.Connected.mk
  intro v w
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective w
  apply M.subpairing_reachable q hq x y
  rw [hspan]; trivial

lemma subpairing_edge_card_le (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    Nat.card (M.subpairingGraph q hq).edgeSet ≤ l.length := by
  classical
  let f : D × D → Sym2 M.GraphVertex := fun ab => s(M.vertexClass ab.1,M.vertexClass ab.2)
  have hsub : (M.subpairingGraph q hq).edgeFinset ⊆ l.toFinset.image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf v w =>
      have hadj : (M.subpairingGraph q hq).Adj v w := by simpa using he
      obtain ⟨hne,x,rfl,rfl⟩ := hadj
      have hqx : q x ≠ x := fun hh => hne (congrArg M.vertexClass hh.symm)
      have hex : ∃ ab ∈ l, x = ab.1 ∨ x = ab.2 := by
        by_contra h
        push Not at h
        exact hqx (hl ▸ swaps_fix_of_outside l x h)
      obtain ⟨ab,hab,ha | hb⟩ := hex
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        dsimp only [f]
        rw [ha,hpairs ab hab]
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        have hh : q ab.2 = ab.1 := by
          rw [← hpairs ab hab]
          exact congrArg (fun p : Perm D => p ab.1) hq
        dsimp only [f]
        rw [hb,hh,Sym2.eq_swap]
  calc
    Nat.card (M.subpairingGraph q hq).edgeSet = (M.subpairingGraph q hq).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
    _ ≤ (l.toFinset.image f).card := Finset.card_le_card hsub
    _ ≤ l.toFinset.card := Finset.card_image_le
    _ ≤ l.length := List.toFinset_card_le l

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PlanarPartitionBridge
section
namespace OAI

universe u

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace CutPartition
variable {G : SimpleGraph V} {U : Finset V} {K : ℕ} (P : CutPartition G U K)

abbrev Label := ↑(Finset.univ.image P.label)
def finiteLabel (v : V) : P.Label :=
  ⟨P.label v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩

omit [DecidableEq V] in
lemma finiteLabel_small (i : P.Label) :
    (U.filter (fun x => P.finiteLabel x = i)).card ≤ K := by
  have he : U.filter (fun x => P.finiteLabel x = i) = U.filter (fun x => P.label x = i.val) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => Subtype.ext_iff)
  rw [he]
  exact P.small _

end CutPartition
end HyperbolicObstruction.PlanarRecursion

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- Full uniform partition-to-multigraph-cut bridge. The required planar
separator producer remains EXPLICIT in the hypothesis; this theorem proves
all its downstream recursion, finite labeling and parallel-edge accounting.
The cutoff is chosen before the graph, its dart type, and its active carrier. -/
theorem uniform_relative_cut_partition (c : ℝ) (d : ℕ) (eta : ℝ)
    (hc : 0 ≤ c) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      HasBalancedSeparators M.underlyingGraph c → ∀ U : Finset M.GraphVertex,
      (∀ v ∈ U, Nat.card {x : D // M.vertexClass x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : M.GraphVertex → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (part ∘ M.vertexClass)) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,huniform⟩ := uniform_bounded_partition c d eta hc (by positivity) heta
  refine ⟨K,hK,?_⟩
  intro D _ _ M hsep U hdegree
  classical
  obtain ⟨P,hP⟩ := huniform M.GraphVertex M.underlyingGraph hsep U
  refine ⟨P.Label,inferInstance,P.finiteLabel,?_,?_⟩
  · intro i
    convert P.finiteLabel_small i using 1
    congr 1
    ext x
    simp only [Finset.mem_filter]
  ·
    have hcut := M.relative_cuts_le_separator (fun x => M.vertexClass x ∈ U)
      P.finiteLabel P.removed d (fun v hv => hdegree v (P.removed_subset hv)) ?_
    · have hcR : (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (P.finiteLabel ∘ M.vertexClass)) : ℝ) ≤ d * (P.removed.card : ℝ) := by
        exact_mod_cast hcut
      exact hcR.trans hP
    · intro x hx he hne
      by_contra h
      push Not at h
      have hlabels := P.edge_const (M.vertexClass x) hx (M.vertexClass (M.edge x)) he
        (show M.underlyingGraph.Adj (M.vertexClass x) (M.vertexClass (M.edge x)) from
          ⟨fun hh => hne (congrArg P.finiteLabel hh),x,rfl,rfl⟩) h.1 h.2
      exact hne (Subtype.ext hlabels)

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureDual
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
namespace PictureMap
variable {D : Type*} (P : PictureMap D)

/-- Literal rotation-system duality: faces and vertices exchange, while
individual edge-side copies and their pairing are unchanged. -/
def dual : PictureMap D where
  face := P.vertex
  edge := P.edge
  edge_sq := P.edge_sq
  edge_ne := P.edge_ne

@[simp] lemma dual_edge : P.dual.edge = P.edge := rfl
@[simp] lemma dual_face : P.dual.face = P.vertex := rfl
@[simp] lemma dual_vertex : P.dual.vertex = P.face := by
  change (P.face * P.edge) * P.edge = P.face
  rw [mul_assoc,P.edge_sq,mul_one]
@[simp] lemma dual_dual : P.dual.dual = P := by
  cases P
  simp only [dual,vertex,mul_assoc]
  congr 1
  rename_i f e hs hn
  rw [hs,mul_one]

variable [Fintype D]

lemma dual_components : P.dual.components = P.components := by
  apply le_antisymm
  · apply P.dual.components_le
    · intro x
      exact P.vertex_le_components (SameCycle.rfl.apply_right)
    · intro x
      exact P.edge_le_components (SameCycle.rfl.apply_right)
  · apply P.components_le
    · intro x
      apply P.dual.vertex_le_components
      rw [P.dual_vertex]
      exact SameCycle.rfl.apply_right
    · intro x
      exact P.dual.edge_le_components (SameCycle.rfl.apply_right)

variable [DecidableEq D]

@[simp] lemma dual_euler : P.dual.euler = P.euler := by
  simp only [euler,dual_vertex,dual_face]
  omega

lemma dual_genusZero (h : P.GenusZero) : P.dual.GenusZero := by
  change P.dual.euler = 2 * (Nat.card (Quotient P.dual.components) : ℤ)
  rw [P.dual_euler,P.dual_components]
  exact h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageTriangleHomotopy
section
namespace OAI

/-! Extend the SAME coherent lifted graph contraction over each actual closed
triangle. Its terminal map is based along all three sides. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare SquareBoundaryExtension TriangleHomotopyExtension
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G]
    [SimplyConnectedSpace v.TotalSpace] in
lemma triangle_voltage {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) :
    (g*v.value a b)*v.value b c = g*v.value a c := by
  rw [mul_assoc,v.triangle a b c h]

variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
def triangleSides : SquareBoundaryExtension.Data (X := v.TotalSpace) where
  side q := if q.1 = 0 then
      if q.2 then v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b)
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g
    else if q.2 then (v.vertexTrack z c (g*v.value a c)).toContinuousMap.comp ⟨Prod.fst,continuous_fst⟩
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g
  corner t i j := by
    cases i <;> cases j <;> dsimp [endpoint]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_left]
    · rw [v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_right,v.triangle_voltage h]

lemma triangleSides_initial (q : Fin 2 × Bool) (w : Fin 2 → I)
    (hw : w q.1 = endpoint q.2) :
    (v.triangleSides z h g).side q (0,w (other q.1)) = v.triangleLift h g (quotient (pairCube w)) := by
  rcases q with ⟨i,j⟩
  fin_cases i <;> cases j <;> dsimp [triangleSides,other,pairCube,endpoint] at hw ⊢
  · change v.edgeHomotopy z _ g (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_left]
  · change v.edgeHomotopy z _ (g*v.value a b) (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_right]
  · change v.edgeHomotopy z _ g (0,w 0) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_bottom]
  · rw [Path.source]
    change v.vertexLift c (g*v.value a c) = v.triangleLift h g (quotient (w 0,w 1))
    rw [hw,quotient_one,←quotient_one (1:I),v.triangleLift_right,Path.target,v.triangle_voltage h]

lemma triangleSides_top (t s : I) :
    (v.triangleSides z h g).side (1,true) (t,s) = (v.triangleSides z h g).side (1,true) (t,0) := rfl

def triangleHomotopy : C(I × Triangle,v.TotalSpace) :=
  TriangleHomotopyExtension.extend (v.triangleLift h g) (v.triangleSides z h g)
    (v.triangleSides_initial z h g) (v.triangleSides_top z h g)

lemma triangleHomotopy_initial (w : Triangle) : v.triangleHomotopy z h g (0,w) = v.triangleLift h g w :=
  TriangleHomotopyExtension.extend_initial _ _ _ _ w
lemma triangleHomotopy_bottom (t s : I) :
    v.triangleHomotopy z h g (t,quotient (s,0)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_bottom _ _ _ _ t s
lemma triangleHomotopy_left (t s : I) :
    v.triangleHomotopy z h g (t,quotient (0,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_left _ _ _ _ t s
lemma triangleHomotopy_right (t s : I) :
    v.triangleHomotopy z h g (t,quotient (1,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  TriangleHomotopyExtension.extend_right _ _ _ _ t s

def basedTriangle : C(Triangle,v.TotalSpace) := (v.triangleHomotopy z h g).comp ⟨fun w => (1,w),by fun_prop⟩
lemma basedTriangle_bottom (s : I) : v.basedTriangle z h g (quotient (s,0)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_bottom,v.edgeHomotopy_final]
lemma basedTriangle_left (s : I) : v.basedTriangle z h g (quotient (0,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_left,v.edgeHomotopy_final]
lemma basedTriangle_right (s : I) : v.basedTriangle z h g (quotient (1,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_right,v.edgeHomotopy_final]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageEdgeCorrection
section
namespace OAI

/-! Choose representatives of a directed pi2-cochain with LITERAL spatial
reversal, so corrected edge prisms agree as maps, not merely as classes. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G) (z : v.TotalSpace)
local notation "e" => Path.refl z
abbrev LoopClass := FundamentalGroup (Path z z) e

def loopRepresentative (c : v.LoopClass z) : Path e e :=
  (Path.Homotopic.Quotient.mk_surjective c).choose
omit [LinearOrder V] in
lemma loopRepresentative_class (c : v.LoopClass z) : loopClass (v.loopRepresentative z c) = c :=
  (Path.Homotopic.Quotient.mk_surjective c).choose_spec

variable (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)

def correctionLoop {a b : V} (_ : {a,b} ∈ K.faces) (g : G) : Path e e :=
  if a = b then Path.refl e else if a < b then v.loopRepresentative z (L g a b)
  else LoopSpaceReversal.reverse z (v.loopRepresentative z (L (g*v.value a b) b a))

include hs hr in
lemma correctionLoop_class {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    loopClass (v.correctionLoop z L h g) = L g a b := by
  unfold correctionLoop
  split_ifs with hab hlt
  · subst b; exact (hs g a).symm
  · exact v.loopRepresentative_class z _
  · rw [LoopSpaceReversal.reverse_class,v.loopRepresentative_class,hr h g,inv_inv]

lemma correctionLoop_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.correctionLoop z L (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) t s = v.correctionLoop z L h g t (unitInterval.symm s) := by
  by_cases hab : a = b
  · subst b; simp only [correctionLoop,ite_true,eq_self]; rfl
  by_cases hlt : a < b
  · have hnl : ¬ b < a := not_lt_of_gt hlt
    simp only [correctionLoop,hab,Ne.symm hab,ite_false,hlt,hnl,ite_true]
    rw [v.value_reverse_mul h]
    rfl
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
    simp only [correctionLoop,hab,Ne.symm hab,ite_false,hlt,hgt,ite_true]
    rw [LoopSpaceReversal.reverse_apply,unitInterval.symm_symm]

def correctionSquare {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  ⟨fun ts => ((Path.refl e).trans (v.correctionLoop z L h g)) ts.1 ts.2,
    Path.continuous_uncurry_iff.mpr (Path.refl e |>.trans (v.correctionLoop z L h g)).continuous⟩

lemma correctionSquare_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.correctionSquare z L (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) (t,s) = v.correctionSquare z L h g (t,unitInterval.symm s) := by
  simp only [correctionSquare,ContinuousMap.coe_mk,Path.trans_apply]
  split_ifs
  · rfl
  · exact v.correctionLoop_reverse z L h g _ s

lemma correctionSquare_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctionSquare z L h g (0,s) = z := by simp [correctionSquare]
lemma correctionSquare_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctionSquare z L h g (1,s) = z := by simp [correctionSquare]

def correctionEdgeData : v.EdgeData (X := v.TotalSpace) where
  vertex _ _ _ := z
  edge h g t s := v.correctionSquare z L h g (t,s)
  left h g t := by change ((Path.refl e).trans (v.correctionLoop z L h g)) t 0 = z; exact Path.source _
  right h g t := by change ((Path.refl e).trans (v.correctionLoop z L h g)) t 1 = z; exact Path.target _
  collapsed a g t s := by
    change ((Path.refl e).trans (v.correctionLoop z L (edge_self K a) g)) t s = z
    simp only [correctionLoop,ite_true,eq_self,Path.refl_trans_refl]; rfl
  reversed := v.correctionSquare_reverse z L

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageTriangleContraction
section
namespace OAI

/-! A literal contracting prism on each lifted triangle once its genuine pi2
obstruction is the coboundary of the constructed directed cochain. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)

def correctedEdge {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  PrismConcat.concat (v.edgeHomotopy z h g) (v.correctionSquare z L h g)
    (fun s => (v.edgeHomotopy_final z h g s).trans (v.correctionSquare_initial z L h g s).symm)

lemma correctedEdge_agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    v.correctedEdge z L h g (t,s) = v.correctedEdge z L h' k (t,r) :=
  PrismConcat.agree _ _ _ _ _ _ s r
    (fun t => v.edgeHomotopy_agree z h h' g k t s r he)
    (fun t => (v.correctionEdgeData z L).agree h h' g k t s r he) t
lemma correctedEdge_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctedEdge z L h g (0,s) = v.edgeLift h g s := by
  rw [correctedEdge,PrismConcat.initial,v.edgeHomotopy_initial]
lemma correctedEdge_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.correctedEdge z L h g (1,s) = z := by
  rw [correctedEdge,PrismConcat.final,v.correctionSquare_final]

lemma correctedEdge_fixed (a : V) (g : G) (he : v.vertexLift a g = z) (t r : I) :
    v.correctedEdge z L (edge_self K a) g (t,r) = z := by
  apply PrismConcat.constant_at
  · intro t
    change v.edgeHomotopy z (edge_self K a) g (t,r) = z
    simp only [edgeHomotopy,ite_true,eq_self]
    exact v.vertexTrack_fixed z a g he t
  · intro t
    change ((Path.refl (Path.refl z)).trans (v.correctionLoop z L (edge_self K a) g)) t r = z
    simp only [correctionLoop,ite_true,eq_self,Path.refl_trans_refl]
    rfl

variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
abbrev triangleObstruction : v.LoopClass z :=
  BasedTriangleContraction.theta z (v.basedTriangle z h g)
    (v.basedTriangle_bottom z h g) (v.basedTriangle_left z h g) (v.basedTriangle_right z h g)
variable (hL : L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)

include hs hr hL in
lemma triangleLoops_correct :
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g) *
      v.triangleObstruction z h g =
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g) *
    loopClass (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b)) := by
  simp only [v.correctionLoop_class z L hs hr]
  exact hL

def terminalContraction : C(I × Triangle,v.TotalSpace) :=
  BasedTriangleContraction.contraction z (v.basedTriangle z h g)
    (v.basedTriangle_bottom z h g) (v.basedTriangle_left z h g) (v.basedTriangle_right z h g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g)
    (v.correctionLoop z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b))
    (v.triangleLoops_correct z L hs hr h g hL)
lemma terminalContraction_initial (p : Triangle) :
    v.terminalContraction z L hs hr h g hL (0,p) = v.basedTriangle z h g p :=
  BasedTriangleContraction.contraction_initial _ _ _ _ _ _ _ _ _ p
lemma terminalContraction_final (p : Triangle) : v.terminalContraction z L hs hr h g hL (1,p) = z :=
  BasedTriangleContraction.contraction_final _ _ _ _ _ _ _ _ _ p
lemma terminalContraction_bottom (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (s,0)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  BasedTriangleContraction.contraction_bottom _ _ _ _ _ _ _ _ _ t s
lemma terminalContraction_left (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (0,s)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  BasedTriangleContraction.contraction_left _ _ _ _ _ _ _ _ _ t s
lemma terminalContraction_right (t s : I) :
    v.terminalContraction z L hs hr h g hL (t,quotient (1,s)) =
      v.correctionSquare z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  BasedTriangleContraction.contraction_right _ _ _ _ _ _ _ _ _ t s

def correctedTriangle : C(I × Triangle,v.TotalSpace) :=
  PrismConcat.concat (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun p => (v.terminalContraction_initial z L hs hr h g hL p).symm)
lemma correctedTriangle_initial (p : Triangle) :
    v.correctedTriangle z L hs hr h g hL (0,p) = v.triangleLift h g p :=
  (PrismConcat.initial (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun q => (v.terminalContraction_initial z L hs hr h g hL q).symm) p).trans
      (v.triangleHomotopy_initial z h g p)
lemma correctedTriangle_final (p : Triangle) : v.correctedTriangle z L hs hr h g hL (1,p) = z :=
  (PrismConcat.final (v.triangleHomotopy z h g) (v.terminalContraction z L hs hr h g hL)
    (fun q => (v.terminalContraction_initial z L hs hr h g hL q).symm) p).trans
      (v.terminalContraction_final z L hs hr h g hL p)
lemma correctedTriangle_bottom (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (s,0)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_bottom z h g t s)
    (fun t => v.terminalContraction_bottom z L hs hr h g hL t s) t
lemma correctedTriangle_left (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (0,s)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_left z h g t s)
    (fun t => v.terminalContraction_left z L hs hr h g hL t s) t
lemma correctedTriangle_right (t s : I) :
    v.correctedTriangle z L hs hr h g hL (t,quotient (1,s)) =
      v.correctedEdge z L (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  PrismConcat.agree _ _ _ _ _ _ _ _ (fun t => v.triangleHomotopy_right z h g t s)
    (fun t => v.terminalContraction_right z L hs hr h g hL t s) t

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonTriangles
section
namespace OAI

/-! Literal ordered collar triangles and exhaustivity of their two-dimensional
faces. No uniqueness of polygon vertices is presumed. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron FinitePolyhedron.Voltage
variable {V E C : Type*}
  [DecidableEq V] [DecidableEq E] [DecidableEq C] (P : Data V E C)

def collarB (q : P.Position) (j : Fin 3) : P.Vertex :=
  if j.val = 0 then P.base q else P.outer (P.next q)
def collarC (q : P.Position) (j : Fin 3) : P.Vertex :=
  if j.val = 2 then P.apex q.1 else P.base (P.next q)
lemma collarFace_eq (q : P.Position) (j : Fin 3) :
    P.collarFace q j = {P.outer q,P.collarB q j,P.collarC q j} := by
  fin_cases j <;> simp [collarFace,collarB,collarC]
lemma collar_mem (q : P.Position) (j : Fin 3) :
    {P.outer q,P.collarB q j,P.collarC q j} ∈ P.complex.faces := by
  rw [←P.collarFace_eq]
  exact P.facet_face (.inr (q,j))
omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma collar_injective (q : P.Position) (j : Fin 3) :
    Function.Injective ![P.outer q,P.collarB q j,P.collarC q j] := by
  obtain ⟨a,ha⟩ := P.base_graph q
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  have hn := P.base_ne_next q
  have hq := P.next_ne q
  fin_cases j <;> simp only [collarB,collarC]
  all_goals apply three_injective
  all_goals first
    | assumption
    | solve | simp [ha,hb,outer,apex,graph]
    | simpa [outer,eq_comm] using hq

lemma three_face_collar {s : Finset P.Vertex} (hs : s ∈ P.complex.faces) (hc : s.card = 3) :
    ∃ q j, s = P.collarFace q j := by
  rcases hs.2 with hh|⟨f,hf⟩
  · omega
  · cases f with
    | inl e =>
      have hh := Finset.card_le_card hf
      have he : (P.facet (.inl e)).card ≤ 2 := by
        dsimp [facet,graphFace]; split_ifs <;> exact Finset.card_le_two
      omega
    | inr q =>
      refine ⟨q.1,q.2,Finset.eq_of_subset_of_card_le hf ?_⟩
      exact (P.simplex_card_le_three (P.facet_face (.inr q))).trans (by omega)

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonContraction
section
namespace OAI

/-! A global continuous contraction of the literal polygon voltage cover,
constructed by cochain correction and locally finite closed-cell gluing. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)

def correctedEdgePrisms : v.EdgePrisms z where
  H := v.correctedEdge z L
  initial := v.correctedEdge_initial z L
  final := v.correctedEdge_final z L
  agree := v.correctedEdge_agree z L

variable (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)
  {a b c : V} (h : {a,b,c} ∈ K.faces) (hi : Function.Injective ![a,b,c])
  (hL : ∀ g, L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)

def correctedFacePrism : v.FacePrism z (v.correctedEdgePrisms z L) {a,b,c} h :=
  v.triangleFacePrism z (v.correctedEdgePrisms z L) h hi
    (fun g => v.correctedTriangle z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_initial z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_final z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_bottom z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_left z L hs hr h g (hL g))
    (fun g => v.correctedTriangle_right z L hs hr h g (hL g))
end HyperbolicObstruction.FinitePolyhedron.Voltage

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron FinitePolyhedron.Voltage
variable {V E C G : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (P : Data V E C) (ρ : E → G)
  (hc : ∀ c, (List.ofFn (fun i => signed ρ (P.side c i))).prod = 1)
  [LinearOrder P.Vertex] [SimplyConnectedSpace (P.voltage ρ hc).TotalSpace]
  (z : (P.voltage ρ hc).TotalSpace)

local instance : CommGroup ((P.voltage ρ hc).LoopClass z) := HSpaceFundamental.commGroup

def obstructionWeight (g : G) (q : P.Position) (j : Fin 3) : Additive ((P.voltage ρ hc).LoopClass z) :=
  Additive.ofMul ((P.voltage ρ hc).triangleObstruction z (P.collar_mem q j) g)

variable (w : G × E → Additive ((P.voltage ρ hc).LoopClass z))

def obstructionCochain (g : G) (a b : P.Vertex) : (P.voltage ρ hc).LoopClass z :=
  Additive.toMul (P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g a b)

lemma obstructionCochain_self (g : G) (a : P.Vertex) : P.obstructionCochain ρ hc z w g a a = 1 := by
  apply Additive.ofMul.injective
  exact P.liftedCochain_self ρ w _ _ _ g a
lemma obstructionCochain_reverse {a b : P.Vertex} (_ : {a,b} ∈ P.complex.faces) (g : G) :
    P.obstructionCochain ρ hc z w (g*(P.voltage ρ hc).value a b) b a =
      (P.obstructionCochain ρ hc z w g a b)⁻¹ := by
  apply Additive.ofMul.injective
  exact P.liftedCochain_reverse ρ w _ _ _ g a b

variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain ρ w (d*((List.ofFn (fun i => signed ρ (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight (P.obstructionWeight ρ hc z) (d*P.cornerOffset ρ ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)
include hw in
lemma obstructionCochain_triangle (q : P.Position) (j : Fin 3) (g : G) :
    P.obstructionCochain ρ hc z w g (P.outer q) (P.collarC q j) *
      (P.voltage ρ hc).triangleObstruction z (P.collar_mem q j) g =
    P.obstructionCochain ρ hc z w g (P.outer q) (P.collarB q j) *
      P.obstructionCochain ρ hc z w (g*(P.voltage ρ hc).value (P.outer q) (P.collarB q j))
        (P.collarB q j) (P.collarC q j) := by
  have hh := P.triangleCochain_coboundary ρ w (P.obstructionWeight ρ hc z) hc hw g q
  apply Additive.ofMul.injective
  change P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g (P.outer q) (P.collarC q j) +
      P.obstructionWeight ρ hc z g q j =
    P.triangleCochain ρ w (P.obstructionWeight ρ hc z) g (P.outer q) (P.collarB q j) +
      P.triangleCochain ρ w (P.obstructionWeight ρ hc z)
        (g*P.value ρ (P.outer q) (P.collarB q j)) (P.collarB q j) (P.collarC q j)
  fin_cases j
  · change _ + P.obstructionWeight ρ hc z g q 0 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 0)]
    exact (eq_add_of_sub_eq hh.1).symm
  · change _ + P.obstructionWeight ρ hc z g q 1 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 1)]
    exact (eq_add_of_sub_eq hh.2.1).symm
  · change _ + P.obstructionWeight ρ hc z g q 2 = _
    rw [add_comm _ (P.obstructionWeight ρ hc z g q 2)]
    exact (eq_add_of_sub_eq hh.2.2).symm

def contractionFace (q : P.Position) (j : Fin 3) :
    (P.voltage ρ hc).FacePrism z
      ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w))
      {P.outer q,P.collarB q j,P.collarC q j} (P.collar_mem q j) :=
  (P.voltage ρ hc).correctedFacePrism z (P.obstructionCochain ρ hc z w)
    (P.obstructionCochain_self ρ hc z w) (P.obstructionCochain_reverse ρ hc z w)
    (P.collar_mem q j) (P.collar_injective q j) (P.obstructionCochain_triangle ρ hc z w hw q j)

include hw in
lemma threeFacePrism (s : Finset P.Vertex) (hs : s ∈ P.complex.faces) (h3 : s.card = 3) :
    Nonempty ((P.voltage ρ hc).FacePrism z
      ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w)) s hs) := by
  obtain ⟨q,j,hq⟩ := P.three_face_collar hs h3
  rw [P.collarFace_eq] at hq
  subst s
  exact ⟨P.contractionFace ρ hc z w hw q j⟩

def coverContraction : C(I × (P.voltage ρ hc).TotalSpace,(P.voltage ρ hc).TotalSpace) :=
  (P.voltage ρ hc).fromTrianglePrisms z
    ((P.voltage ρ hc).correctedEdgePrisms z (P.obstructionCochain ρ hc z w))
    (fun _ hs => P.simplex_card_le_three hs) (P.threeFacePrism ρ hc z w hw)
lemma coverContraction_initial (e : (P.voltage ρ hc).TotalSpace) :
    P.coverContraction ρ hc z w hw (0,e) = e :=
  (P.voltage ρ hc).fromTrianglePrisms_initial _ _ _ _ e
lemma coverContraction_final (e : (P.voltage ρ hc).TotalSpace) :
    P.coverContraction ρ hc z w hw (1,e) = z :=
  (P.voltage ρ hc).fromTrianglePrisms_final _ _ _ _ e

lemma coverContraction_fixed (a : P.Vertex) (g : G)
    (he : (P.voltage ρ hc).vertexLift a g = z) (t : I) :
    P.coverContraction ρ hc z w hw (t,z) = z := by
  have hz : (P.voltage ρ hc).edgeLift (edge_self P.complex a) g 0 = z :=
    ((P.voltage ρ hc).edgeLift_self a g 0).trans he
  calc
    P.coverContraction ρ hc z w hw (t,z) =
        P.coverContraction ρ hc z w hw (t,(P.voltage ρ hc).edgeLift (edge_self P.complex a) g 0) :=
      congrArg (fun e => P.coverContraction ρ hc z w hw (t,e)) hz.symm
    _ = z := by
      rw [coverContraction,(P.voltage ρ hc).fromTrianglePrisms_edge]
      exact (P.voltage ρ hc).correctedEdge_fixed z (P.obstructionCochain ρ hc z w) a g he t 0

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end
