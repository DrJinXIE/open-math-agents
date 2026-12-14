-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0203
import OAI.Fused.B0200
import OAI.Fused.B0218
import OAI.Fused.B0217
import OAI.Fused.B0154

-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeApexLocal
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
abbrev target := exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
  (letterWordClosed n w ell word) c hc f
abbrev frozen := exteriorWalkFrozen n w d ell hell (letterDart n w ∘ word)
  (letterWordClosed n w ell word) c hc f
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma start_link_constant {x y : P.Dart} (h : P.pairing.vertex.SameCycle x y) :
    start n w ((target n w d ell hell word c hc f).label (P.index x)) = start n w ((target n w d ell hell word c hc f).label (P.index y)) := by
  exact (sameCycle_le_of_apply
    (s := Setoid.ker (fun x => start n w ((target n w d ell hell word c hc f).label (P.index x))))
    (fun x => (P.respects.1 x).symm)) h

lemma apex_interior (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    ∃ s, P.index x = .inl s := by
  cases hx : P.index x with
  | inl s => exact ⟨s,rfl⟩
  | inr s =>
    rcases s with ⟨a,o,i⟩
    rw [hx] at ha
    cases o <;> change false = true at ha <;> cases ha

lemma index_edge_previous (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (x : P.Dart)
    (hy : (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index (P.pairing.vertex x))) = false) :
    P.index (P.pairing.edge x) = (frozen n w d ell hell word c hc f).next⁻¹ (P.index (P.pairing.vertex x)) := by
  have he : (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index (P.pairing.edge x))) = false := by
    have hk := P.kind (P.pairing.edge x)
    change (target n w d ell hell word c hc f).kind (P.index (P.pairing.vertex x)) = (target n w d ell hell word c hc f).kind (P.index (P.pairing.edge x)) at hk
    rw [← hk]; exact hy
  apply (frozen n w d ell hell word c hc f).next.injective
  simp only [Perm.inv_def,apply_symm_apply]
  exact (hm.commute ⟨P.pairing.edge x,he⟩).symm

lemma corner_previous (g : FanTriangle n w) (o : Bool) :
    rev n w ((target n w d ell hell word c hc f).label ((frozen n w d ell hell word c hc f).next⁻¹ (.inl (frozenCorner n w d g o)))) = cornerIn n w g o := by
  cases o <;> rfl
lemma corner_reverse (g : FanTriangle n w) (o : Bool) :
    (frozen n w d ell hell word c hc f).next⁻¹ (.inl (frozenCorner n w d g (!o))) = (target n w d ell hell word c hc f).opposite (.inl (frozenCorner n w d g o)) := by
  cases o <;> rfl
lemma corner_label (g : FanTriangle n w) (o : Bool) :
    (target n w d ell hell word c hc f).label (.inl (frozenCorner n w d g o)) = cornerOut n w g o := by
  cases o <;> rfl

lemma corner_ports (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex x) = .inl (frozenCorner n w d h p)) :
    cornerOut n w g o = cornerIn n w h p := by
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [index_edge_previous n w d ell hell word c hc f P hm x (by rw [hy]; rfl),hy,hx,
    corner_label] at he
  have hh := congrArg (rev n w) he
  rw [corner_previous,rev_rev] at hh
  exact hh.symm

lemma corner_no_two_step (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (hred : P.FullyReduced) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex x) = .inl (frozenCorner n w d h p)) :
    P.pairing.vertex (P.pairing.vertex x) ≠ x := by
  intro hh
  have hxy := corner_ports n w d ell hell word c hc f P hm hx hy
  have hyx := corner_ports n w d ell hell word c hc f P hm hy (by rw [hh]; exact hx)
  obtain ⟨rfl,rfl⟩ := reverse_corner_unique n w hxy hyx.symm
  apply hred x
  rw [index_edge_previous n w d ell hell word c hc f P hm x (by rw [hy]; rfl),hy,hx,corner_reverse]

lemma fan_corner {x : P.Dart} {g : FanTriangle n w} {o : Bool} {i : Fin 3}
    (hx : P.index x = .inl (.inr ⟨.inl g,o,i⟩))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    P.index x = .inl (frozenCorner n w d g o) := by
  rw [hx]
  have hh := apex_side_corner n w d g o i (by rw [hx] at ha; exact ha)
  cases o <;> fin_cases i <;> first | rfl | cases hh

lemma apex_cases (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    (∃ a e, P.index x = .inl (.inl (a,e))) ∨
      ∃ g o, P.index x = .inl (frozenCorner n w d g o) := by
  obtain ⟨s,hx⟩ := apex_interior n w d ell hell word c hc f P x ha
  cases s with
  | inl s => exact Or.inl ⟨s.1,s.2,hx⟩
  | inr s =>
    rcases s with ⟨g,o,i⟩
    rcases g with g | (s | z)
    · exact Or.inr ⟨g,o,fan_corner n w d ell hell word c hc f P hx ha⟩
    · exfalso
      change Fin 4 at i
      rw [hx] at ha
      cases o with
      | false =>
        change isApex n w (start n w (rev n w (squareSide n w s i))) = true at ha
        rw [squareSide_end] at ha
        cases ha
      | true =>
        change isApex n w (start n w (squareSide n w s i)) = true at ha
        rw [squareSide_start] at ha
        cases ha
    · exfalso
      change Fin 6 at i
      rw [hx] at ha
      cases o with
      | false =>
        change isApex n w (start n w (rev n w (letterDart n w (z.val i)))) = true at ha
        rw [rev_letter,start_letter] at ha
        cases ha
      | true =>
        change isApex n w (start n w (letterDart n w (z.val i))) = true at ha
        rw [start_letter] at ha
        cases ha

lemma top_adjacent_different (hred : P.FullyReduced) {x : P.Dart}
    {a b : Top n w} {e k : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e)))
    (hy : P.index (P.pairing.vertex x) = .inl (.inl (b,k)))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) : a ≠ b := by
  intro hab; subst b
  obtain ⟨j,hj⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hy
    ((SameCycle.rfl (f := P.pairing.face) (x := P.pairing.edge x)).apply_left)
  have hpair := P.paired x
  change (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) at hpair
  rw [hj,hx] at hpair
  change macroStep n w a j.adj = rev n w (macroStep n w a e.adj) at hpair
  have hj' : macroStep n w a j.symm.adj = macroStep n w a e.adj := by
    exact (macroStep_reverse n w a j.adj).trans
      ((congrArg (rev n w) hpair).trans (rev_rev n w _))
  have he : e = j.symm := macroStep_radial_injective n w a e j.symm
    (by rw [hx] at ha; exact ha) hj'.symm
  have hje : j = e.symm := by rw [he]; rfl
  apply hred x
  rw [hj,hx,hje]
  rfl

lemma top_unique_turn (hs : P.Simple) {x y : P.Dart} {a : Top n w}
    {e : MacroGraph.graph.Dart} (hx : P.index x = .inl (.inl (a,e)))
    (hxy : P.pairing.face.SameCycle x y) (b : Fan n w)
    (hax : start n w ((target n w d ell hell word c hc f).label (P.index x)) = .inr b)
    (hay : start n w ((target n w d ell hell word c hc f).label (P.index y)) = .inr b) : x = y := by
  obtain ⟨k,hk⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hx hxy
  rw [hx] at hax
  rw [hk] at hay
  change start n w (macroStep n w a e.adj) = .inr b at hax
  change start n w (macroStep n w a k.adj) = .inr b at hay
  have hax := (macroStep_start n w a e.adj).symm.trans hax
  have hay := (macroStep_start n w a k.adj).symm.trans hay
  have he : e.fst = k.fst := (macroVertex_at_apex n w a e.fst b hax).trans
    (macroVertex_at_apex n w a k.fst b hay).symm
  apply P.simple_front hs (by rw [hx]; rfl) hxy
  rw [hx,hk]
  exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl he))

lemma apex_no_fixed (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (hred : P.FullyReduced) (x : P.Dart)
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true) :
    P.pairing.vertex x ≠ x := by
  intro he
  rcases apex_cases n w d ell hell word c hc f P x ha with ⟨a,e,hx⟩ | ⟨g,o,hx⟩
  · exact top_adjacent_different n w d ell hell word c hc f P hred hx (by rw [he]; exact hx) ha rfl
  · have hports := corner_ports n w d ell hell word c hc f P hm hx (by rw [he]; exact hx)
    exact corner_bipartite n w g o (congrArg (dartPart n w) hports)

lemma link_card (hrad : P.RadialInjective (isApex n w)) (a : P.Dart) (b : Fan n w)
    (ha : start n w ((target n w d ell hell word c hc f).label (P.index a)) = .inr b) :
    Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle a x} ≤ 5 := by
  let j : {x : P.Dart // P.pairing.vertex.SameCycle a x} → Outgoing n w b := fun x =>
    ⟨(target n w d ell hell word c hc f).label (P.index x.val),(start_link_constant n w d ell hell word c hc f P x.property).symm.trans ha⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply hrad x.val y.val
    · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x.val))) = true
      rw [← start_link_constant n w d ell hell word c hc f P x.property,ha]; rfl
    · exact x.property.symm.trans y.property
    · exact congrArg Subtype.val hxy
  exact (Fintype.card_le_of_injective j hj).trans (card_outgoing n w b)

lemma vertex_inverse (x : P.Dart) :
    P.pairing.vertex⁻¹ x = P.pairing.edge (P.pairing.face⁻¹ x) := by
  apply P.pairing.vertex.injective
  rw [Perm.inv_def,apply_symm_apply]
  change x = P.pairing.face (P.pairing.edge (P.pairing.edge (P.pairing.face⁻¹ x)))
  rw [P.pairing.edge_edge,Perm.inv_def,apply_symm_apply]

lemma corner_incoming (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o)) :
    (target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)) = cornerIn n w g o := by
  rw [vertex_inverse]
  have hh := P.paired (P.pairing.face⁻¹ x)
  change (target n w d ell hell word c hc f).label (P.index (P.pairing.edge (P.pairing.face⁻¹ x))) =
    rev n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x))) at hh
  rw [hh,P.frozen_previous_index (frozen n w d ell hell word c hc f) hm (by rw [hx]; rfl),hx,corner_previous]

lemma triangle_bipartite (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o)) :
    dartPart n w ((target n w d ell hell word c hc f).label (P.index x)) ≠
      dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x))) := by
  rw [corner_incoming n w d ell hell word c hc f P hm hx,hx,corner_label]
  exact corner_bipartite n w g o

lemma triangle_inverse_no_two (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index (P.pairing.vertex⁻¹ x) = .inl (frozenCorner n w d h p)) :
    P.pairing.vertex⁻¹ (P.pairing.vertex⁻¹ x) ≠ x := by
  intro he
  have hn := corner_no_two_step n w d ell hell word c hc f P hm hred hy
    (by rw [Perm.inv_def,apply_symm_apply]; exact hx)
  rw [Perm.inv_def,apply_symm_apply] at hn
  have hh := congrArg P.pairing.vertex he
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact hn hh.symm

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeFanLink
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool) (b : Fan n w)

/-- ALL selected top polygons incident to this fan occurrence, not only those
whose boundary actually visits it. This implements source03's nominal weight. -/
abbrev SelectedTop := {z : P.Face // select z = true ∧ ∃ a : Top n w,
  P.faceKind z = .inl (.inl a) ∧ ∃ i, slot n w a i = b}

/-- Actual source vertices over this fan, represented in the chosen fragment. -/
abbrev ApexInstance := {z : P.Vertex //
  start n w ((target n w d ell hell word c hc f).label (P.index z.out)) = .inr b ∧
    ∃ x, P.vertexClass x = z ∧ select (P.faceClass x) = true}

noncomputable instance : Fintype (SelectedTop n w d ell hell word c hc f P select b) := Fintype.ofFinite _
noncomputable instance : Fintype (ApexInstance n w d ell hell word c hc f P select b) := Fintype.ofFinite _

def selectedOccurrence (F : SelectedTop n w d ell hell word c hc f P select b) : Top n w :=
  F.property.2.choose

lemma selectedOccurrence_kind (F : SelectedTop n w d ell hell word c hc f P select b) :
    P.faceKind F.val = .inl (.inl (selectedOccurrence n w d ell hell word c hc f P select b F)) :=
  F.property.2.choose_spec.1

lemma instance_start (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    start n w ((target n w d ell hell word c hc f).label (P.index x.val)) = .inr b := by
  have hh : P.pairing.vertex.SameCycle z.val.out x.val :=
    P.vertexClass_eq.mp ((P.vertexClass_out _).trans x.property.symm)
  exact (start_link_constant n w d ell hell word c hc f P hh).symm.trans z.property.1

lemma instance_apex (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x.val))) = true := by
  rw [instance_start n w d ell hell word c hc f P select b z x]; rfl

def selectedTopAt (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (hs : select (P.faceClass x.val) = true)
    (ht : ∃ a e, P.index x.val = .inl (.inl (a,e))) : SelectedTop n w d ell hell word c hc f P select b := by
  refine ⟨P.faceClass x.val,hs,?_⟩
  obtain ⟨a,e,hx⟩ := ht
  refine ⟨a,?_,?_⟩
  · change (target n w d ell hell word c hc f).kind (P.index x.val) = .inl (.inl a)
    rw [hx]; rfl
  · apply macroVertex_fan_slot n w b a e.fst
    have hh := instance_start n w d ell hell word c hc f P select b z x
    rw [hx] at hh
    exact (macroStep_start n w a e.adj).symm.trans hh

def fragmentMark (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    FanLink.Mark (SelectedTop n w d ell hell word c hc f P select b) :=
  if hs : select (P.faceClass x.val) = true then
    if ht : ∃ a e, P.index x.val = .inl (.inl (a,e)) then
      .top (selectedTopAt n w d ell hell word c hc f P select b z x hs ht)
    else .triangle
  else .absent

lemma mark_absent (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    fragmentMark n w d ell hell word c hc f P select b z x = .absent ↔ select (P.faceClass x.val) ≠ true := by
  unfold fragmentMark
  split_ifs <;> simp_all

lemma mark_top_face (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .top F) :
    F.val = P.faceClass x.val := by
  unfold fragmentMark at h
  split_ifs at h with hs ht
  exact congrArg Subtype.val (FanLink.Mark.top.inj h).symm

lemma mark_top_index (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .top F) :
    ∃ e, P.index x.val = .inl (.inl (selectedOccurrence n w d ell hell word c hc f P select b F,e)) := by
  have hk := selectedOccurrence_kind n w d ell hell word c hc f P select b F
  rw [mark_top_face n w d ell hell word c hc f P select b z x F h] at hk
  change (target n w d ell hell word c hc f).kind (P.index x.val) = .inl (.inl _) at hk
  cases hx : P.index x.val with
  | inl s =>
    cases s with
    | inl s =>
      rw [hx] at hk
      have ha := Sum.inl.inj (Sum.inl.inj hk)
      exact ⟨s.2,congrArg Sum.inl (congrArg Sum.inl (Prod.ext ha rfl))⟩
    | inr s => rw [hx] at hk; cases hk
  | inr s => rw [hx] at hk; cases hk

lemma mark_triangle_corner (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .triangle) :
    ∃ g o, P.index x.val = .inl (frozenCorner n w d g o) := by
  rcases apex_cases n w d ell hell word c hc f P x.val
    (instance_apex n w d ell hell word c hc f P select b z x) with ⟨a,e,hx⟩ | hh
  · have ht : ∃ a e, P.index x.val = .inl (.inl (a,e)) := ⟨a,e,hx⟩
    unfold fragmentMark at h
    split_ifs at h with hs
  · exact hh

lemma fragment_represented (z : ApexInstance n w d ell hell word c hc f P select b) :
    ∃ x, fragmentMark n w d ell hell word c hc f P select b z x ≠ .absent := by
  obtain ⟨x,hx,hs⟩ := z.property.2
  exact ⟨⟨x,hx⟩,fun h => (mark_absent n w d ell hell word c hc f P select b z ⟨x,hx⟩).mp h hs⟩

lemma fragment_card (hrad : P.RadialInjective (isApex n w))
    (z : ApexInstance n w d ell hell word c hc f P select b) : Fintype.card (P.Link z.val) ≤ 5 := by
  rw [P.link_card]
  exact link_card n w d ell hell word c hc f P hrad z.val.out b z.property.1

lemma fragment_no_fixed (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    P.linkNext z.val x ≠ x := by
  intro he
  have he' := congrArg Subtype.val he
  change P.pairing.vertex⁻¹ x.val = x.val at he'
  have hh := congrArg P.pairing.vertex he'
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact apex_no_fixed n w d ell hell word c hc f P hm hred x.val
    (instance_apex n w d ell hell word c hc f P select b z x) hh.symm

lemma fragment_bipartite (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d ell hell word c hc f P select b z x = .triangle) :
    dartPart n w ((target n w d ell hell word c hc f).label (P.index x.val)) ≠
      dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.linkNext z.val x).val)) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z x h
  exact triangle_bipartite n w d ell hell word c hc f P hm hx

lemma fragment_no_backtrack (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (hx : fragmentMark n w d ell hell word c hc f P select b z x = .triangle)
    (hy : fragmentMark n w d ell hell word c hc f P select b z (P.linkNext z.val x) = .triangle) :
    P.linkNext z.val (P.linkNext z.val x) ≠ x := by
  obtain ⟨g,o,hg⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z x hx
  obtain ⟨h,p,hh⟩ := mark_triangle_corner n w d ell hell word c hc f P select b z (P.linkNext z.val x) hy
  intro he
  exact triangle_inverse_no_two n w d ell hell word c hc f P hm hred hg hh (congrArg Subtype.val he)

lemma fragment_no_same_side (hred : P.FullyReduced)
    (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val)
    (F G : SelectedTop n w d ell hell word c hc f P select b)
    (hx : fragmentMark n w d ell hell word c hc f P select b z x = .top F)
    (hy : fragmentMark n w d ell hell word c hc f P select b z (P.linkNext z.val x) = .top G) :
    selectedOccurrence n w d ell hell word c hc f P select b F ≠ selectedOccurrence n w d ell hell word c hc f P select b G := by
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select b z x F hx
  obtain ⟨k,hk⟩ := mark_top_index n w d ell hell word c hc f P select b z (P.linkNext z.val x) G hy
  exact Ne.symm (top_adjacent_different n w d ell hell word c hc f P hred hk
    (by simpa only [P.linkNext_val,Perm.inv_def,apply_symm_apply] using he)
    (instance_apex n w d ell hell word c hc f P select b z (P.linkNext z.val x)))

lemma fragment_unique_turn (hs : P.Simple)
    (p q : Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val)
    (F : SelectedTop n w d ell hell word c hc f P select b)
    (hp : fragmentMark n w d ell hell word c hc f P select b p.1 p.2 = .top F)
    (hq : fragmentMark n w d ell hell word c hc f P select b q.1 q.2 = .top F) : p = q := by
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select b p.1 p.2 F hp
  have hface := (mark_top_face n w d ell hell word c hc f P select b p.1 p.2 F hp).symm.trans
    (mark_top_face n w d ell hell word c hc f P select b q.1 q.2 F hq)
  have hd := top_unique_turn n w d ell hell word c hc f P hs he (P.faceClass_eq.mp hface) b
    (instance_start n w d ell hell word c hc f P select b p.1 p.2)
    (instance_start n w d ell hell word c hc f P select b q.1 q.2)
  have hz : p.1 = q.1 := Subtype.ext (p.2.property.symm.trans
    ((congrArg P.vertexClass hd).trans q.2.property))
  rcases p with ⟨z,x⟩; rcases q with ⟨y,k⟩
  dsimp at hz hd
  subst y
  exact congrArg (Sigma.mk z) (Subtype.ext hd)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeFanCapacity
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma frozenCorner_start (g : FanTriangle n w) (o : Bool) :
    start n w ((target n w d ell hell word c hc f).label (.inl (frozenCorner n w d g o))) = .inr g.1 := by
  rw [corner_label]
  cases o <;> rfl

/-- The same indexed fan field occurs at most once at one normalized apex
instance, INCLUDING opposite triangle orientations. Opposite orientations
would force a canceling two-step vertex link. -/
lemma fan_field_once (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))
    {x y : P.Dart} {g : FanTriangle n w} {o p : Bool}
    (hx : P.index x = .inl (frozenCorner n w d g o))
    (hy : P.index y = .inl (frozenCorner n w d g p))
    (hxy : P.pairing.vertex.SameCycle x y) : x = y := by
  have hax : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true := by
    rw [hx,frozenCorner_start]; rfl
  by_cases hop : o = p
  · apply hrad x y hax hxy
    rw [hx,hy,hop]
  · have hprev : ∀ z : P.Dart, P.pairing.vertex.SameCycle (P.pairing.vertex⁻¹ z) z :=
      fun z => sameCycle_inv.mp (SameCycle.rfl (x := z)).apply_left
    have hp : p = !o := by cases o <;> cases p <;> simp_all
    have h1 : P.pairing.vertex⁻¹ x = y := by
      refine hrad _ _ ?_ ((hprev x).trans hxy) ?_
      · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)))) = true
        rw [start_link_constant n w d ell hell word c hc f P (hprev x)]
        exact hax
      · rw [corner_incoming n w d ell hell word c hc f P hm hx,hy,corner_label,hp]
        cases o <;> rfl
    have h2 : P.pairing.vertex⁻¹ y = x := by
      refine hrad _ _ ?_ ((hprev y).trans hxy.symm) ?_
      · change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ y)))) = true
        rw [start_link_constant n w d ell hell word c hc f P ((hprev y).trans hxy.symm)]
        exact hax
      · rw [corner_incoming n w d ell hell word c hc f P hm hy,hx,corner_label,hp]
        cases o <;> rfl
    exact False.elim (triangle_inverse_no_two n w d ell hell word c hc f P hm hred hx
      (by rw [h1]; exact hy) (by rw [h1,h2]))

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeRawPosition
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

/-- The outside has no occurrence position. Its letters are genuine boundary
penalties, and cannot be silently identified with a random row field. -/
def stepPosition : WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell
    (letterDart n w ∘ word) (letterWordClosed n w ell word) → Option (RawPosition n w d)
  | .inl s => some (rawPosition n w d s)
  | .inr _ => none

variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma stepPosition_some {x : P.Dart} {p : RawPosition n w d}
    (hp : stepPosition n w d ell hell word c hc f (P.index x) = some p) :
    ∃ s, P.index x = .inl s ∧ rawPosition n w d s = p := by
  cases hi : P.index x with
  | inl s => exact ⟨s,rfl,Option.some.inj (by rw [hi] at hp; exact hp)⟩
  | inr s => rw [hi] at hp; cases hp

lemma raw_position_once_per_face (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x y : P.Dart} {p : RawPosition n w d} (hxy : P.pairing.face.SameCycle x y)
    (hx : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hy : isLetter n w ((target n w d ell hell word c hc f).label (P.index y)) = true)
    (hpx : stepPosition n w d ell hell word c hc f (P.index x) = some p)
    (hpy : stepPosition n w d ell hell word c hc f (P.index y) = some p) : x = y := by
  obtain ⟨s,hxs,hps⟩ := stepPosition_some n w d ell hell word c hc f P hpx
  obtain ⟨t,hyt,hpt⟩ := stepPosition_some n w d ell hell word c hc f P hpy
  rw [hxs] at hx; rw [hyt] at hy
  have hcx := raw_step_cases n w d s hx
  have hcy := raw_step_cases n w d t hy
  rw [hps] at hcx; rw [hpt] at hcy
  rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy
  · exact P.normalized_index_inj hs _ hm hxy (by rw [hxs,hyt,hcx,hcy])
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy (by
      rw [hxs,hyt,hcx,hcy]; rfl))
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy.symm (by
      rw [hxs,hyt,hcx,hcy]; rfl))
  · exact P.normalized_index_inj hs _ hm hxy (by rw [hxs,hyt,hcx,hcy])

lemma contact_position_different (hred : P.FullyReduced) {x : P.Dart}
    {p : RawPosition n w d}
    (hx : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hpx : stepPosition n w d ell hell word c hc f (P.index x) = some p)
    (hpy : stepPosition n w d ell hell word c hc f (P.index (P.pairing.edge x)) = some p) : False := by
  obtain ⟨s,hxs,hps⟩ := stepPosition_some n w d ell hell word c hc f P hpx
  obtain ⟨t,hyt,hpt⟩ := stepPosition_some n w d ell hell word c hc f P hpy
  have he := P.paired x
  rw [hxs,hyt] at he
  change walkLabel n w d t = rev n w (walkLabel n w d s) at he
  rw [hxs] at hx
  have ht : isLetter n w (walkLabel n w d t) = true := by rw [he]; exact hx
  have hp := raw_position_reverse n w d hx ht (hps.trans hpt.symm) he
  apply hred x
  rw [hxs,hyt,hp]
  rfl

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeFrozenSide
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma frozen_side_exists (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {k : FrozenCell n w d} {o : Bool} {i : Fin ((frozenBoundary n w d).size k)}
    (hx : P.index x = .inl (.inr ⟨k,o,i⟩)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.pairing.face.SameCycle x y ∧ P.index y = .inl (.inr ⟨k,o,j⟩) := by
  let x' : P.FrozenDart := ⟨x,by rw [hx]; rfl⟩
  have hh : (frozen n w d ell hell word c hc f).next.SameCycle (P.index x) (.inl (.inr ⟨k,o,j⟩)) := by
    rw [hx]
    apply semiconj_perm_sameCycle (f := (frozenBoundary n w d).next)
      (j := Sum.inl ∘ Sum.inr) (fun s => rfl) ((frozenBoundary n w d).side_sameCycle k o i j)
  obtain ⟨y,hy,he⟩ := hm.orbit_surjective x' hh
  exact ⟨y.val,sameCycle_subtypePerm.mp hy,he⟩

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeExceptional
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

lemma exceptional_next (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (.inl (a,exceptionalMacro))) :
    P.index (P.pairing.face x) = .inl (.inl (a,looseMacro)) := by
  obtain ⟨e,he⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx (SameCycle.rfl.apply_right)
  have hh := P.closed x
  change (target n w d ell hell word c hc f).front (P.index (P.pairing.face x)) = (target n w d ell hell word c hc f).back (P.index x) at hh
  rw [he,hx] at hh
  have hf : e.fst = MacroGraph.exceptional := congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj hh))
  have hn : e ≠ exceptionalMacro.symm := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face x) (by rw [hx]; rfl)
      (SameCycle.rfl.apply_right)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_successor e hf hn]

lemma exceptional_previous (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (.inl (a,exceptionalMacro.symm))) :
    P.index (P.pairing.face⁻¹ x) = .inl (.inl (a,looseMacro.symm)) := by
  have hxy : P.pairing.face.SameCycle x (P.pairing.face⁻¹ x) :=
    sameCycle_inv.mp (SameCycle.rfl.apply_right)
  obtain ⟨e,he⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx hxy
  have hh := P.closed (P.pairing.face⁻¹ x)
  rw [Perm.inv_def,apply_symm_apply] at hh
  change (target n w d ell hell word c hc f).front (P.index x) = (target n w d ell hell word c hc f).back (P.index (P.pairing.face⁻¹ x)) at hh
  rw [he,hx] at hh
  have hf : e.snd = MacroGraph.exceptional := (congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj hh))).symm
  have hn : e ≠ exceptionalMacro := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face⁻¹ x) (by rw [hx]; rfl) hxy
    rw [he,hx,hh]; rfl
  rw [he,exceptional_predecessor e hf hn]

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeMacroPolygon
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

/-- The actual simple macro polygon carried by one free source face. Its
vertices are the original TEMPLATE vertices in their original cyclic order,
not the possibly identified letter-bouquet vertices. This supplies the finite
macro-cycle perimeter/three-fan bounds from the produced normal picture. -/
noncomputable def mappedMacroPolygon (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (.inl (a,e))) :
    MacroGraph.Polygon := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  let b : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hfree (y : I) : (target n w d ell hell word c hc f).free
      ((target n w d ell hell word c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  have hclose (y : I) : (j (q y)).fst = (j y).snd := by
    have h := P.closed y.val
    change (target n w d ell hell word c hc f).front (P.index (q y).val) = (target n w d ell hell word c hc f).back (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  exact {
    n := Fintype.card I
    vertex := fun i => (j (b i)).fst
    next := b.trans (q.trans b.symm)
    injective := by
      intro i k hik
      apply b.injective
      apply Subtype.ext
      apply P.simple_front hs (hfree (b i)) ((b i).property.symm.trans (b k).property)
      rw [hj,hj]
      exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
    adjacent := by
      intro i
      change MacroGraph.Adjacent (j (b i)).fst (j (b (b.symm (q (b i))))).fst
      rw [b.apply_symm_apply,hclose]
      exact (j (b i)).adj
    no_backtrack := by
      intro i hi
      have hv := congrArg (fun k => (b k).val) hi
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hv
      exact hb (b i).val (hfree (b i)) hv }

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeApexProducer
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

abbrev SelectedOccurrence := {a : Top n w // ∃ F : P.Face, select F = true ∧ P.faceKind F = .inl (.inl a)}

noncomputable instance : Fintype (SelectedOccurrence n w d ell hell word c hc f P select) := Fintype.ofFinite _

variable (b : Fan n w)

def selectedOccurrence' (F : SelectedTop n w d ell hell word c hc f P select b) :
    SelectedOccurrence n w d ell hell word c hc f P select :=
  ⟨selectedOccurrence n w d ell hell word c hc f P select b F,F.val,F.property.1,
    selectedOccurrence_kind n w d ell hell word c hc f P select b F⟩

/-- The actual selected fragment of an actual normalized genus-zero mapped
picture supplies EVERY field of the local fan-link data. No apex bound,
no triangle-link normality and no contact separation is assumed. -/
def indexedFanData (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.IndexedFanData (ApexInstance n w d ell hell word c hc f P select b)
      (SelectedTop n w d ell hell word c hc f P select b) (SelectedOccurrence n w d ell hell word c hc f P select)
      (fun z => P.Link z.val) where
  next := fun z => P.linkNext z.val
  cyclic := fun z => P.link_cyclic z.val
  mark := fragmentMark n w d ell hell word c hc f P select b
  line := fun _ x => dartPart n w ((target n w d ell hell word c hc f).label (P.index x.val))
  occurrence := selectedOccurrence' n w d ell hell word c hc f P select b
  represented := fragment_represented n w d ell hell word c hc f P select b
  card_le := fragment_card n w d ell hell word c hc f P select b hrad
  no_fixed := fragment_no_fixed n w d ell hell word c hc f P select b hm hred
  bipartite := fragment_bipartite n w d ell hell word c hc f P select b hm
  no_backtrack := fragment_no_backtrack n w d ell hell word c hc f P select b hm hred
  no_same_side := by
    intro z x F G hx hy h
    exact fragment_no_same_side n w d ell hell word c hc f P select b hred z x F G hx hy (congrArg Subtype.val h)
  unique_turn := fragment_unique_turn n w d ell hell word c hc f P select b hs

def actualFanData (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.FanData (Fintype.card (ApexInstance n w d ell hell word c hc f P select b))
      (Fintype.card (SelectedTop n w d ell hell word c hc f P select b))
      (Fintype.card (SelectedOccurrence n w d ell hell word c hc f P select)) :=
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).toFin

/-- Source03's complete one-fan nominal apex inequality, now for the actual
link extraction, and for EVERY selection of source faces in the picture. -/
theorem actual_apex_bound (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    let L := actualFanData n w d ell hell word c hc f P select b hs hm hred hrad
    (L.turns : ℝ) + 2 * ((L.weight : ℝ) - Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) ≤
      ((L.triangles : ℝ) + L.payments) / 2 + 2 * L.partialCount := by
  exact (actualFanData n w d ell hell word c hc f P select b hs hm hred hrad).apex_bound

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeInstanceAt
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

def apexInstanceAt (b : Fan n w) (x : P.Dart)
    (hs : select (P.faceClass x) = true)
    (hx : start n w ((target n w d ell hell word c hc f).label (P.index x)) = .inr b) :
    ApexInstance n w d ell hell word c hc f P select b :=
  ⟨P.vertexClass x,by
    have hh : P.pairing.vertex.SameCycle (P.vertexClass x).out x :=
      P.vertexClass_eq.mp (P.vertexClass_out _)
    exact (start_link_constant n w d ell hell word c hc f P hh).trans hx,
    x,rfl,hs⟩

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeSlots
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

abbrev SelectedTopFace := {F : P.Face // select F = true ∧ ∃ a : Top n w, P.faceKind F = .inl (.inl a)}
noncomputable instance : Fintype (SelectedTopFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def faceOccurrence (F : SelectedTopFace n w d ell hell word c hc f P select) : Top n w := F.property.2.choose
lemma faceOccurrence_kind (F : SelectedTopFace n w d ell hell word c hc f P select) :
    P.faceKind F.val = .inl (.inl (faceOccurrence n w d ell hell word c hc f P select F)) := F.property.2.choose_spec

def topSlot (F : SelectedTopFace n w d ell hell word c hc f P select) (i : Fin 7) :
    Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b :=
  ⟨slot n w (faceOccurrence n w d ell hell word c hc f P select F) i,
    F.val,F.property.1,faceOccurrence n w d ell hell word c hc f P select F,
    faceOccurrence_kind n w d ell hell word c hc f P select F,i,rfl⟩

lemma topSlot_injective : Function.Injective
    (fun p : SelectedTopFace n w d ell hell word c hc f P select × Fin 7 => topSlot n w d ell hell word c hc f P select p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b => z.2.val) h
  · exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d ell hell word c hc f P select b => z.1.val.1) h

lemma topSlot_surjective : Function.Surjective
    (fun p : SelectedTopFace n w d ell hell word c hc f P select × Fin 7 => topSlot n w d ell hell word c hc f P select p.1 p.2) := by
  rintro ⟨b,F⟩
  obtain ⟨a,ha,i,hi⟩ := F.property.2
  let H : SelectedTopFace n w d ell hell word c hc f P select := ⟨F.val,F.property.1,a,ha⟩
  have hocc : faceOccurrence n w d ell hell word c hc f P select H = a :=
    Sum.inl.inj (Sum.inl.inj ((faceOccurrence_kind n w d ell hell word c hc f P select H).symm.trans ha))
  have hslot : slot n w (faceOccurrence n w d ell hell word c hc f P select H) i = b := by rw [hocc,hi]
  refine ⟨(H,i),?_⟩
  apply Sigma.ext hslot
  apply (Subtype.heq_iff_coe_eq (fun z => by change (select z = true ∧ ∃ a, P.faceKind z = .inl (.inl a) ∧ ∃ j, slot n w a j = slot n w (faceOccurrence n w d ell hell word c hc f P select H) i) ↔ _; rw [hslot])).mpr
  rfl

/-- Each selected top polygon contributes all seven indexed fan slots,
including the fan slots its simple boundary omits. -/
theorem fragment_slots_eq :
    (∑ b : Fan n w, Fintype.card (SelectedTop n w d ell hell word c hc f P select b)) =
      7 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) := by
  rw [← Fintype.card_sigma]
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨topSlot_injective n w d ell hell word c hc f P select,topSlot_surjective n w d ell hell word c hc f P select⟩)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h.symm

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeMultiplicity
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

abbrev RawPositionSide (p : RawPosition n w d) := {x : P.Dart // select (P.faceClass x) = true ∧
  isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true ∧ stepPosition n w d ell hell word c hc f (P.index x) = some p}
noncomputable instance (p : RawPosition n w d) : Fintype (RawPositionSide n w d ell hell word c hc f P select p) :=
  Fintype.ofFinite _

abbrev KindFace (k : WalkKind n w d) := {F : P.Face // select F = true ∧ P.faceKind F = .inl k}
noncomputable instance (k : WalkKind n w d) : Fintype (KindFace n w d ell hell word c hc f P select k) :=
  Fintype.ofFinite _

/-- Top loose fields and every decoration field occur at most once in each
selected source face of that occurrence. -/
lemma raw_multiplicity_le_faces (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (frozen n w d ell hell word c hc f)) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select p) ≤
      Fintype.card (KindFace n w d ell hell word c hc f P select (walkKind n w d (rawRepresentative n w d p))) := by
  let g : RawPositionSide n w d ell hell word c hc f P select p →
      KindFace n w d ell hell word c hc f P select (walkKind n w d (rawRepresentative n w d p)) := fun x =>
    ⟨P.faceClass x.val,x.property.1,by
      obtain ⟨s,hi,hp⟩ := stepPosition_some n w d ell hell word c hc f P x.property.2.2
      change (target n w d ell hell word c hc f).kind (P.index x.val) = _
      rw [hi]
      change Sum.inl (walkKind n w d s) = _
      rw [ConeSkeleton.raw_kind n w d s,hp]⟩
  apply Fintype.card_le_of_injective g
  intro x y h
  apply Subtype.ext
  exact raw_position_once_per_face n w d ell hell word c hc f P hs hb hm
    (P.faceClass_eq.mp (congrArg Subtype.val h)) x.property.2.1 y.property.2.1
    x.property.2.2 y.property.2.2

lemma raw_fan_index {x : P.Dart} {g : FanTriangle n w}
    (hr : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = true)
    (hp : stepPosition n w d ell hell word c hc f (P.index x) = some (.inr (.inl g))) :
    ∃ o, P.index x = .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩) := by
  obtain ⟨s,he,hp⟩ := stepPosition_some n w d ell hell word c hc f P hp
  rw [he] at hr
  cases s with
  | inl s => cases hp
  | inr s =>
    rcases s with ⟨k,o,i⟩
    rcases k with h | (q | q)
    · have hg : h = g := Sum.inl.inj (Sum.inr.inj hp)
      have hi := fan_letter_index n w d h o i hr
      subst h; subst i
      exact ⟨o,he⟩
    · cases hp
    · cases hp

lemma raw_fan_previous (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩)) :
    P.index (P.pairing.face⁻¹ x) = .inl (frozenCorner n w d g o) := by
  rw [P.frozen_previous_index (frozen n w d ell hell word c hc f) hm (by rw [hx]; rfl),hx]
  cases o <;> rfl

lemma raw_fan_previous_start (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (g : FanTriangle n w) (x : RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g))) :
    start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x.val))) = .inr g.1 := by
  obtain ⟨o,ho⟩ := raw_fan_index n w d ell hell word c hc f P x.property.2.1 x.property.2.2
  rw [raw_fan_previous n w d ell hell word c hc f P hm ho,frozenCorner_start]

/-- A fan field's selected copies inject into the ACTUAL represented apex
instances, not into an assumed nominal collection of links. -/
lemma raw_fan_multiplicity_le (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (g : FanTriangle n w) :
    Fintype.card (RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g))) ≤
      Fintype.card (ApexInstance n w d ell hell word c hc f P select g.1) := by
  let j : RawPositionSide n w d ell hell word c hc f P select (.inr (.inl g)) →
      ApexInstance n w d ell hell word c hc f P select g.1 := fun x =>
    apexInstanceAt n w d ell hell word c hc f P select g.1 (P.pairing.face⁻¹ x.val)
      (by rw [P.faceClass_previous]; exact x.property.1)
      (raw_fan_previous_start n w d ell hell word c hc f P select hm g x)
  apply Fintype.card_le_of_injective j
  intro x y h
  obtain ⟨o,ho⟩ := raw_fan_index n w d ell hell word c hc f P x.property.2.1 x.property.2.2
  obtain ⟨p,hp⟩ := raw_fan_index n w d ell hell word c hc f P y.property.2.1 y.property.2.2
  have hv : P.vertexClass (P.pairing.face⁻¹ x.val) = P.vertexClass (P.pairing.face⁻¹ y.val) :=
    congrArg Subtype.val h
  have hh := fan_field_once n w d ell hell word c hc f P hm hred hrad
    (raw_fan_previous n w d ell hell word c hc f P hm ho) (raw_fan_previous n w d ell hell word c hc f P hm hp)
    (P.vertexClass_eq.mp hv)
  exact Subtype.ext ((P.pairing.face⁻¹).injective hh)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeRadialBoundary
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

def walkApex (x : P.Dart) := isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x)))
def walkSelected (x : P.Dart) := select (P.faceClass x)
def walkRadial (x : P.Dart) : Prop := isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = false

abbrev RadialBoundarySide := P.pairing.BoundarySide (fun x => walkSelected n w d ell hell word c hc f P select x = true)
  (walkRadial n w d ell hell word c hc f P)

lemma walk_apex_previous (x : P.Dart) :
    walkApex n w d ell hell word c hc f P (P.pairing.vertex⁻¹ x) = walkApex n w d ell hell word c hc f P x := by
  exact congrArg (isApex n w) (start_link_constant n w d ell hell word c hc f P
    (sameCycle_inv.mp (SameCycle.rfl.apply_left)))
lemma walk_apex_paired (x : P.Dart) (hx : walkApex n w d ell hell word c hc f P x = true) :
    walkApex n w d ell hell word c hc f P (P.pairing.edge x) = false := by
  change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)))) = false
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [he]
  exact radial n w _ hx
lemma walk_apex_radial (x : P.Dart) (hx : walkApex n w d ell hell word c hc f P x = true) :
    walkRadial n w d ell hell word c hc f P x := by
  change isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true at hx
  change isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) = false
  generalize hh : (target n w d ell hell word c hc f).label (P.index x) = l at *
  rcases l with ⟨e,o⟩
  cases e with
  | inl a => cases hx
  | inr e => rfl
lemma walk_radial_paired (x : P.Dart) :
    walkRadial n w d ell hell word c hc f P (P.pairing.edge x) ↔ walkRadial n w d ell hell word c hc f P x := by
  unfold walkRadial
  have he : (target n w d ell hell word c hc f).label (P.index (P.pairing.edge x)) = rev n w ((target n w d ell hell word c hc f).label (P.index x)) := P.paired x
  rw [he]
  rfl

lemma walk_transitions_le_boundary : Fintype.card
    (P.pairing.VertexTransition (walkApex n w d ell hell word c hc f P) (walkSelected n w d ell hell word c hc f P select)) ≤
    Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select) := by
  apply P.pairing.vertex_transitions_le_boundary
  · intro x; exact congrArg select (P.faceClass_apply x)
  · exact walk_apex_previous n w d ell hell word c hc f P
  · exact walk_apex_paired n w d ell hell word c hc f P
  · exact walk_apex_radial n w d ell hell word c hc f P
  · exact walk_radial_paired n w d ell hell word c hc f P

lemma fragment_active (b : Fan n w) (z : ApexInstance n w d ell hell word c hc f P select b) (x : P.Link z.val) :
    (fragmentMark n w d ell hell word c hc f P select b z x).plain.active = select (P.faceClass x.val) := by
  unfold fragmentMark
  split_ifs with hs ht <;> simp_all [FanLink.Mark.plain,FanLink.State.active]

/-- Tags on actual apex corners are determined by their source dart. -/
lemma apexCorner_injective : Function.Injective
    (fun p : Σ b : Fan n w, Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val => p.2.2.val) := by
  rintro ⟨b,z,x⟩ ⟨a,y,k⟩ h
  have hb : b = a := Sum.inr.inj ((instance_start n w d ell hell word c hc f P select b z x).symm.trans
    ((congrArg (fun t => start n w ((target n w d ell hell word c hc f).label (P.index t))) h).trans
      (instance_start n w d ell hell word c hc f P select a y k)))
  subst a
  have hz : z = y := Subtype.ext (x.property.symm.trans ((congrArg P.vertexClass h).trans k.property))
  subst y
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))

variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllBoundaryIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).BoundaryIndex

def boundaryTransition (p : AllBoundaryIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    P.pairing.VertexTransition (walkApex n w d ell hell word c hc f P) (walkSelected n w d ell hell word c hc f P select) := by
  refine ⟨p.2.val.2.val,instance_apex n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  have hh := p.2.property
  change (fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2).plain.active ≠
    (fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 (P.linkNext p.2.val.1.val p.2.val.2)).plain.active at hh
  rw [fragment_active,fragment_active] at hh
  exact hh

lemma boundaryTransition_injective : Function.Injective
    (boundaryTransition n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh : (⟨p.1,p.2.val⟩ : Σ b : Fan n w, Σ z : ApexInstance n w d ell hell word c hc f P select b, P.Link z.val) =
      ⟨q.1,q.2.val⟩ := apexCorner_injective n w d ell hell word c hc f P select (congrArg Subtype.val h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allBoundaryIndex_card : Fintype.card (AllBoundaryIndex n w d ell hell word c hc f P select hs hm hred hrad) =
    ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).boundary := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natBoundaryIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

/-- The partial-apex error is paid by actual radial boundary sides. No
radial-side accounting identity is supplied as an extra hypothesis. -/
theorem actual_radial_sides :
    (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).boundary) ≤
      Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select) := by
  rw [← allBoundaryIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact (Fintype.card_le_of_injective _
    (boundaryTransition_injective n w d ell hell word c hc f P select hs hm hred hrad)).trans
    (walk_transitions_le_boundary n w d ell hell word c hc f P select)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeTriangleTransport
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllTriangleIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).TriangleIndex
abbrev triangleCorner (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.2.val

def triangleRawDart (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) : P.Dart :=
  P.pairing.face (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p)

lemma triangle_selected (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    select (P.faceClass (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p)) = true := by
  by_contra hh
  have hx := (mark_absent n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
  have ht := p.2.property
  change fragmentMark n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 = .triangle at ht
  rw [hx] at ht
  cases ht

lemma triangle_raw_index (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    ∃ g o, P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      .inl (.inr ⟨.inl g,o,(1 : Fin 3)⟩) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  have he := hm.commute ⟨p.2.val.2.val,by rw [hx]; rfl⟩
  change P.index (P.pairing.face p.2.val.2.val) =
    (frozen n w d ell hell word c hc f).next (P.index p.2.val.2.val) at he
  refine ⟨g,o,?_⟩
  change P.index (P.pairing.face p.2.val.2.val) = _
  rw [he,hx]
  cases o <;> rfl

lemma triangleRawDart_injective : Function.Injective
    (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh := apexCorner_injective n w d ell hell word c hc f P select
    (a₁ := ⟨p.1,p.2.val⟩) (a₂ := ⟨q.1,q.2.val⟩) (P.pairing.face.injective h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allTriangleIndex_card :
    Fintype.card (AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTriangleIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

abbrev SelectedTriangleFace := {F : P.Face // select F = true ∧
  ∃ g : FanTriangle n w, P.faceKind F = .inl (.inr (.inl g))}
noncomputable instance : Fintype (SelectedTriangleFace n w d ell hell word c hc f P select) := Fintype.ofFinite _

def triangleFace (p : AllTriangleIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    SelectedTriangleFace n w d ell hell word c hc f P select := by
  refine ⟨P.faceClass (triangleCorner n w d ell hell word c hc f P select hs hm hred hrad p),
    triangle_selected n w d ell hell word c hc f P select hs hm hred hrad p,?_⟩
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d ell hell word c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  refine ⟨g,?_⟩
  change (target n w d ell hell word c hc f).kind (P.index p.2.val.2.val) = _
  rw [hx]
  rfl

lemma triangleFace_surjective : Function.Surjective
    (triangleFace n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro F
  obtain ⟨g,hg⟩ := F.property.2
  have ho := P.faceClass_out F.val
  have hg' : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inr (.inl g)) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact hg
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin 3), P.index F.val.out = .inl (.inr ⟨.inl g,o,i⟩) := by
    cases h : P.index F.val.out with
    | inl s =>
      cases s with
      | inl x => rw [h] at hg'; cases hg'
      | inr s =>
        rcases s with ⟨k,o,i⟩
        rw [h] at hg'
        have hk : k = .inl g := Sum.inr.inj (Sum.inl.inj hg')
        subst k
        exact ⟨o,i,rfl⟩
    | inr s => rw [h] at hg'; cases hg'

  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d ell hell word c hc f P hm hi (if o then (0 : Fin 3) else (2 : Fin 3))
  have hface : P.faceClass y = F.val := ((P.faceClass_eq).mpr hy).symm.trans ho
  have hsel : select (P.faceClass y) = true := by rw [hface]; exact F.property.1
  have hstart : start n w ((target n w d ell hell word c hc f).label (P.index y)) = .inr g.1 := by
    change P.index y = .inl (frozenCorner n w d g o) at he
    rw [he,corner_label]
    cases o <;> rfl
  let z := apexInstanceAt n w d ell hell word c hc f P select g.1 y hsel hstart
  let x : P.Link z.val := ⟨y,rfl⟩
  have hnot : ¬∃ a e, P.index y = .inl (.inl (a,e)) := by rw [he]; simp
  have hmark : fragmentMark n w d ell hell word c hc f P select g.1 z x = .triangle := by
    unfold fragmentMark
    rw [dite_eq_left hsel,dite_eq_right hnot]
  refine ⟨⟨g.1,⟨⟨z,x⟩,hmark⟩⟩,?_⟩
  exact Subtype.ext hface

lemma selectedTriangles_le :
    Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) ≤
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact Fintype.card_le_of_surjective _ (triangleFace_surjective n w d ell hell word c hc f P select hs hm hred hrad)

lemma triangleFace_injective (hb : P.NoBigon) : Function.Injective
    (triangleFace n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q he
  apply triangleRawDart_injective n w d ell hell word c hc f P select hs hm hred hrad
  have hface := congrArg Subtype.val he
  change P.faceClass p.2.val.2.val = P.faceClass q.2.val.2.val at hface
  have hf : P.faceClass (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      P.faceClass (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad q) := by
    simpa only [triangleRawDart,P.faceClass_apply] using hface
  obtain ⟨g,o,hp⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad p
  obtain ⟨g',o',hq⟩ := triangle_raw_index n w d ell hell word c hc f P select hs hm hred hrad q
  have hk := congrArg P.faceKind hf
  change (target n w d ell hell word c hc f).kind (P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad p)) =
    (target n w d ell hell word c hc f).kind (P.index (triangleRawDart n w d ell hell word c hc f P select hs hm hred hrad q)) at hk
  rw [hp,hq] at hk
  have hg : g = g' := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hk))
  apply raw_position_once_per_face n w d ell hell word c hc f P hs hb hm
    (p := .inr (.inl g)) (P.faceClass_eq.mp hf)
  · rw [hp]; cases o <;> rfl
  · rw [hq]; cases o' <;> rfl
  · rw [hp]; rfl
  · rw [hq,hg]; rfl

lemma selectedTriangles_eq (hb : P.NoBigon) :
    Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d ell hell word c hc f P select hs hm hred hrad]
  exact (Fintype.card_congr (Equiv.ofBijective _
    ⟨triangleFace_injective n w d ell hell word c hc f P select hs hm hred hrad hb,
     triangleFace_surjective n w d ell hell word c hc f P select hs hm hred hrad⟩)).symm

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativePayment
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)

lemma top_exceptional_incoming {x : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e)))
    (ha : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true)
    (hl : dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x))) = false) :
    P.index (P.pairing.face⁻¹ x) = .inl (.inl (a,exceptionalMacro.symm)) := by
  obtain ⟨k,hk⟩ := exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx
    (sameCycle_inv.mp (SameCycle.rfl.apply_right))
  have hei : (target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)) =
      rev n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.face⁻¹ x))) := by
    rw [vertex_inverse]
    exact P.paired _
  have hax : isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ x)))) = true :=
    (walk_apex_previous n w d ell hell word c hc f P x).trans ha
  rw [hei,hk] at hl hax
  have hlab : macroStep n w a k.symm.adj = rev n w (macroStep n w a k.adj) :=
    macroStep_reverse n w a k.adj
  have he : k.symm = exceptionalMacro := macro_exceptional_port n w a k.symm
    (by rw [hlab]; exact hax)
    (by rw [hlab]; exact hl)
  have hh : k = exceptionalMacro.symm := congrArg SimpleGraph.Dart.symm he
  rw [hk,hh]

variable (hs : P.Simple) (hb : P.NoBigon)
  (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllPaymentIndex := Σ b : Fan n w,
  (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).PaymentIndex

abbrev paymentCorner (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.1.2.val
abbrev paymentBool (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) := p.2.val.2

def paymentRawDart (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) : P.Dart :=
  if paymentBool n w d ell hell word c hc f P select hs hm hred hrad p then
    P.pairing.face (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p)
  else P.pairing.face⁻¹ (P.pairing.face⁻¹ (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p))

include hb in
lemma payment_raw_index (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    ∃ a, P.index (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad p) =
      .inl (.inl (a,if paymentBool n w d ell hell word c hc f P select hs hm hred hrad p then looseMacro else looseMacro.symm)) := by
  obtain ⟨F,hF⟩ := p.2.property.1
  obtain ⟨e,he⟩ := mark_top_index n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  let a := selectedOccurrence n w d ell hell word c hc f P select p.1 F
  refine ⟨a,?_⟩
  have ha := instance_apex n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2
  have hl := p.2.property.2
  cases ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p
  · have hl' : dartPart n w ((target n w d ell hell word c hc f).label (P.index (P.pairing.vertex⁻¹ p.2.val.1.2.val))) = false := by
      simpa only [indexedFanData,ho,Bool.false_eq_true,↓reduceIte,P.linkNext_val] using hl
    have hx := top_exceptional_incoming n w d ell hell word c hc f P he ha hl'
    simpa only [paymentRawDart,ho,Bool.false_eq_true,↓reduceIte] using
      exceptional_previous n w d ell hell word c hc f P hs hb hx
  · have hl' : dartPart n w (macroStep n w a e.adj) = false := by
      simpa only [indexedFanData,ho,↓reduceIte,he,target,exteriorWalkTarget,WalkCellTarget.withExterior,Sum.elim_inl,walkTarget,walkLabel] using hl
    have hh : e = exceptionalMacro := macro_exceptional_port n w a e
      (by simpa only [he,target,exteriorWalkTarget,WalkCellTarget.withExterior,Sum.elim_inl,walkTarget,walkLabel] using ha) hl'
    have hx : P.index p.2.val.1.2.val = .inl (.inl (a,exceptionalMacro)) := by rw [he,hh]
    simpa only [paymentRawDart,ho,↓reduceIte] using
      exceptional_next n w d ell hell word c hc f P hs hb hx

lemma payment_selected (p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) :
    select (P.faceClass (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad p)) = true := by
  obtain ⟨F,hF⟩ := p.2.property.1
  have hf := mark_top_face n w d ell hell word c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  have hx : select (P.faceClass p.2.val.1.2.val) = true := by rw [← hf]; exact F.property.1
  unfold paymentRawDart
  split_ifs <;> simpa only [P.faceClass_apply,P.faceClass_previous] using hx

lemma payment_param_injective : Function.Injective (fun p : AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad =>
    (paymentCorner n w d ell hell word c hc f P select hs hm hred hrad p,paymentBool n w d ell hell word c hc f P select hs hm hred hrad p)) := by
  rintro ⟨b,⟨⟨⟨z,x⟩,o⟩,hp⟩⟩ ⟨a,⟨⟨⟨y,k⟩,q⟩,hq⟩⟩ hh
  obtain ⟨hx,ho⟩ := Prod.mk.inj hh
  have hv := apexCorner_injective n w d ell hell word c hc f P select (a₁ := ⟨b,z,x⟩) (a₂ := ⟨a,y,k⟩) hx
  have hb : b = a := congrArg Sigma.fst hv
  subst a
  have hz : z = y := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp hv).2)
  subst y
  have hk : x = k := Subtype.ext hx
  subst k
  change o = q at ho
  subst q
  rfl

include hb in
lemma paymentRawDart_injective : Function.Injective
    (paymentRawDart n w d ell hell word c hc f P select hs hm hred hrad) := by
  intro p q he
  apply payment_param_injective n w d ell hell word c hc f P select hs hm hred hrad
  have ho : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p =
      paymentBool n w d ell hell word c hc f P select hs hm hred hrad q := by
    obtain ⟨a,ha⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad p
    obtain ⟨b,hb⟩ := payment_raw_index n w d ell hell word c hc f P select hs hb hm hred hrad q
    have hh := congrArg P.index he
    rw [ha,hb] at hh
    have hh' := congrArg (fun t : Top n w × MacroGraph.graph.Dart => t.2.fst) (Sum.inl.inj (Sum.inl.inj hh))
    cases hp : paymentBool n w d ell hell word c hc f P select hs hm hred hrad p <;>
      cases hq : paymentBool n w d ell hell word c hc f P select hs hm hred hrad q <;>
      simp only [hp,hq,Bool.false_eq_true,↓reduceIte] at hh' ⊢
    all_goals cases hh'
  refine Prod.ext ?_ ho
  unfold paymentRawDart at he
  rw [ho] at he
  split_ifs at he
  · exact P.pairing.face.injective he
  · exact (P.pairing.face⁻¹).injective ((P.pairing.face⁻¹).injective he)

lemma allPaymentIndex_card :
    Fintype.card (AllPaymentIndex n w d ell hell word c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natPaymentIndex_card
    (fun b => indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeFaceSide
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

variable (select : P.Face → Bool)
variable (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))

include hm in
lemma frozenFaceSide_exists (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.faceClass y = F.val ∧ ∃ o, P.index y = .inl (.inr ⟨k,o,j⟩) := by
  have ho := P.faceClass_out F.val
  have hk : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inr k) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact F.property.2
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin ((frozenBoundary n w d).size k)),
      P.index F.val.out = .inl (.inr ⟨k,o,i⟩) := by
    cases h : P.index F.val.out with
    | inl s =>
      cases s with
      | inl a => rw [h] at hk; cases hk
      | inr s =>
        rcases s with ⟨k',o,i⟩
        rw [h] at hk
        have hh : k' = k := Sum.inr.inj (Sum.inl.inj hk)
        subst k'
        exact ⟨o,i,rfl⟩
    | inr s => rw [h] at hk; cases hk

  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d ell hell word c hc f P hm hi j
  exact ⟨y,((P.faceClass_eq).mpr hy).symm.trans ho,o,he⟩

def frozenFaceDart (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) : P.Dart :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose
lemma frozenFaceDart_face (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    P.faceClass (frozenFaceDart n w d ell hell word c hc f P select hm k F j) = F.val :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose_spec.1
lemma frozenFaceDart_index (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ o, P.index (frozenFaceDart n w d ell hell word c hc f P select hm k F j) = .inl (.inr ⟨k,o,j⟩) :=
  (frozenFaceSide_exists n w d ell hell word c hc f P select hm k F j).choose_spec.2
lemma frozenFaceDart_selected (k : FrozenCell n w d)
    (F : KindFace n w d ell hell word c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    select (P.faceClass (frozenFaceDart n w d ell hell word c hc f P select hm k F j)) = true := by
  rw [frozenFaceDart_face]
  exact F.property.1

lemma frozenFaceDart_injective (k : FrozenCell n w d) : Function.Injective
    (fun p : KindFace n w d ell hell word c hc f P select (.inr k) × Fin ((frozenBoundary n w d).size k) =>
      frozenFaceDart n w d ell hell word c hc f P select hm k p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    have hf := congrArg P.faceClass h
    simpa only [frozenFaceDart_face] using hf
  · obtain ⟨o,ho⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm k p.1 p.2
    obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d ell hell word c hc f P select hm k q.1 q.2
    have hh := congrArg P.index h
    rw [ho,ho'] at hh
    have he : (o, p.2) = (o', q.2) := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inl.inj hh))).2
    exact congrArg (fun t : Bool × Fin ((frozenBoundary n w d).size k) => t.2) he

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeTopTurns
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

/-- Actual source-face cardinal bound, not an assumed macro polygon. -/
lemma top_face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (.inl (a,e))) :
    3 ≤ Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index y))) = true} := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let R := mappedMacroPolygon n w d ell hell word c hc f P hs hb x a e hx
  let b : Fin R.n ≃ I := (Fintype.equivFin I).symm
  let j (y : I) : MacroGraph.graph.Dart := (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell (letterDart n w ∘ word) (letterWordClosed n w ell word) c hc f P hx y.property).choose_spec
  have hv (i : Fin R.n) : R.vertex i = (j (b i)).fst := rfl
  let : Nonempty I := ⟨⟨x,SameCycle.rfl⟩⟩
  have hn : 0 < R.n := Fintype.card_pos
  have hp := R.points_ge hn
  have hex (p : {p : Fin 7 // p ∈ R.points}) : ∃ i : Fin R.n, R.vertex i = MacroGraph.point p.val := by
    have hmem : MacroGraph.point p.val ∈ R.vertices := (Finset.mem_filter.mp p.property).2
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i,hi⟩
  let choose (p : {p : Fin 7 // p ∈ R.points}) : Fin R.n := (hex p).choose
  have hchoose (p : {p : Fin 7 // p ∈ R.points}) : (j (b (choose p))).fst = MacroGraph.point p.val := by
    exact (hv _).symm.trans (hex p).choose_spec
  let g : {p : Fin 7 // p ∈ R.points} → {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index y))) = true} := fun p =>
    ⟨(b (choose p)).val,(b (choose p)).property,by
      rw [hj]
      change isApex n w (start n w (macroStep n w a (show MacroGraph.Adjacent _ _ from (j (b (choose p))).adj))) = true
      rw [macroStep_start,hchoose]
      rfl⟩
  have hg : Function.Injective g := by
    intro p q he
    have hh := congrArg Subtype.val he
    change (b (choose p)).val = (b (choose q)).val at hh
    have hb : b (choose p) = b (choose q) := Subtype.ext hh
    have hpp : MacroGraph.point p.val = MacroGraph.point q.val :=
      (hchoose p).symm.trans ((congrArg (fun y => (j y).fst) hb).trans (hchoose q))
    exact Subtype.ext (Sum.inl.inj (Sum.inl.inj hpp))
  have hcard := Fintype.card_le_of_injective g hg
  exact hp.trans (by simpa only [Fintype.card_coe] using hcard)

variable (select : P.Face → Bool)
abbrev TopTurnDart := {x : P.Dart // select (P.faceClass x) = true ∧
  isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true ∧
  (target n w d ell hell word c hc f).free ((target n w d ell hell word c hc f).kind (P.index x)) = true}
noncomputable instance : Fintype (TopTurnDart n w d ell hell word c hc f P select) := Fintype.ofFinite _

abbrev FaceApexDart (F : SelectedTopFace n w d ell hell word c hc f P select) :=
  {x : P.Dart // P.faceClass x = F.val ∧ isApex n w (start n w ((target n w d ell hell word c hc f).label (P.index x))) = true}
noncomputable instance (F : SelectedTopFace n w d ell hell word c hc f P select) :
    Fintype (FaceApexDart n w d ell hell word c hc f P select F) := Fintype.ofFinite _

lemma face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (F : SelectedTopFace n w d ell hell word c hc f P select) :
    3 ≤ Fintype.card (FaceApexDart n w d ell hell word c hc f P select F) := by
  obtain ⟨a,ha⟩ := F.property.2
  have hk : (target n w d ell hell word c hc f).kind (P.index F.val.out) = .inl (.inl a) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [P.faceClass_out]; exact ha
  obtain ⟨e,he⟩ : ∃ e, P.index F.val.out = .inl (.inl (a,e)) := by
    cases ht : P.index F.val.out with
    | inl s =>
      cases s with
      | inl s =>
        rw [ht] at hk
        exact ⟨s.2,congrArg Sum.inl (congrArg Sum.inl (Prod.ext (Sum.inl.inj (Sum.inl.inj hk)) rfl))⟩
      | inr s => rw [ht] at hk; cases hk
    | inr s => rw [ht] at hk; cases hk

  have h := top_face_apex_card_ge n w d ell hell word c hc f P hs hb F.val.out a e he
  convert h using 1
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.faceClass_eq,P.faceClass_out]
  exact and_congr eq_comm Iff.rfl

/-- Source `sum d_z >= 3 T` at the actual selected top faces. The following
apex transport identifies these darts with the indexed fan-turn counts. -/
lemma selected_top_turns_ge (hs : P.Simple) (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) ≤
      Fintype.card (TopTurnDart n w d ell hell word c hc f P select) := by
  let I := Σ F : SelectedTopFace n w d ell hell word c hc f P select, FaceApexDart n w d ell hell word c hc f P select F
  let g : I → TopTurnDart n w d ell hell word c hc f P select := fun p => ⟨p.2.val,by
    refine ⟨?_,p.2.property.2,?_⟩
    · rw [p.2.property.1]; exact p.1.property.1
    · have hk : (target n w d ell hell word c hc f).kind (P.index p.2.val) = .inl (.inl (faceOccurrence n w d ell hell word c hc f P select p.1)) := by
        change P.faceKind (P.faceClass p.2.val) = _
        rw [p.2.property.1]; exact faceOccurrence_kind n w d ell hell word c hc f P select p.1
      rw [hk]; rfl⟩
  have hg : Function.Injective g := by
    rintro ⟨F,x⟩ ⟨G,y⟩ h
    have hv : x.val = y.val := congrArg Subtype.val h
    have hf : F = G := Subtype.ext (x.property.1.symm.trans ((congrArg P.faceClass hv).trans y.property.1))
    subst G
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun F _ => face_apex_card_ge n w d ell hell word c hc f P select hs hb F)
  have hh' : 3 * Fintype.card (SelectedTopFace n w d ell hell word c hc f P select) ≤ Fintype.card I := by
    rw [Fintype.card_sigma]
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm] using hh
  exact hh'.trans (Fintype.card_le_of_injective g hg)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end
