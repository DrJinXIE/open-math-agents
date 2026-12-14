-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0191
import OAI.Fused.B0154
import OAI.Fused.B0183
import OAI.Fused.B0141
import OAI.Fused.B0162
import OAI.Fused.B0142

-- SOURCE OAI.Geometry.HyperbolicGroups.ConeCellWalk
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual oriented macro edge in the indexed attaching polygon. -/
def topDart (a : TopPolygon n w) (i : Fin a.2.2.val.length) : MacroGraph.graph.Dart :=
  ⟨(a.2.2.val.getVert i.val,
    a.2.2.val.getVert ((finRotate a.2.2.val.length) i).val),
    (MacroGraph.ofCycle a.2.2.val a.2.2.property).adjacent i⟩

/-- Forget only the choice of simple circuit surrounding a top step.
Frozen fan/decorative cell identities and all their positions are retained. -/
def cellWalkStep : (boundary n w d).Side → WalkStep n w d
  | ⟨.inl a,b,i⟩ => .inr ⟨.inl a,b,i⟩
  | ⟨.inr (.inl a),b,i⟩ => .inl (a.1,if b then topDart n w a i else (topDart n w a i).symm)
  | ⟨.inr (.inr a),b,i⟩ => .inr ⟨.inr a,b,i⟩

lemma cellWalkStep_label (s : (boundary n w d).Side) :
    walkLabel n w d (cellWalkStep n w d s) = (boundary n w d).sideLabel s := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · rfl
  · cases b with
    | false => exact macroStep_reverse n w a.1 _
    | true => rfl
  · rfl

lemma cellWalkStep_kind (s : (boundary n w d).Side) :
    walkKind n w d (cellWalkStep n w d ((boundary n w d).next s)) =
      walkKind n w d (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a) <;> rfl

lemma cellWalkStep_closed (s : (boundary n w d).Side) :
    walkFront n w d (cellWalkStep n w d ((boundary n w d).next s)) =
      walkBack n w d (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start ⟨.inl a,b,i⟩)
  · cases b with
    | false =>
      change Sum.inl (a.1,a.2.2.val.getVert
        ((finRotate a.2.2.val.length) ((finRotate a.2.2.val.length)⁻¹ i)).val) =
          Sum.inl (a.1,a.2.2.val.getVert i.val)
      change Fin a.2.2.val.length at i
      rw [Perm.inv_def,Equiv.apply_symm_apply]
    | true => rfl
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start ⟨.inr a,b,i⟩)

lemma cellWalkStep_frozen_next (s : (boundary n w d).Side)
    (h : walkFree n w d (walkKind n w d (cellWalkStep n w d s)) = false) :
    cellWalkStep n w d ((boundary n w d).next s) =
      (Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next)
        (cellWalkStep n w d s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a)
  · rfl
  · cases h
  · rfl

lemma cellWalkStep_frozen_inj {s t : (boundary n w d).Side}
    (h : walkFree n w d (walkKind n w d (cellWalkStep n w d s)) = false)
    (he : cellWalkStep n w d s = cellWalkStep n w d t) : s = t := by
  rcases s with ⟨a,b,i⟩
  rcases t with ⟨a',b',i'⟩
  rcases a with a | (a | a)
  · rcases a' with a' | (a' | a')
    · have hh := Sum.inr.inj he
      have ha : a = a' := Sum.inl.inj (Sigma.mk.inj hh).1
      subst a'
      have hi := eq_of_heq (Sigma.mk.inj hh).2
      cases hi
      rfl
    · cases he
    · have hh := (Sigma.mk.inj (Sum.inr.inj he)).1
      cases hh
  · cases h
  · rcases a' with a' | (a' | a')
    · have hh := (Sigma.mk.inj (Sum.inr.inj he)).1
      cases hh
    · cases he
    · have hh := Sum.inr.inj he
      have ha : a = a' := Sum.inr.inj (Sigma.mk.inj hh).1
      subst a'
      have hi := eq_of_heq (Sigma.mk.inj hh).2
      cases hi
      rfl

variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (weight : Cell n w d → A)
universe u
variable (P : CellPicture.{u} (target n w d weight))

/-- Raw mixed pictures are now produced from actual indexed cellular pictures;
no simple/reduced/fan-link condition is assumed at this bridge. -/
def cellToWalk : WalkPicture.{u} (walkTarget n w d c hc f) where
  Dart := P.Dart
  pairing := P.pairing
  index := cellWalkStep n w d ∘ P.index
  closed := by
    intro x
    change walkFront n w d (cellWalkStep n w d (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact cellWalkStep_closed n w d _
  kind := by
    intro x
    change walkKind n w d (cellWalkStep n w d (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact cellWalkStep_kind n w d _
  paired := by
    intro x
    change walkLabel n w d (cellWalkStep n w d (P.index (P.pairing.edge x))) =
      rev n w (walkLabel n w d (cellWalkStep n w d (P.index x)))
    rw [cellWalkStep_label,cellWalkStep_label]
    exact P.respects.2 x
  genusZero := P.genusZero

lemma cellToWalk_frozen : (cellToWalk n w d c hc f weight P).FrozenMapped
    (walkFrozenTarget n w d c hc f) := by
  constructor
  · intro x
    change cellWalkStep n w d (P.index (P.pairing.face x.val)) = _
    exact (congrArg (cellWalkStep n w d) (P.mapped.commute x.val)).trans
      (cellWalkStep_frozen_next n w d _ x.property)
  · intro x y hxy he
    apply Subtype.ext
    apply P.mapped.injective
    · exact semiconj_perm_sameCycle (j := fun x : (cellToWalk n w d c hc f weight P).FrozenDart => (x.val : P.Dart))
        (t := P.pairing.face) (fun _ => rfl) hxy
    · exact cellWalkStep_frozen_inj n w d x.property he

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeExteriorWalk
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

abbrev OutsideCellSide := ((boundary n w d).withOutside ell hell word closed).Side
abbrev exteriorWalkTarget := (walkTarget n w d c hc f).withExterior ell hell word closed
abbrev exteriorWalkFrozen := (walkTarget n w d c hc f).exteriorFrozen ell hell word closed
  (walkFrozenTarget n w d c hc f)

def exteriorCellStep : OutsideCellSide n w d ell hell word closed →
    (WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed)
  | ⟨.inl a,b,i⟩ => .inl (cellWalkStep n w d ⟨a,b,i⟩)
  | ⟨.inr a,b,i⟩ => .inr ⟨a,b,i⟩

lemma exteriorCellStep_label (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).label
      (exteriorCellStep n w d ell hell word closed c hc f s) =
      ((boundary n w d).withOutside ell hell word closed).sideLabel s := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact cellWalkStep_label n w d ⟨a,b,i⟩
  · rfl

lemma exteriorCellStep_kind (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f
        (((boundary n w d).withOutside ell hell word closed).next s)) =
    (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_kind n w d ⟨a,b,i⟩)
  · rfl

lemma exteriorCellStep_closed (s : OutsideCellSide n w d ell hell word closed) :
    (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (exteriorCellStep n w d ell hell word closed c hc f
        (((boundary n w d).withOutside ell hell word closed).next s)) =
    (exteriorWalkTarget n w d ell hell word closed c hc f).back
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_closed n w d ⟨a,b,i⟩)
  · exact congrArg Sum.inr
      (((walkTarget n w d c hc f).exteriorBoundary ell hell word closed).next_start ⟨a,b,i⟩)

lemma exteriorCellStep_frozen_next (s : OutsideCellSide n w d ell hell word closed)
    (h : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind
        (exteriorCellStep n w d ell hell word closed c hc f s)) = false) :
    exteriorCellStep n w d ell hell word closed c hc f
      (((boundary n w d).withOutside ell hell word closed).next s) =
    (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (exteriorCellStep n w d ell hell word closed c hc f s) := by
  rcases s with ⟨a,b,i⟩
  rcases a with a | a
  · exact congrArg Sum.inl (cellWalkStep_frozen_next n w d ⟨a,b,i⟩ h)
  · rfl

lemma exteriorCellStep_frozen_inj {s t : OutsideCellSide n w d ell hell word closed}
    (h : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind
        (exteriorCellStep n w d ell hell word closed c hc f s)) = false)
    (he : exteriorCellStep n w d ell hell word closed c hc f s =
      exteriorCellStep n w d ell hell word closed c hc f t) : s = t := by
  rcases s with ⟨a,b,i⟩
  rcases t with ⟨a',b',i'⟩
  rcases a with a | a <;> rcases a' with a' | a'
  · have hh := cellWalkStep_frozen_inj n w d h (Sum.inl.inj he)
    have ha := (Sigma.mk.inj hh).1
    subst a'
    have hi := eq_of_heq (Sigma.mk.inj hh).2
    cases hi
    rfl
  · cases he
  · cases he
  · have hh := Sum.inr.inj he
    have ha := (Sigma.mk.inj hh).1
    subst a'
    have hi := eq_of_heq (Sigma.mk.inj hh).2
    cases hi
    rfl

variable (weight : Cell n w d → A)
abbrev exteriorCellTarget := (boundary n w d).outsideTarget ell hell word closed weight
  (isApex n w) (radial n w)
universe u
variable (P : CellPicture.{u} (exteriorCellTarget n w d ell hell word closed weight))

/-- Transfer keeps the raw diagram and arbitrary outside word literally,
while opening top polygon steps to the checked cone surgeries. -/
def exteriorCellToWalk : WalkPicture.{u} (exteriorWalkTarget n w d ell hell word closed c hc f) where
  Dart := P.Dart
  pairing := P.pairing
  index := exteriorCellStep n w d ell hell word closed c hc f ∘ P.index
  closed := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact exteriorCellStep_closed n w d ell hell word closed c hc f _
  kind := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).kind
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.face x))) = _
    rw [P.mapped.commute]
    exact exteriorCellStep_kind n w d ell hell word closed c hc f _
  paired := by
    intro x
    change (exteriorWalkTarget n w d ell hell word closed c hc f).label
      (exteriorCellStep n w d ell hell word closed c hc f (P.index (P.pairing.edge x))) =
      rev n w ((exteriorWalkTarget n w d ell hell word closed c hc f).label
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)))
    rw [exteriorCellStep_label,exteriorCellStep_label]
    exact P.respects.2 x
  genusZero := P.genusZero

lemma exteriorCellToWalk_frozen :
    (exteriorCellToWalk n w d ell hell word closed c hc f weight P).FrozenMapped
      (exteriorWalkFrozen n w d ell hell word closed c hc f) := by
  constructor
  · intro x
    exact (congrArg (exteriorCellStep n w d ell hell word closed c hc f)
      (P.mapped.commute x.val)).trans
      (exteriorCellStep_frozen_next n w d ell hell word closed c hc f _ x.property)
  · intro x y hxy he
    apply Subtype.ext
    apply P.mapped.injective
    · exact semiconj_perm_sameCycle
        (j := fun x : (exteriorCellToWalk n w d ell hell word closed c hc f weight P).FrozenDart => (x.val : P.Dart))
        (t := P.pairing.face) (fun _ => rfl) hxy
    · exact exteriorCellStep_frozen_inj n w d ell hell word closed c hc f x.property he

lemma exteriorCellToWalk_tag (xs : List P.Dart)
    (hp : ∀ x, (boundary n w d).outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∀ x s, (exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x = .inr s →
      s.2.1 = true := by
  intro x s he
  have hx := hp x
  cases hxi : P.index x with
  | mk a bi =>
    rcases bi with ⟨b,i⟩
    cases a with
    | inl a =>
      change exteriorCellStep n w d ell hell word closed c hc f (P.index x) = _ at he
      rw [hxi] at he
      cases he
    | inr a =>
      change exteriorCellStep n w d ell hell word closed c hc f (P.index x) = _ at he
      rw [hxi] at he
      have hs : (⟨a,b,i⟩ : (walkTarget n w d c hc f).ExteriorSide ell hell word closed) = s := Sum.inr.inj he
      rw [← hs]
      rw [hxi] at hx
      change some b = _ at hx
      split_ifs at hx with hm
      · exact Option.some.inj hx

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeDiskNormal
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

lemma exteriorCellToWalk_exterior_iff
    (weight : Cell n w d → A)
    (P : CellPicture (exteriorCellTarget n w d ell hell word closed weight))
    (xs : List P.Dart)
    (hp : ∀ x, (boundary n w d).outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed
      ((exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x) ↔ x ∈ xs := by
  intro x
  have ht : (walkTarget n w d c hc f).isExterior ell hell word closed
      ((exteriorCellToWalk n w d ell hell word closed c hc f weight P).index x) ↔
      (boundary n w d).outsideTag ell hell word closed (P.index x) ≠ none := by
    rcases hxi : P.index x with ⟨a,b,i⟩
    cases a with
    | inl a =>
      change (walkTarget n w d c hc f).isExterior ell hell word closed
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)) ↔ _
      rw [hxi]
      simp only [exteriorCellStep,WalkCellTarget.isExterior,Sum.elim_inl,
        PolygonTarget.Boundary.outsideTag,ne_eq,not_true_eq_false]
    | inr a =>
      change (walkTarget n w d c hc f).isExterior ell hell word closed
        (exteriorCellStep n w d ell hell word closed c hc f (P.index x)) ↔ _
      rw [hxi]
      simp only [exteriorCellStep,WalkCellTarget.isExterior,Sum.elim_inr,
        PolygonTarget.Boundary.outsideTag,ne_eq,Option.some_ne_none,not_false_eq_true]
  refine ht.trans ⟨?_, ?_⟩
  · intro h
    by_contra hnot
    exact h ((hp x).trans (ite_eq_right hnot))
  · intro h he
    exact (Option.some_ne_none true) (((hp x).trans (ite_eq_left h)).symm.trans he)

/-- Disk producer for the finite polygonal cone target:
a nonempty closed literal nullword has a genus-zero mixed picture in the
full normal form, with all outside positions and labels preserved. No
existence of a disk diagram, normal form, or boundary matching is assumed. -/
theorem nullWord_normal_picture
    (h : PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))
      (xs : List Q.Dart),
      Q.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      IsBoundary Q.pairing.face xs ∧
      xs.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ Q.index) = List.ofFn word ∧
      (∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed (Q.index x) ↔ x ∈ xs) ∧
      (∀ x s, Q.index x = .inr s → s.2.1 = true) := by
  let wt : Cell n w d → A := fun _ => 0
  obtain ⟨P,xs,hb,hl,ht⟩ := (boundary n w d).nullWord_picture ell hell word closed wt
    (isApex n w) (radial n w) rfl h
  let P' := exteriorCellToWalk n w d ell hell word closed c hc f wt P
  have hm := exteriorCellToWalk_frozen n w d ell hell word closed c hc f wt P
  have hp := exteriorCellToWalk_tag n w d ell hell word closed c hc f wt P xs ht
  have hk := exteriorCellToWalk_exterior_iff n w d ell hell word closed c hc f wt P xs ht
  obtain ⟨Q,⟨hr⟩,hqm,hqs,hqb,hqr,hqa,hchain⟩ :=
    (walkTarget n w d c hc f).normalize_exterior ell hell word closed
      (walkFrozenTarget n w d c hc f) P' hm hp (isApex n w) (radial n w)
  obtain ⟨ys,hy,he,hword,hkeep⟩ := hr.boundary
    ((walkTarget n w d c hc f).exterior_frozen ell hell word closed) xs hb hk
  refine ⟨Q,ys,hqm,hqs,hqb,hqr,hqa,hy,?_,hkeep,?_⟩
  · rw [hword]
    have hv : (exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P'.index =
        (exteriorCellTarget n w d ell hell word closed wt).edge ∘ P.index := by
      funext x
      exact exteriorCellStep_label n w d ell hell word closed c hc f _
    rw [hv]
    exact hl
  · intro x s hx
    apply hp (hr.map x) s
    rw [← hr.index]
    exact hx

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkFanCorner
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma walk_start_link_constant {x y : P.Dart} (h : P.pairing.vertex.SameCycle x y) :
    start n w (walkLabel n w d (P.index x)) = start n w (walkLabel n w d (P.index y)) := by
  exact (sameCycle_le_of_apply
    (s := Setoid.ker (fun x => start n w (walkLabel n w d (P.index x))))
    (fun x => (P.respects.1 x).symm)) h

lemma walk_index_edge_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (hy : walkFree n w d (walkKind n w d (P.index (P.pairing.vertex x))) = false) :
    P.index (P.pairing.edge x) =
      (walkFrozenTarget n w d c hc f).next⁻¹ (P.index (P.pairing.vertex x)) := by
  have he : walkFree n w d (walkKind n w d (P.index (P.pairing.edge x))) = false := by
    have hk := P.kind (P.pairing.edge x)
    change walkKind n w d (P.index (P.pairing.vertex x)) =
      walkKind n w d (P.index (P.pairing.edge x)) at hk
    rw [← hk]; exact hy
  apply (walkFrozenTarget n w d c hc f).next.injective
  simp only [Perm.inv_def,apply_symm_apply]
  exact (hm.commute ⟨P.pairing.edge x,he⟩).symm

variable {c hc f}
def frozenCorner (g : FanTriangle n w) (o : Bool) : WalkStep n w d :=
  .inr ⟨.inl g,o,if o then (0 : Fin 3) else (2 : Fin 3)⟩

lemma frozenCorner_label (g : FanTriangle n w) (o : Bool) :
    walkLabel n w d (frozenCorner n w d g o) = cornerOut n w g o := by
  cases o <;> rfl

lemma frozenCorner_previous (g : FanTriangle n w) (o : Bool) :
    rev n w (walkLabel n w d ((walkFrozenTarget n w d c hc f).next⁻¹
      (frozenCorner n w d g o))) = cornerIn n w g o := by
  cases o <;> rfl

lemma frozenCorner_reverse (g : FanTriangle n w) (o : Bool) :
    (walkFrozenTarget n w d c hc f).next⁻¹ (frozenCorner n w d g (!o)) =
      walkOpposite n w d (frozenCorner n w d g o) := by
  cases o <;> rfl

variable (c hc f)
lemma walk_corner_ports (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex x) = frozenCorner n w d h p) :
    cornerOut n w g o = cornerIn n w h p := by
  have he : walkLabel n w d (P.index (P.pairing.edge x)) =
      rev n w (walkLabel n w d (P.index x)) := P.respects.2 x
  rw [walk_index_edge_previous n w d c hc f P hm x (by rw [hy]; rfl),hy,hx,
    frozenCorner_label] at he
  have hh := congrArg (rev n w) he
  rw [frozenCorner_previous,rev_rev] at hh
  exact hh.symm

lemma walk_corner_no_two_step (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) {x : P.Dart}
    {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex x) = frozenCorner n w d h p) :
    P.pairing.vertex (P.pairing.vertex x) ≠ x := by
  intro hh
  have hxy := walk_corner_ports n w d c hc f P hm hx hy
  have hyx := walk_corner_ports n w d c hc f P hm hy (by rw [hh]; exact hx)
  obtain ⟨rfl,rfl⟩ := reverse_corner_unique n w hxy hyx.symm
  apply hred x
  change P.index (P.pairing.edge x) = walkOpposite n w d (P.index x)
  rw [walk_index_edge_previous n w d c hc f P hm x (by rw [hy]; rfl),hy,hx,
    frozenCorner_reverse]

lemma walk_fan_corner {x : P.Dart} {g : FanTriangle n w} {o : Bool} {i : Fin 3}
    (hx : P.index x = .inr ⟨.inl g,o,i⟩)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    P.index x = frozenCorner n w d g o := by
  rw [hx]
  have hh := apex_side_corner n w d g o i (by rw [hx] at ha; exact ha)
  cases o <;> fin_cases i <;> first | rfl | cases hh

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkFanIncoming
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma walk_vertex_inverse (x : P.Dart) :
    P.pairing.vertex⁻¹ x = P.pairing.edge (P.pairing.face⁻¹ x) := by
  apply P.pairing.vertex.injective
  rw [Perm.inv_def,apply_symm_apply]
  change x = P.pairing.face (P.pairing.edge (P.pairing.edge (P.pairing.face⁻¹ x)))
  rw [P.pairing.edge_edge,Perm.inv_def,apply_symm_apply]

lemma walk_index_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (hx : walkFree n w d (walkKind n w d (P.index x)) = false) :
    P.index (P.pairing.face⁻¹ x) = (walkFrozenTarget n w d c hc f).next⁻¹ (P.index x) := by
  have he : walkFree n w d (walkKind n w d (P.index (P.pairing.face⁻¹ x))) = false := by
    have hk := P.kind (P.pairing.face⁻¹ x)
    rw [Perm.inv_def,apply_symm_apply] at hk
    change walkKind n w d (P.index x) = walkKind n w d (P.index (P.pairing.face⁻¹ x)) at hk
    rw [← hk]; exact hx
  apply (walkFrozenTarget n w d c hc f).next.injective
  have hh := (hm.commute ⟨P.pairing.face⁻¹ x,he⟩).symm
  change (walkFrozenTarget n w d c hc f).next (P.index (P.pairing.face⁻¹ x)) =
    P.index (P.pairing.face (P.pairing.face⁻¹ x)) at hh
  simpa only [Perm.inv_def,apply_symm_apply] using hh

lemma walk_corner_incoming (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = frozenCorner n w d g o) :
    walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) = cornerIn n w g o := by
  rw [walk_vertex_inverse]
  have hh := P.paired (P.pairing.face⁻¹ x)
  change walkLabel n w d (P.index (P.pairing.edge (P.pairing.face⁻¹ x))) =
    rev n w (walkLabel n w d (P.index (P.pairing.face⁻¹ x))) at hh
  rw [hh,walk_index_previous n w d c hc f P hm x (by rw [hx]; rfl),hx,
    frozenCorner_previous]

lemma walk_triangle_bipartite (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = frozenCorner n w d g o) :
    dartPart n w (walkLabel n w d (P.index x)) ≠
      dartPart n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x))) := by
  rw [walk_corner_incoming n w d c hc f P hm hx,hx,frozenCorner_label]
  exact corner_bipartite n w g o

lemma walk_triangle_inverse_no_two (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) {x : P.Dart} {g h : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index (P.pairing.vertex⁻¹ x) = frozenCorner n w d h p) :
    P.pairing.vertex⁻¹ (P.pairing.vertex⁻¹ x) ≠ x := by
  intro he
  have hn := walk_corner_no_two_step n w d c hc f P hm hred hy
    (by rw [Perm.inv_def,apply_symm_apply]; exact hx)
  rw [Perm.inv_def,apply_symm_apply] at hn
  have hh := congrArg P.pairing.vertex he
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact hn hh.symm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkFanCapacity
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma frozenCorner_start (g : FanTriangle n w) (o : Bool) :
    start n w (walkLabel n w d (frozenCorner n w d g o)) = .inr g.1 := by
  rw [frozenCorner_label]
  cases o <;> rfl

/-- The same indexed fan field occurs at most once at one normalized apex
instance, INCLUDING opposite triangle orientations. Opposite orientations
would force a canceling two-step vertex link. -/
lemma fan_field_once (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))
    {x y : P.Dart} {g : FanTriangle n w} {o p : Bool}
    (hx : P.index x = frozenCorner n w d g o)
    (hy : P.index y = frozenCorner n w d g p)
    (hxy : P.pairing.vertex.SameCycle x y) : x = y := by
  have hax : isApex n w (start n w (walkLabel n w d (P.index x))) = true := by
    rw [hx,frozenCorner_start]; rfl
  by_cases hop : o = p
  · apply hrad x y hax hxy
    change walkLabel n w d (P.index x) = walkLabel n w d (P.index y)
    rw [hx,hy,hop]
  · have hprev : ∀ z : P.Dart, P.pairing.vertex.SameCycle (P.pairing.vertex⁻¹ z) z :=
      fun z => sameCycle_inv.mp (SameCycle.rfl (x := z)).apply_left
    have hp : p = !o := by cases o <;> cases p <;> simp_all
    have h1 : P.pairing.vertex⁻¹ x = y := by
      refine hrad _ _ ?_ ((hprev x).trans hxy) ?_
      · change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)))) = true
        rw [walk_start_link_constant n w d c hc f P (hprev x)]
        exact hax
      · change walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) = walkLabel n w d (P.index y)
        rw [walk_corner_incoming n w d c hc f P hm hx,hy,frozenCorner_label,hp]
        cases o <;> rfl
    have h2 : P.pairing.vertex⁻¹ y = x := by
      refine hrad _ _ ?_ ((hprev y).trans hxy.symm) ?_
      · change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ y)))) = true
        rw [walk_start_link_constant n w d c hc f P ((hprev y).trans hxy.symm)]
        exact hax
      · change walkLabel n w d (P.index (P.pairing.vertex⁻¹ y)) = walkLabel n w d (P.index x)
        rw [walk_corner_incoming n w d c hc f P hm hy,hx,frozenCorner_label,hp]
        cases o <;> rfl
    exact False.elim (walk_triangle_inverse_no_two n w d c hc f P hm hred hx
      (by rw [h1]; exact hy) (by rw [h1,h2]))

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkRawPosition
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def isLetter (l : Dart n w) : Bool := match l.1 with | .inl _ => true | .inr _ => false

/-- Indexed positions, NOT generator labels. Two fields carrying an equal
numerical letter remain distinct positions. -/
abbrev RawPosition := Top n w ⊕ (FanTriangle n w ⊕ ((Square n w × Fin 4) ⊕ (Six n d × Fin 6)))

def rawPosition : WalkStep n w d → RawPosition n w d
  | .inl s => .inl s.1
  | .inr ⟨.inl g,_,_⟩ => .inr (.inl g)
  | .inr ⟨.inr (.inl s),_,i⟩ => .inr (.inr (.inl (s,i)))
  | .inr ⟨.inr (.inr s),_,i⟩ => .inr (.inr (.inr (s,i)))

def looseMacro : MacroGraph.graph.Dart :=
  ⟨(MacroGraph.exceptional,MacroGraph.line 4),rfl⟩

def rawRepresentative : RawPosition n w d → WalkStep n w d
  | .inl a => .inl (a,looseMacro)
  | .inr (.inl g) => .inr ⟨.inl g,true,(1 : Fin 3)⟩
  | .inr (.inr (.inl p)) => .inr ⟨.inr (.inl p.1),true,p.2⟩
  | .inr (.inr (.inr p)) => .inr ⟨.inr (.inr p.1),true,p.2⟩

lemma macro_letter_cases (a : Top n w) (e : MacroGraph.graph.Dart)
    (hr : isLetter n w (macroStep n w a e.adj) = true) :
    e = looseMacro ∨ e = looseMacro.symm := by
  rcases e with ⟨⟨u,v⟩,h⟩
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · cases h
  · cases hr
  · have hi : i = 3 := h
    subst i
    cases hr
  · cases hr
  · cases h
  · have hl : l = 4 := h
    subst l
    exact Or.inr rfl
  · have hj : j = 3 := h
    subst j
    cases hr
  · have hm : m = 4 := h
    subst m
    exact Or.inl rfl
  · cases h

lemma fan_letter_index (g : FanTriangle n w) (o : Bool) (i : Fin 3)
    (hr : isLetter n w (walkLabel n w d (.inr ⟨.inl g,o,i⟩)) = true) : i = 1 := by
  cases o <;> fin_cases i
  · cases hr
  · rfl
  · cases hr
  · cases hr
  · rfl
  · cases hr

lemma walkOpposite_twice (s : WalkStep n w d) :
    walkOpposite n w d (walkOpposite n w d s) = s := by
  rcases s with s | ⟨c,o,i⟩
  · rfl
  · cases o <;> rfl

lemma raw_step_cases (s : WalkStep n w d) (hr : isLetter n w (walkLabel n w d s) = true) :
    s = rawRepresentative n w d (rawPosition n w d s) ∨
      s = walkOpposite n w d (rawRepresentative n w d (rawPosition n w d s)) := by
  rcases s with ⟨a,e⟩ | ⟨g,o,i⟩
  · rcases macro_letter_cases n w a e hr with he | he
    · subst e; exact Or.inl rfl
    · subst e; exact Or.inr rfl
  · rcases g with g | (q | q)
    · have hi := fan_letter_index n w d g o i hr
      subst i
      cases o
      · exact Or.inr rfl
      · exact Or.inl rfl
    · cases o
      · exact Or.inr rfl
      · exact Or.inl rfl
    · cases o
      · exact Or.inr rfl
      · exact Or.inl rfl

lemma rev_ne (l : Dart n w) : rev n w l ≠ l := by
  intro h
  have hh := congrArg Prod.snd h
  cases hc : l.2 <;> simp [rev,hc] at hh

/-- Reversed label sides at the SAME indexed position are literally opposite
indexed steps. This excludes indexed loops in the coincidence-contact graph. -/
lemma raw_position_reverse {s t : WalkStep n w d}
    (hs : isLetter n w (walkLabel n w d s) = true)
    (ht : isLetter n w (walkLabel n w d t) = true)
    (hp : rawPosition n w d s = rawPosition n w d t)
    (he : walkLabel n w d t = rev n w (walkLabel n w d s)) :
    t = walkOpposite n w d s := by
  have hc := raw_step_cases n w d s hs
  have hd := raw_step_cases n w d t ht
  rw [← hp] at hd
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · rw [hc,hd] at he
    exact False.elim (rev_ne n w _ he.symm)
  · rw [hc,hd]
  · rw [hc,hd,walkOpposite_twice]
  · rw [hc,hd] at he
    exact False.elim (rev_ne n w _ he.symm)

universe u
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma contact_different (hred : P.FullyReduced) (x : P.Dart)
    (hx : isLetter n w (walkLabel n w d (P.index x)) = true) :
    rawPosition n w d (P.index x) ≠ rawPosition n w d (P.index (P.pairing.edge x)) := by
  intro hp
  have he : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  apply hred x
  apply raw_position_reverse n w d hx _ hp he
  rw [he]
  exact hx

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkFacePosition
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.WalkPicture
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma free_sameface_not_opposite (hs : P.Simple) (hb : P.NoBigon)
    {x y : P.Dart} (hx : T.free (T.kind (P.index x)) = true)
    (hxy : P.pairing.face.SameCycle x y) : P.index y ≠ T.opposite (P.index x) := by
  intro hop
  have hy : T.free (T.kind (P.index y)) = true := by rw [hop,T.opposite_kind]; exact hx
  have h1 : P.pairing.face x = y := by
    apply P.simple_front hs (P.free_face hx) hxy.apply_left
    rw [hop,T.opposite_front]
    exact P.closed x
  have h2 : P.pairing.face y = x := by
    apply P.simple_front hs (P.free_face hy) hxy.symm.apply_left
    calc
      _ = T.back (P.index y) := P.closed y
      _ = _ := by rw [hop,T.opposite_back]
  exact hb x hx (by rw [h1,h2])

lemma frozen_sameface_not_opposite (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hx : T.free (T.kind (P.index x)) = false)
    (hxy : P.pairing.face.SameCycle x y) : P.index y ≠ T.opposite (P.index x) := by
  intro hop
  let x' : P.FrozenDart := ⟨x,hx⟩
  let y' : P.FrozenDart := ⟨y,P.opposite_frozen hx hop⟩
  have hh : P.frozenFace.SameCycle x' y' := hxy.subtypePerm
  have ht := semiconj_perm_sameCycle hm.commute hh
  change B.next.SameCycle (P.index x) (P.index y) at ht
  rw [hop,← B.reverse_eq] at ht
  exact B.opposite_cycle _ ht

lemma normalized_index_inj (hs : P.Simple) (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y)
    (he : P.index x = P.index y) : x = y := by
  cases hf : T.free (T.kind (P.index x)) with
  | true => exact P.simple_front hs hf hxy (congrArg T.front he)
  | false =>
    let x' : P.FrozenDart := ⟨x,hf⟩
    let y' : P.FrozenDart := ⟨y,by rw [← he]; exact hf⟩
    have hh : P.frozenFace.SameCycle x' y' := hxy.subtypePerm
    have h := hm.injective hh (show P.index x = P.index y from he)
    exact congrArg Subtype.val h

lemma normalized_sameface_not_opposite (hs : P.Simple) (hb : P.NoBigon)
    (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y) :
    P.index y ≠ T.opposite (P.index x) := by
  cases hf : T.free (T.kind (P.index x)) with
  | true => exact P.free_sameface_not_opposite hs hb hf hxy
  | false => exact P.frozen_sameface_not_opposite B hm hf hxy
end HyperbolicObstruction.PictureSwitch.WalkPicture

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

/-- Every individual source face uses each indexed letter position at most
once. For a top this uses simplicity AND absence of two-step polygons. -/
lemma raw_position_once_per_face (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x y : P.Dart} (hxy : P.pairing.face.SameCycle x y)
    (hx : isLetter n w (walkLabel n w d (P.index x)) = true)
    (hy : isLetter n w (walkLabel n w d (P.index y)) = true)
    (hp : rawPosition n w d (P.index x) = rawPosition n w d (P.index y)) : x = y := by
  have hcx := raw_step_cases n w d (P.index x) hx
  have hcy := raw_step_cases n w d (P.index y) hy
  rw [← hp] at hcy
  rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy
  · exact P.normalized_index_inj hs _ hm hxy (hcx.trans hcy.symm)
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy (by
      change P.index y = walkOpposite n w d (P.index x)
      rw [hcx,hcy]))
  · exact False.elim (P.normalized_sameface_not_opposite hs hb _ hm hxy.symm (by
      change P.index x = walkOpposite n w d (P.index y)
      rw [hcx,hcy]))
  · exact P.normalized_index_inj hs _ hm hxy (hcx.trans hcy.symm)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeMappedWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma walkKind_cycle {x y : P.Dart} (h : P.pairing.face.SameCycle x y) :
    walkKind n w d (P.index x) = walkKind n w d (P.index y) := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm (WalkKind n w d))) P.kind h)

lemma same_top_face {x y : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (a,e)) (h : P.pairing.face.SameCycle x y) :
    ∃ e', P.index y = .inl (a,e') := by
  have hk := walkKind_cycle n w d c hc f P h
  rw [hx] at hk
  cases hy : P.index y with
  | inl s =>
    rw [hy] at hk
    have hs : a = s.1 := Sum.inl.inj hk
    exact ⟨s.2,by rw [hs]⟩
  | inr s => rw [hy] at hk; cases hk

/-- The actual simple macro polygon carried by one free source face. Its
vertices are the original TEMPLATE vertices in their original cyclic order,
not the possibly identified letter-bouquet vertices. This supplies the finite
macro-cycle perimeter/three-fan bounds from the produced normal picture. -/
noncomputable def mappedMacroPolygon (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (a,e)) :
    MacroGraph.Polygon := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (same_top_face n w d c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (a,j y) :=
    (same_top_face n w d c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  let b : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hfree (y : I) : (walkTarget n w d c hc f).free
      ((walkTarget n w d c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  have hclose (y : I) : (j (q y)).fst = (j y).snd := by
    have h := P.closed y.val
    change walkFront n w d (P.index (q y).val) = walkBack n w d (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj h)
  exact {
    n := Fintype.card I
    vertex := fun i => (j (b i)).fst
    next := b.trans (q.trans b.symm)
    injective := by
      intro i k hik
      apply b.injective
      apply Subtype.ext
      apply P.simple_front hs (hfree (b i)) ((b i).property.symm.trans (b k).property)
      change walkFront n w d (P.index (b i).val) = walkFront n w d (P.index (b k).val)
      rw [hj,hj]
      exact congrArg Sum.inl (Prod.ext rfl hik)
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

lemma mappedMacroPolygon_size (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (a,e)) :
    (mappedMacroPolygon n w d c hc f P hs hb x a e hx).n =
      Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} := rfl

/-- Source normal-form output now has all the actual macro cardinal bounds;
no `Polygon` or perimeter field is assumed of the raw picture. -/
theorem normalizedMacroRows : ∃ Q : WalkPicture.{u} (walkTarget n w d c hc f),
    Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.NoBigon ∧ Q.Reduced ∧
      Q.RadialInjective (isApex n w) ∧ Q.chain = P.chain ∧
      ∀ (hs : Q.Simple) (hb : Q.NoBigon) (x : Q.Dart) (a : Top n w)
        (e : MacroGraph.graph.Dart) (hx : Q.index x = .inl (a,e)),
        Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y} ≤ 15 ∧
          3 ≤ (mappedMacroPolygon n w d c hc f Q hs hb x a e hx).points.card := by
  obtain ⟨Q,hr,hs,hb,hred,hrad,hchain⟩ := P.normalize_radial (isApex n w)
    (fun s => radial n w (walkLabel n w d s))
  refine ⟨Q,hr,hs,hb,hred,hrad,hchain,?_⟩
  intro hs hb x a e hx
  let B := mappedMacroPolygon n w d c hc f Q hs hb x a e hx
  constructor
  · exact B.perimeter_le
  · apply B.points_ge
    change 0 < Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y}
    exact Fintype.card_pos_iff.mpr ⟨⟨x,SameCycle.rfl⟩⟩

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeFullNormal
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

/-- Full actual mixed-cell normal form, with literal complete frozen face
maps as the only raw indexing condition. Every finite genus-zero input is
normalized by the checked surgeries, without assuming any fan link data,
contact bound, or filling estimate. -/
theorem normalizedPicture (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) :
    ∃ Q : WalkPicture.{u} (walkTarget n w d c hc f),
      Nonempty (P.Survives Q) ∧ Q.FrozenMapped (walkFrozenTarget n w d c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      Q.chain = P.chain ∧
      ∀ (hs : Q.Simple) (hb : Q.NoBigon) (x : Q.Dart) (a : Top n w)
        (e : MacroGraph.graph.Dart) (hx : Q.index x = .inl (a,e)),
        Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y} ≤ 15 ∧
          3 ≤ (mappedMacroPolygon n w d c hc f Q hs hb x a e hx).points.card := by
  obtain ⟨Q,hr,hm,hs,hb,hred,hrad,hchain⟩ := P.normalize_full
    (walkFrozenTarget n w d c hc f) hm (isApex n w)
    (fun s => radial n w (walkLabel n w d s))
  refine ⟨Q,hr,hm,hs,hb,hred,hrad,hchain,?_⟩
  intro hs hb x a e hx
  let B := mappedMacroPolygon n w d c hc f Q hs hb x a e hx
  constructor
  · exact B.perimeter_le
  · apply B.points_ge
    change 0 < Fintype.card {y : Q.Dart // Q.pairing.face.SameCycle x y}
    exact Fintype.card_pos_iff.mpr ⟨⟨x,SameCycle.rfl⟩⟩
end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroExceptional
section
namespace OAI

noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

def exceptionalMacro : MacroGraph.graph.Dart :=
  ⟨(MacroGraph.point 3,MacroGraph.exceptional),rfl⟩

lemma macro_exceptional_port (a : Top n w) (e : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true)
    (hp : dartPart n w (macroStep n w a e.adj) = false) : e = exceptionalMacro := by
  have ha := (congrArg (isApex n w) (macroStep_start n w a e.adj)).symm.trans ha
  rcases e with ⟨⟨u,v⟩,h⟩
  rcases u with ((i|l)|⟨⟩)
  · rcases v with ((j|m)|⟨⟩)
    · cases h
    · cases hp
    · have hi : i = 3 := h
      subst i
      rfl
  · cases ha
  · cases ha

lemma exceptional_successor (e : MacroGraph.graph.Dart) (hf : e.fst = MacroGraph.exceptional)
    (hn : e ≠ exceptionalMacro.symm) : e = looseMacro := by
  rcases e with ⟨⟨u,v⟩,h⟩
  change u = MacroGraph.exceptional at hf
  subst u
  rcases v with ((i|l)|⟨⟩)
  · have hi : i = 3 := h
    subst i
    exact False.elim (hn rfl)
  · have hl : l = 4 := h
    subst l
    rfl
  · cases h

lemma exceptional_predecessor (e : MacroGraph.graph.Dart) (hf : e.snd = MacroGraph.exceptional)
    (hn : e ≠ exceptionalMacro) : e = looseMacro.symm := by
  have hh := exceptional_successor e.symm hf (fun he => hn (by
    have ht := congrArg SimpleGraph.Dart.symm he
    exact ht))
  exact congrArg SimpleGraph.Dart.symm hh

universe u
variable (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma exceptional_next (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (a,exceptionalMacro)) :
    P.index (P.pairing.face x) = .inl (a,looseMacro) := by
  obtain ⟨e,he⟩ := same_top_face n w d c hc f P hx (SameCycle.rfl.apply_right)
  have hh := P.closed x
  change walkFront n w d (P.index (P.pairing.face x)) = walkBack n w d (P.index x) at hh
  rw [he,hx] at hh
  have hf : e.fst = MacroGraph.exceptional := congrArg Prod.snd (Sum.inl.inj hh)
  have hn : e ≠ exceptionalMacro.symm := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face x) (by rw [hx]; rfl)
      (SameCycle.rfl.apply_right)
    change P.index (P.pairing.face x) = walkOpposite n w d (P.index x)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_successor e hf hn]

lemma exceptional_previous (hs : P.Simple) (hb : P.NoBigon)
    {x : P.Dart} {a : Top n w} (hx : P.index x = .inl (a,exceptionalMacro.symm)) :
    P.index (P.pairing.face⁻¹ x) = .inl (a,looseMacro.symm) := by
  have hxy : P.pairing.face.SameCycle x (P.pairing.face⁻¹ x) :=
    sameCycle_inv.mp (SameCycle.rfl.apply_right)
  obtain ⟨e,he⟩ := same_top_face n w d c hc f P hx hxy
  have hh := P.closed (P.pairing.face⁻¹ x)
  rw [Perm.inv_def,apply_symm_apply] at hh
  change walkFront n w d (P.index x) = walkBack n w d (P.index (P.pairing.face⁻¹ x)) at hh
  rw [he,hx] at hh
  have hf : e.snd = MacroGraph.exceptional := (congrArg Prod.snd (Sum.inl.inj hh)).symm
  have hn : e ≠ exceptionalMacro := by
    intro hh
    apply P.free_sameface_not_opposite hs hb (x := x) (y := P.pairing.face⁻¹ x) (by rw [hx]; rfl) hxy
    change P.index (P.pairing.face⁻¹ x) = walkOpposite n w d (P.index x)
    rw [he,hx,hh]; rfl
  rw [he,exceptional_predecessor e hf hn]

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FrozenSideExists
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open Equiv Equiv.Perm
variable {C L V : Type*} (B : Boundary C L V)
lemma side_sameCycle (c : C) (o : Bool) (i j : Fin (B.size c)) :
    B.next.SameCycle ⟨c,o,i⟩ ⟨c,o,j⟩ := by
  have hr : (finRotate (B.size c)).SameCycle i j := by
    by_cases hh : 2 ≤ B.size c
    · apply (isCycle_finRotate_of_le hh).sameCycle
      · exact mem_support.mp (by rw [support_finRotate_of_le hh]; exact Finset.mem_univ i)
      · exact mem_support.mp (by rw [support_finRotate_of_le hh]; exact Finset.mem_univ j)
    · have hij : i = j := Fin.ext (by omega)
      exact hij.sameCycle _
  cases o
  · apply sameCycle_inv.mp
    apply semiconj_perm_sameCycle (f := finRotate (B.size c))
      (j := fun i => (⟨c,false,i⟩ : B.Side)) _ hr
    intro i
    rfl
  · apply semiconj_perm_sameCycle (f := finRotate (B.size c))
      (j := fun i => (⟨c,true,i⟩ : B.Side)) _ hr
    intro i
    rfl
end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma frozen_side_exists (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {k : FrozenCell n w d} {o : Bool} {i : Fin ((frozenBoundary n w d).size k)}
    (hx : P.index x = .inr ⟨k,o,i⟩) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.pairing.face.SameCycle x y ∧ P.index y = .inr ⟨k,o,j⟩ := by
  let x' : P.FrozenDart := ⟨x,by rw [hx]; rfl⟩
  have hh : (walkFrozenTarget n w d c hc f).next.SameCycle (P.index x) (.inr ⟨k,o,j⟩) := by
    rw [hx]
    apply semiconj_perm_sameCycle (f := (frozenBoundary n w d).next)
      (j := Sum.inr) (fun s => rfl) ((frozenBoundary n w d).side_sameCycle k o i j)
  obtain ⟨y,hy,he⟩ := hm.orbit_surjective x' hh
  exact ⟨y.val,sameCycle_subtypePerm.mp hy,he⟩

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FaceChainSelection
section
namespace OAI

section


/-! Counting one selected position on each actual indexed face. -/
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S A : Type*} [Fintype D] [DecidableEq D] [AddCommMonoid A]

omit [DecidableEq D] in
lemma faceChain_eq_selected (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (p : D → Prop) (hp : ∀ a, ∃! b, f.SameCycle a b ∧ p b) :
    faceChain f w hw = ∑ x : Subtype p, w x.val := by
  let j : Subtype p → Quotient (SameCycle.setoid f) := fun x => Quotient.mk _ x.val
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have hxy : f.SameCycle x.val y.val := Quotient.exact he
      obtain ⟨b,hb,hub⟩ := hp x.val
      exact Subtype.ext ((hub x.val ⟨SameCycle.rfl,x.property⟩).trans
        (hub y.val ⟨hxy,y.property⟩).symm)
    · intro q
      induction q using Quotient.inductionOn with | h a =>
        obtain ⟨b,hb,_⟩ := hp a
        exact ⟨⟨b,hb.2⟩,Quotient.sound hb.1.symm⟩
  let e := Equiv.ofBijective j hj
  unfold faceChain classSum
  exact (Fintype.sum_equiv e (fun x : Subtype p => w x.val) _ (fun x => rfl)).symm

omit [DecidableEq D] in
lemma faceChain_eq_ite (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (p : D → Prop) (hp : ∀ a, ∃! b, f.SameCycle a b ∧ p b) :
    faceChain f w hw = ∑ x : D, if p x then w x else 0 := by
  rw [faceChain_eq_selected f w hw p hp]
  exact HyperbolicObstruction.sum_subtype_eq_ite p w

omit [Fintype D] [DecidableEq D] in
lemma IndexedFaceMap.selected (f : Perm D) (t : Perm S) (j : D → S)
    (hm : IndexedFaceMap f t j) (p : S → Prop)
    (hp : ∀ s, ∃! z, t.SameCycle s z ∧ p z) :
    ∀ a, ∃! b, f.SameCycle a b ∧ p (j b) := by
  intro a
  obtain ⟨s,hs,hus⟩ := hp (j a)
  obtain ⟨b,hb,hjb⟩ := hm.orbit_surjective a hs.1
  refine ⟨b,⟨hb,hjb ▸ hs.2⟩,?_⟩
  intro y hy
  have hys := hus (j y) ⟨semiconj_perm_sameCycle hm.commute hy.1,hy.2⟩
  exact hm.injective (hy.1.symm.trans hb) (hys.trans hjb.symm)

namespace PolygonTarget.Boundary
variable {C L V : Type*} (B : Boundary C L V)

lemma cell_cycle {s t : B.Side} (h : B.next.SameCycle s t) : s.1 = t.1 := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm C)) (j := fun s : B.Side => s.1) (fun _ => rfl) h)

lemma marked_unique (mark : ∀ c, Fin (B.size c)) (s : B.Side) :
    ∃! t : B.Side, B.next.SameCycle s t ∧ t.2.2 = mark t.1 := by
  rcases s with ⟨c,b,i⟩
  refine ⟨⟨c,b,mark c⟩,⟨B.side_sameCycle c b i (mark c),rfl⟩,?_⟩
  rintro ⟨a,z,j⟩ ⟨hh,hj⟩
  have ha := B.cell_cycle hh
  have hz := B.orientation_cycle hh
  dsimp at ha hz hj
  subst a; subst z; subst j
  rfl
end PolygonTarget.Boundary
end HyperbolicObstruction.PictureSwitch
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureClosed
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R []}
namespace Indexing
variable (I : Indexing B P)

lemma closed_index_exists (x : P.Dart) : ∃ s, I.index x = some s := by
  have hout : P.outside = [] := List.map_eq_nil_iff.mp P.word
  cases hx : I.index x with
  | none => have hh := (I.outside x).mp hx; simp [hout] at hh
  | some s => exact ⟨s,rfl⟩

def closedIndex (x : P.Dart) : B.Side := (I.closed_index_exists x).choose
lemma closedIndex_spec (x : P.Dart) : I.index x = some (I.closedIndex x) :=
  (I.closed_index_exists x).choose_spec

lemma closed_mapped : IndexedFaceMap P.pairing.face B.next I.closedIndex := by
  constructor
  · intro x
    apply Option.some.inj
    rw [← I.closedIndex_spec, I.commute,I.closedIndex_spec]
    rfl
  · intro x y hxy he
    exact I.injective hxy (I.closedIndex x) (I.closedIndex_spec x)
      ((I.closedIndex_spec y).trans (congrArg some he.symm))

variable {A : Type*} [AddCommGroup A]
  (hrev : B.rev = invLetter) (weight : C → A)

def closedPicture : CellPicture (B.target weight (fun _ => false) (by intro _ impossible; cases impossible)) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  index := I.closedIndex
  mapped := I.closed_mapped
  respects := (B.target weight (fun _ => false) (by intro _ impossible; cases impossible)).respects_of_edge
    P.pairing I.closedIndex I.closed_mapped (by
      intro x
      change B.sideLabel (I.closedIndex (P.pairing.edge x)) = B.rev (B.sideLabel (I.closedIndex x))
      rw [← I.label _ _ (I.closedIndex_spec _),← I.label _ _ (I.closedIndex_spec _),hrev]
      exact P.paired x)

lemma closed_chain : (I.closedPicture hrev weight).chain = I.chain weight := by
  let T := B.target weight (fun _ => false) (by intro _ impossible; cases impossible)
  have hh := faceChain_eq_ite P.pairing.face (B.weight weight ∘ I.closedIndex)
    (fun x => by rw [Function.comp_apply,I.closed_mapped.commute]; rfl)
    (fun x => (I.closedIndex x).2.2 = (⟨0,B.positive (I.closedIndex x).1⟩ : Fin _))
    (I.closed_mapped.selected _ _ _ _ (B.marked_unique (fun c => ⟨0,B.positive c⟩)))
  change faceChain P.pairing.face (B.weight weight ∘ I.closedIndex) _ = _
  rw [hh]
  apply Finset.sum_congr rfl
  intro x _
  rw [I.closedIndex_spec]
  simp only [cornerWeight,Function.comp_apply,Fin.ext_iff]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end
