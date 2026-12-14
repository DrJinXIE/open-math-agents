-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0165
import OAI.Fused.B0200
import OAI.Fused.B0203
import OAI.Fused.B0213
import OAI.Fused.B0191
import OAI.Fused.B0183
import OAI.Fused.B0011
import OAI.Fused.B0141
import OAI.Fused.B0154
import OAI.Fused.B0064
import OAI.Fused.B0008

-- SOURCE OAI.Geometry.HyperbolicGroups.NormalFaceFilling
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
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))

lemma exterior_same_top {x y : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (.inl (a,e))) (h : P.pairing.face.SameCycle x y) :
    ∃ e', P.index y = .inl (.inl (a,e')) := by
  have hk := sameCycle_one.mp (semiconj_perm_sameCycle
    (t := (1 : Perm (WalkKind n w d ⊕ Unit))) P.kind h)
  dsimp only [Function.comp_apply] at hk
  rw [hx] at hk
  cases hy : P.index y with
  | inl s =>
    cases s with
    | inl s =>
      rw [hy] at hk
      have hs : a = s.1 := Sum.inl.inj (Sum.inl.inj hk)
      exact ⟨s.2,by rw [hs]⟩
    | inr s => rw [hy] at hk; cases hk
  | inr s => rw [hy] at hk; cases hk

/-- Local source03 cost for an ACTUAL free face in a protected normal disk.
Simplicity is read in the template, never in the random bouquet labels. -/
theorem exterior_top_filling (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart)
    (hx : P.index x = .inl (.inl (a,e))) :
    ∃ ys : List P.Dart, IsBoundary P.pairing.face ys ∧ x ∈ ys ∧
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        ((ys.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index)).flatMap
          (collapse n w)) [] k := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  have hfree (y : I) : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  have hclose (y : I) : (j (q y)).fst = (j y).snd := by
    have h := P.closed y.val
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (P.index (q y).val) = (exteriorWalkTarget n w d ell hell word closed c hc f).back
        (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  have hinj : Function.Injective (fun y : I => (j y).fst) := by
    intro i k hik
    apply Subtype.ext
    apply P.simple_front hs (hfree i) (i.property.symm.trans k.property)
    rw [hj,hj]
    exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
  have hnobig : ∀ y, q (q y) ≠ y := by
    intro y he
    exact hb y.val (hfree y) (congrArg Subtype.val he)
  obtain ⟨zs,hzs,hm⟩ := exists_boundary q (⟨x,SameCycle.rfl⟩ : I)
  obtain ⟨k,hk,hfill⟩ := macro_boundary_filling n w d a q j hclose hinj hnobig zs hzs
    (by intro he; rw [he] at hm; cases hm)
  refine ⟨zs.map Subtype.val,hzs.map Subtype.val Subtype.val_injective (fun _ => rfl),
    List.mem_map_of_mem hm,k,hk,?_⟩
  convert hfill using 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro y hy
  dsimp only [Function.comp_apply]
  rw [hj]
  rfl

/-- Frozen triangles and decorations retain the complete indexed attaching
polygon. Pulling that literal boundary back preserves its true local cost. -/
theorem exterior_frozen_filling
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart) (s : (frozenBoundary n w d).Side)
    (hx : P.index x = .inl (.inr s)) :
    ∃ ys : List P.Dart, IsBoundary P.pairing.face ys ∧ x ∈ ys ∧
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        ((ys.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index)).flatMap
          (collapse n w)) [] k := by
  obtain ⟨ys,hys,hmem,hrel⟩ := (frozenBoundary n w d).relator_boundary rfl s.1
    (R := Set.range (frozenBoundary n w d).attachingWord) ⟨s.1,rfl⟩ s.2.1 s.2.2
  have hlocal : ∀ r ∈ Set.range (frozenBoundary n w d).attachingWord,
      ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
        (r.flatMap (collapse n w)) [] k := by
    rintro r ⟨z,rfl⟩
    exact cell_collapse_filling n w d (frozenCell n w d z)
  obtain ⟨k,hk,hfill⟩ := hrel.filling.substitute (collapse n w)
    (fun e => collapse_rev n w e) hlocal
  have hxF : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index x)) = false := by
    rw [hx]; rfl
  let j : (frozenBoundary n w d).Side →
      WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed :=
    fun z => .inl (.inr z)
  have hj : Function.Injective j := Sum.inl_injective.comp Sum.inr_injective
  have hys' : IsBoundary (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (ys.map j) := hys.map j hj (fun _ => rfl)
  obtain ⟨zs,hzs,hzm,hmap⟩ := hm.pullback_boundary (⟨x,hxF⟩ : P.FrozenDart) hys'
    (by change P.index x ∈ ys.map j; rw [hx]; exact List.mem_map_of_mem hmem)
  have hlabel : (zs.map Subtype.val).map
        ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index) =
      ys.map (frozenBoundary n w d).sideLabel := by
    have hh := congrArg
      (List.map (exteriorWalkTarget n w d ell hell word closed c hc f).label) hmap
    simp only [List.map_map] at hh ⊢
    convert hh using 1
    congr 1
    apply List.map_congr_left
    intro z hz
    rfl
  refine ⟨zs.map Subtype.val,hzs.map Subtype.val Subtype.val_injective (fun _ => rfl),
    List.mem_map_of_mem hzm,k,by simpa using hk,?_⟩
  rw [hlabel]
  exact hfill

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.NormalDiskArea
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm WordPictures
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Only locally PROVED fillings are admitted to this auxiliary relator set.
It is used for derivation substitution, not to alter either presentation. -/
def BoundedConeRelator : Set (List (Dart n w)) :=
  {r | ∃ k ≤ 30, Homotopy (SimpleWordRelator n w d) (r.flatMap (collapse n w)) [] k}

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Dart n w)
  (closed : ∀ i, start n w (word (finRotate ell i)) = start n w (rev n w (word i)))
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))
variable (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
  (hs : P.Simple) (hb : P.NoBigon)
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index) =
    List.ofFn word)
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x) ↔ x ∈ xs)

/-- A normalized actual cone disk defines a word picture whose every interior
face has a proved cost30 replacement. The protected exterior is EXCLUDED. -/
def normalWordPicture : WordPicture (BoundedConeRelator n w d) (List.ofFn word) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := (exteriorWalkTarget n w d ell hell word closed c hc f).label ∘ P.index
  paired := P.paired
  outside := xs
  boundary := hx
  word := hw
  interior := by
    intro x hxo
    cases hi : P.index x with
    | inl s =>
      cases s with
      | inl s =>
        obtain ⟨ys,hys,hym,hfill⟩ := exterior_top_filling n w d ell hell word closed c hc f P hs hb
          x s.1 s.2 hi
        exact ⟨ys,hys,hym,Or.inl hfill⟩
      | inr s =>
        obtain ⟨ys,hys,hym,hfill⟩ := exterior_frozen_filling n w d ell hell word closed c hc f P hm x s hi
        exact ⟨ys,hys,hym,Or.inl hfill⟩
    | inr s =>
      have he : (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x) := by
        rw [hi]; trivial
      exact False.elim (hxo ((ht x).mp he))

include hm hs hb xs hx hw ht in
/-- The genuine normalized cone disk costs at most
THIRTY times its number of INTERIOR cells in the finite simple presentation.
No bound on the number of diagram cells is assumed or claimed here. -/
theorem normal_disk_area :
    ∃ a, Homotopy (SimpleWordRelator n w d) ((List.ofFn word).flatMap (collapse n w)) [] a ∧
      (a : ℤ) ≤ 30 * (cycles P.pairing.face - 1) := by
  let Q := normalWordPicture n w d ell hell word closed c hc f P hm hs hb xs hx hw ht
  have ho : Q.outside ≠ [] := by
    intro he
    have hh := hw
    change xs = [] at he
    rw [he,List.map_nil] at hh
    have hl := congrArg List.length hh
    simp only [List.length_nil,List.length_ofFn] at hl
    omega
  obtain ⟨k,hk,he,hF⟩ := Q.filling_interior ho
  obtain ⟨a,ha,hfill⟩ := hk.substitute (collapse n w) (fun e => collapse_rev n w e)
    (fun r hr => hr)
  refine ⟨a,hfill,?_⟩
  have hb' : (a : ℤ) ≤ 30 * (k : ℤ) := by exact_mod_cast ha
  change (k : ℤ) + 1 ≤ cycles P.pairing.face at hF
  omega

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeDegree
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace PolygonTarget.Boundary
variable {C L V : Type*} (B : Boundary C L V)

/-- The two orientations have exactly the same indexed perimeter. -/
lemma oriented_boundary (s : B.Side) :
    ∃ ys : List B.Side, IsBoundary B.next ys ∧ s ∈ ys ∧ ys.length = B.size s.1 := by
  rcases s with ⟨c,b,i⟩
  cases b with
  | true =>
    refine ⟨B.positiveSides c,B.positiveSides_boundary c,?_,?_⟩
    · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · simp only [positiveSides,List.length_map,List.length_finRange]
  | false =>
    have hp := B.positiveSides_boundary c
    have hh : IsBoundary B.next ((B.positiveSides c).reverse.map B.opposite) := by
      apply hp.reverse.map B.opposite B.opposite.injective
      intro s
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
        (congrArg B.next (B.reverse_next (B.next⁻¹ s))).symm
    refine ⟨(B.positiveSides c).reverse.map B.opposite,hh,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨⟨c,true,i⟩,List.mem_reverse.mpr ?_,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · simp only [List.length_map,List.length_reverse,positiveSides,List.length_finRange]
end PolygonTarget.Boundary

namespace WalkPicture
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A] [DecidableEq S]
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T) {B : FrozenTarget T}

lemma FrozenMapped.face_card (hm : P.FrozenMapped B) (x : P.FrozenDart)
    (ys : List S) (hy : IsBoundary B.next ys) (hx : P.index x.val ∈ ys) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x.val y} = ys.length := by
  obtain ⟨zs,hzs,hzm,hmap⟩ := hm.pullback_boundary x hy hx
  have hb : IsBoundary P.pairing.face (zs.map Subtype.val) :=
    hzs.map Subtype.val Subtype.val_injective (fun _ => rfl)
  rw [← hb.length_eq_card (List.mem_map_of_mem hzm),List.length_map]
  simpa only [List.length_map] using congrArg List.length hmap
end WalkPicture
end HyperbolicObstruction.PictureSwitch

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
variable (P : WalkPicture.{0} (exteriorWalkTarget n w d ell hell word closed c hc f))

lemma exterior_top_degree (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart)
    (hx : P.index x = .inl (.inl (a,e))) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 15 := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let j : I → MacroGraph.graph.Dart := fun y =>
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (.inl (a,j y)) :=
    (exterior_same_top n w d ell hell word closed c hc f P hx y.property).choose_spec
  let q : Perm I := P.pairing.face.subtypePerm (fun _ => sameCycle_apply_right)
  have hfree (y : I) : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index y.val)) = true := by
    rw [hj]; rfl
  apply macro_parametrization_card q j
  · intro y
    have h := P.closed y.val
    change (exteriorWalkTarget n w d ell hell word closed c hc f).front
      (P.index (q y).val) = (exteriorWalkTarget n w d ell hell word closed c hc f).back
        (P.index y.val) at h
    rw [hj,hj] at h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))
  · intro i k hik
    apply Subtype.ext
    apply P.simple_front hs (hfree i) (i.property.symm.trans k.property)
    rw [hj,hj]
    exact congrArg Sum.inl (congrArg Sum.inl (Prod.ext rfl hik))
  · intro y he
    exact hb y.val (hfree y) (congrArg Subtype.val he)

lemma exterior_frozen_degree
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart) (s : (frozenBoundary n w d).Side)
    (hx : P.index x = .inl (.inr s)) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 6 := by
  obtain ⟨ys,hys,hmem,hlen⟩ := (frozenBoundary n w d).oriented_boundary s
  have hxF : (exteriorWalkTarget n w d ell hell word closed c hc f).free
      ((exteriorWalkTarget n w d ell hell word closed c hc f).kind (P.index x)) = false := by
    rw [hx]; rfl
  let j : (frozenBoundary n w d).Side →
      WalkStep n w d ⊕ (walkTarget n w d c hc f).ExteriorSide ell hell word closed :=
    fun z => .inl (.inr z)
  have hj : Function.Injective j := Sum.inl_injective.comp Sum.inr_injective
  have hys' : IsBoundary (exteriorWalkFrozen n w d ell hell word closed c hc f).next
      (ys.map j) := hys.map j hj (fun _ => rfl)
  have hh := hm.face_card P (⟨x,hxF⟩ : P.FrozenDart) (ys.map j) hys'
    (by change P.index x ∈ ys.map j; rw [hx]; exact List.mem_map_of_mem hmem)
  rw [List.length_map,hlen] at hh
  rw [hh]
  rcases s with ⟨a,b,i⟩
  rcases a with a | (a | a) <;> norm_num [frozenBoundary,frozenCell,size]

/-- The actual interior dual multigraph of a protected normal disk has the
source's uniform bound15. The arbitrary exterior degree is not bounded. -/
theorem exterior_interior_degree (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (exteriorWalkFrozen n w d ell hell word closed c hc f))
    (x : P.Dart)
    (hx : ¬ (walkTarget n w d c hc f).isExterior ell hell word closed (P.index x)) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 15 := by
  cases hi : P.index x with
  | inl s =>
    cases s with
    | inl s => exact exterior_top_degree n w d ell hell word closed c hc f P hs hb x s.1 s.2 hi
    | inr s => exact (exterior_frozen_degree n w d ell hell word closed c hc f P hm x s hi).trans (by decide)
  | inr s => rw [hi] at hx; exact False.elim (hx trivial)

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkConeLink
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

lemma walk_apex_cases (x : P.Dart)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    (∃ a e, P.index x = .inl (a,e)) ∨ ∃ g o, P.index x = frozenCorner n w d g o := by
  cases hx : P.index x with
  | inl s => exact Or.inl ⟨s.1,s.2,rfl⟩
  | inr s =>
    rcases s with ⟨g,o,i⟩
    rcases g with g | (s | z)
    · exact Or.inr ⟨g,o,by
        have h := walk_fan_corner n w d c hc f P hx ha
        rw [hx] at h
        exact h⟩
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

/-- Consecutive top turns in one normalized apex link cannot belong to the
same top occurrence, even when their simple macro polygons are different. -/
lemma walk_top_adjacent_different (hred : P.FullyReduced) {x : P.Dart}
    {a b : Top n w} {e k : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (a,e)) (hy : P.index (P.pairing.vertex x) = .inl (b,k))
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) : a ≠ b := by
  intro hab; subst b
  obtain ⟨j,hj⟩ := same_top_face n w d c hc f P hy
    ((SameCycle.rfl (f := P.pairing.face) (x := P.pairing.edge x)).apply_left)
  have hpair := P.paired x
  change walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) at hpair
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

/-- Two turns of one simple source top face over the same ACTUAL fan are
identical. The argument retains the indexed fan type even if numerical
letters and row fields repeat. -/
lemma walk_top_unique_turn (hs : P.Simple) {x y : P.Dart} {a : Top n w}
    {e : MacroGraph.graph.Dart} (hx : P.index x = .inl (a,e))
    (hxy : P.pairing.face.SameCycle x y) (b : Fan n w)
    (hax : start n w (walkLabel n w d (P.index x)) = .inr b)
    (hay : start n w (walkLabel n w d (P.index y)) = .inr b) : x = y := by
  obtain ⟨k,hk⟩ := same_top_face n w d c hc f P hx hxy
  rw [hx] at hax
  rw [hk] at hay
  change start n w (macroStep n w a e.adj) = .inr b at hax
  change start n w (macroStep n w a k.adj) = .inr b at hay
  have hax := (macroStep_start n w a e.adj).symm.trans hax
  have hay := (macroStep_start n w a k.adj).symm.trans hay
  have he : e.fst = k.fst := (macroVertex_at_apex n w a e.fst b hax).trans
    (macroVertex_at_apex n w a k.fst b hay).symm
  apply P.simple_front hs (by rw [hx]; rfl) hxy
  change walkFront n w d (P.index x) = walkFront n w d (P.index y)
  rw [hx,hk]
  exact congrArg Sum.inl (Prod.ext rfl he)

lemma walk_apex_no_fixed (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (x : P.Dart)
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true) :
    P.pairing.vertex x ≠ x := by
  intro he
  rcases walk_apex_cases n w d c hc f P x ha with ⟨a,e,hx⟩ | ⟨g,o,hx⟩
  · exact walk_top_adjacent_different n w d c hc f P hred hx (by rw [he]; exact hx) ha rfl
  · have hports := walk_corner_ports n w d c hc f P hm hx (by rw [he]; exact hx)
    exact corner_bipartite n w g o (congrArg (dartPart n w) hports)

lemma walk_link_card (hrad : P.RadialInjective (isApex n w)) (a : P.Dart) (b : Fan n w)
    (ha : start n w (walkLabel n w d (P.index a)) = .inr b) :
    Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle a x} ≤ 5 := by
  let j : {x : P.Dart // P.pairing.vertex.SameCycle a x} → Outgoing n w b := fun x =>
    ⟨walkLabel n w d (P.index x.val),
      (walk_start_link_constant n w d c hc f P x.property).symm.trans ha⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply hrad x.val y.val
    · change isApex n w (start n w (walkLabel n w d (P.index x.val))) = true
      rw [← walk_start_link_constant n w d c hc f P x.property,ha]; rfl
    · exact x.property.symm.trans y.property
    · exact congrArg Subtype.val hxy
  exact (Fintype.card_le_of_injective j hj).trans (card_outgoing n w b)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkFragment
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
variable (select : P.Face → Bool) (b : Fan n w)

lemma macroVertex_fan_slot (a : Top n w) (v : MacroGraph.Vertex)
    (h : macroVertex n w a v = .inr b) : ∃ i, slot n w a i = b := by
  rcases v with ((i|l)|⟨⟩)
  · exact ⟨i,Sum.inr.inj h⟩
  · cases h
  · cases h

/-- ALL selected top polygons incident to this fan occurrence, not only those
whose boundary actually visits it. -/
abbrev SelectedTop := {z : P.Face // select z = true ∧ ∃ a : Top n w,
  P.faceKind z = .inl a ∧ ∃ i, slot n w a i = b}

/-- Actual source vertices over this fan, represented in the chosen fragment. -/
abbrev ApexInstance := {z : P.Vertex //
  start n w (walkLabel n w d (P.index z.out)) = .inr b ∧
    ∃ x, P.vertexClass x = z ∧ select (P.faceClass x) = true}

noncomputable instance : Fintype (SelectedTop n w d c hc f P select b) := Fintype.ofFinite _
noncomputable instance : Fintype (ApexInstance n w d c hc f P select b) := Fintype.ofFinite _

def selectedOccurrence (F : SelectedTop n w d c hc f P select b) : Top n w :=
  F.property.2.choose

lemma selectedOccurrence_kind (F : SelectedTop n w d c hc f P select b) :
    P.faceKind F.val = .inl (selectedOccurrence n w d c hc f P select b F) :=
  F.property.2.choose_spec.1

lemma instance_start (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    start n w (walkLabel n w d (P.index x.val)) = .inr b := by
  have hh : P.pairing.vertex.SameCycle z.val.out x.val :=
    P.vertexClass_eq.mp ((P.vertexClass_out _).trans x.property.symm)
  exact (walk_start_link_constant n w d c hc f P hh).symm.trans z.property.1

lemma instance_apex (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    isApex n w (start n w (walkLabel n w d (P.index x.val))) = true := by
  rw [instance_start n w d c hc f P select b z x]; rfl

def selectedTopAt (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (hs : select (P.faceClass x.val) = true)
    (ht : ∃ a e, P.index x.val = .inl (a,e)) : SelectedTop n w d c hc f P select b := by
  refine ⟨P.faceClass x.val,hs,?_⟩
  obtain ⟨a,e,hx⟩ := ht
  refine ⟨a,?_,?_⟩
  · change walkKind n w d (P.index x.val) = .inl a
    rw [hx]; rfl
  · apply macroVertex_fan_slot n w b a e.fst
    have hh := instance_start n w d c hc f P select b z x
    rw [hx] at hh
    exact (macroStep_start n w a e.adj).symm.trans hh

def fragmentMark (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    FanLink.Mark (SelectedTop n w d c hc f P select b) :=
  if hs : select (P.faceClass x.val) = true then
    if ht : ∃ a e, P.index x.val = .inl (a,e) then
      .top (selectedTopAt n w d c hc f P select b z x hs ht)
    else .triangle
  else .absent

lemma mark_absent (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    fragmentMark n w d c hc f P select b z x = .absent ↔ select (P.faceClass x.val) ≠ true := by
  unfold fragmentMark
  split_ifs <;> simp_all

lemma mark_top_face (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (h : fragmentMark n w d c hc f P select b z x = .top F) :
    F.val = P.faceClass x.val := by
  unfold fragmentMark at h
  split_ifs at h with hs ht
  exact congrArg Subtype.val (FanLink.Mark.top.inj h).symm

lemma mark_top_index (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (h : fragmentMark n w d c hc f P select b z x = .top F) :
    ∃ e, P.index x.val = .inl (selectedOccurrence n w d c hc f P select b F,e) := by
  have hk := selectedOccurrence_kind n w d c hc f P select b F
  rw [mark_top_face n w d c hc f P select b z x F h] at hk
  change walkKind n w d (P.index x.val) = .inl _ at hk
  cases hx : P.index x.val with
  | inl s =>
    rw [hx] at hk
    change Sum.inl s.1 = Sum.inl _ at hk
    exact ⟨s.2,congrArg Sum.inl (Prod.ext (Sum.inl.inj hk) rfl)⟩
  | inr s => rw [hx] at hk; cases hk

lemma mark_triangle_corner (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d c hc f P select b z x = .triangle) :
    ∃ g o, P.index x.val = frozenCorner n w d g o := by
  rcases walk_apex_cases n w d c hc f P x.val
    (instance_apex n w d c hc f P select b z x) with ⟨a,e,hx⟩ | hh
  · have ht : ∃ a e, P.index x.val = .inl (a,e) := ⟨a,e,hx⟩
    unfold fragmentMark at h
    split_ifs at h with hs
  · exact hh

lemma fragment_represented (z : ApexInstance n w d c hc f P select b) :
    ∃ x, fragmentMark n w d c hc f P select b z x ≠ .absent := by
  obtain ⟨x,hx,hs⟩ := z.property.2
  exact ⟨⟨x,hx⟩,fun h => (mark_absent n w d c hc f P select b z ⟨x,hx⟩).mp h hs⟩

lemma fragment_card (hrad : P.RadialInjective (isApex n w))
    (z : ApexInstance n w d c hc f P select b) : Fintype.card (P.Link z.val) ≤ 5 := by
  rw [P.link_card]
  exact walk_link_card n w d c hc f P hrad z.val.out b z.property.1

lemma fragment_no_fixed (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    P.linkNext z.val x ≠ x := by
  intro he
  have he' := congrArg Subtype.val he
  change P.pairing.vertex⁻¹ x.val = x.val at he'
  have hh := congrArg P.pairing.vertex he'
  simp only [Perm.inv_def,apply_symm_apply] at hh
  exact walk_apex_no_fixed n w d c hc f P hm hred x.val
    (instance_apex n w d c hc f P select b z x) hh.symm

lemma fragment_bipartite (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (h : fragmentMark n w d c hc f P select b z x = .triangle) :
    dartPart n w (walkLabel n w d (P.index x.val)) ≠
      dartPart n w (walkLabel n w d (P.index (P.linkNext z.val x).val)) := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d c hc f P select b z x h
  exact walk_triangle_bipartite n w d c hc f P hm hx

lemma fragment_no_backtrack (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (hx : fragmentMark n w d c hc f P select b z x = .triangle)
    (hy : fragmentMark n w d c hc f P select b z (P.linkNext z.val x) = .triangle) :
    P.linkNext z.val (P.linkNext z.val x) ≠ x := by
  obtain ⟨g,o,hg⟩ := mark_triangle_corner n w d c hc f P select b z x hx
  obtain ⟨h,p,hh⟩ := mark_triangle_corner n w d c hc f P select b z (P.linkNext z.val x) hy
  intro he
  exact walk_triangle_inverse_no_two n w d c hc f P hm hred hg hh (congrArg Subtype.val he)

lemma fragment_no_same_side (hred : P.FullyReduced)
    (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val)
    (F G : SelectedTop n w d c hc f P select b)
    (hx : fragmentMark n w d c hc f P select b z x = .top F)
    (hy : fragmentMark n w d c hc f P select b z (P.linkNext z.val x) = .top G) :
    selectedOccurrence n w d c hc f P select b F ≠ selectedOccurrence n w d c hc f P select b G := by
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select b z x F hx
  obtain ⟨k,hk⟩ := mark_top_index n w d c hc f P select b z (P.linkNext z.val x) G hy
  exact Ne.symm (walk_top_adjacent_different n w d c hc f P hred hk
    (by simpa only [P.linkNext_val,Perm.inv_def,apply_symm_apply] using he)
    (instance_apex n w d c hc f P select b z (P.linkNext z.val x)))

lemma fragment_unique_turn (hs : P.Simple)
    (p q : Σ z : ApexInstance n w d c hc f P select b, P.Link z.val)
    (F : SelectedTop n w d c hc f P select b)
    (hp : fragmentMark n w d c hc f P select b p.1 p.2 = .top F)
    (hq : fragmentMark n w d c hc f P select b q.1 q.2 = .top F) : p = q := by
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select b p.1 p.2 F hp
  have hface := (mark_top_face n w d c hc f P select b p.1 p.2 F hp).symm.trans
    (mark_top_face n w d c hc f P select b q.1 q.2 F hq)
  have hd := walk_top_unique_turn n w d c hc f P hs he (P.faceClass_eq.mp hface) b
    (instance_start n w d c hc f P select b p.1 p.2)
    (instance_start n w d c hc f P select b q.1 q.2)
  have hz : p.1 = q.1 := Subtype.ext (p.2.property.symm.trans
    ((congrArg P.vertexClass hd).trans q.2.property))
  rcases p with ⟨z,x⟩; rcases q with ⟨y,k⟩
  dsimp at hz hd
  subst y
  exact congrArg (Sigma.mk z) (Subtype.ext hd)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkInstanceAt
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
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
variable (select : P.Face → Bool)

def apexInstanceAt (b : Fan n w) (x : P.Dart)
    (hs : select (P.faceClass x) = true)
    (hx : start n w (walkLabel n w d (P.index x)) = .inr b) :
    ApexInstance n w d c hc f P select b :=
  ⟨P.vertexClass x,by
    have hh : P.pairing.vertex.SameCycle (P.vertexClass x).out x :=
      P.vertexClass_eq.mp (P.vertexClass_out _)
    exact (walk_start_link_constant n w d c hc f P hh).trans hx,
    x,rfl,hs⟩


end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeApexProducer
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
variable (select : P.Face → Bool)

abbrev SelectedOccurrence := {a : Top n w // ∃ F : P.Face, select F = true ∧ P.faceKind F = .inl a}

noncomputable instance : Fintype (SelectedOccurrence n w d c hc f P select) := Fintype.ofFinite _

variable (b : Fan n w)

def selectedOccurrence' (F : SelectedTop n w d c hc f P select b) :
    SelectedOccurrence n w d c hc f P select :=
  ⟨selectedOccurrence n w d c hc f P select b F,F.val,F.property.1,
    selectedOccurrence_kind n w d c hc f P select b F⟩

/-- The actual selected fragment of an actual normalized genus-zero mapped
picture supplies EVERY field of the local fan-link data. No apex bound,
no triangle-link normality and no contact separation is assumed. -/
def indexedFanData (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.IndexedFanData (ApexInstance n w d c hc f P select b)
      (SelectedTop n w d c hc f P select b) (SelectedOccurrence n w d c hc f P select)
      (fun z => P.Link z.val) where
  next := fun z => P.linkNext z.val
  cyclic := fun z => P.link_cyclic z.val
  mark := fragmentMark n w d c hc f P select b
  line := fun _ x => dartPart n w (walkLabel n w d (P.index x.val))
  occurrence := selectedOccurrence' n w d c hc f P select b
  represented := fragment_represented n w d c hc f P select b
  card_le := fragment_card n w d c hc f P select b hrad
  no_fixed := fragment_no_fixed n w d c hc f P select b hm hred
  bipartite := fragment_bipartite n w d c hc f P select b hm
  no_backtrack := fragment_no_backtrack n w d c hc f P select b hm hred
  no_same_side := by
    intro z x F G hx hy h
    exact fragment_no_same_side n w d c hc f P select b hred z x F G hx hy (congrArg Subtype.val h)
  unique_turn := fragment_unique_turn n w d c hc f P select b hs

def actualFanData (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    FanLink.FanData (Fintype.card (ApexInstance n w d c hc f P select b))
      (Fintype.card (SelectedTop n w d c hc f P select b))
      (Fintype.card (SelectedOccurrence n w d c hc f P select)) :=
  (indexedFanData n w d c hc f P select b hs hm hred hrad).toFin

/-- The one-fan nominal apex inequality for the actual link extraction
and every selection of faces in the picture. -/
theorem actual_apex_bound (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) :
    let L := actualFanData n w d c hc f P select b hs hm hred hrad
    (L.turns : ℝ) + 2 * ((L.weight : ℝ) - Fintype.card (SelectedTop n w d c hc f P select b)) ≤
      ((L.triangles : ℝ) + L.payments) / 2 + 2 * L.partialCount := by
  exact (actualFanData n w d c hc f P select b hs hm hred hrad).apex_bound

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FragmentSlots
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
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
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)

abbrev SelectedTopFace := {F : P.Face // select F = true ∧ ∃ a : Top n w, P.faceKind F = .inl a}
noncomputable instance : Fintype (SelectedTopFace n w d c hc f P select) := Fintype.ofFinite _

def faceOccurrence (F : SelectedTopFace n w d c hc f P select) : Top n w := F.property.2.choose
lemma faceOccurrence_kind (F : SelectedTopFace n w d c hc f P select) :
    P.faceKind F.val = .inl (faceOccurrence n w d c hc f P select F) := F.property.2.choose_spec

def topSlot (F : SelectedTopFace n w d c hc f P select) (i : Fin 7) :
    Σ b : Fan n w, SelectedTop n w d c hc f P select b :=
  ⟨slot n w (faceOccurrence n w d c hc f P select F) i,
    F.val,F.property.1,faceOccurrence n w d c hc f P select F,
    faceOccurrence_kind n w d c hc f P select F,i,rfl⟩

lemma topSlot_injective : Function.Injective
    (fun p : SelectedTopFace n w d c hc f P select × Fin 7 => topSlot n w d c hc f P select p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d c hc f P select b => z.2.val) h
  · exact congrArg (fun z : Σ b : Fan n w, SelectedTop n w d c hc f P select b => z.1.val.1) h

lemma topSlot_surjective : Function.Surjective
    (fun p : SelectedTopFace n w d c hc f P select × Fin 7 => topSlot n w d c hc f P select p.1 p.2) := by
  rintro ⟨b,F⟩
  obtain ⟨a,ha,i,hi⟩ := F.property.2
  let H : SelectedTopFace n w d c hc f P select := ⟨F.val,F.property.1,a,ha⟩
  have hocc : faceOccurrence n w d c hc f P select H = a :=
    Sum.inl.inj ((faceOccurrence_kind n w d c hc f P select H).symm.trans ha)
  have hslot : slot n w (faceOccurrence n w d c hc f P select H) i = b := by rw [hocc,hi]
  refine ⟨(H,i),?_⟩
  apply Sigma.ext hslot
  apply (Subtype.heq_iff_coe_eq (fun z => by change (select z = true ∧ ∃ a, P.faceKind z = .inl a ∧ ∃ j, slot n w a j = slot n w (faceOccurrence n w d c hc f P select H) i) ↔ _; rw [hslot])).mpr
  rfl

/-- Each selected top polygon contributes all seven indexed fan slots,
including the fan slots its simple boundary omits. -/
theorem fragment_slots_eq :
    (∑ b : Fan n w, Fintype.card (SelectedTop n w d c hc f P select b)) =
      7 * Fintype.card (SelectedTopFace n w d c hc f P select) := by
  rw [← Fintype.card_sigma]
  have h := Fintype.card_congr (Equiv.ofBijective _
    ⟨topSlot_injective n w d c hc f P select,topSlot_surjective n w d c hc f P select⟩)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h.symm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkMultiplicity
section
namespace OAI

section
section


noncomputable section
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
variable (select : P.Face → Bool)

abbrev RawPositionSide (p : RawPosition n w d) := {x : P.Dart // select (P.faceClass x) = true ∧
  isLetter n w (walkLabel n w d (P.index x)) = true ∧ rawPosition n w d (P.index x) = p}
noncomputable instance (p : RawPosition n w d) : Fintype (RawPositionSide n w d c hc f P select p) :=
  Fintype.ofFinite _

abbrev KindFace (k : WalkKind n w d) := {F : P.Face // select F = true ∧ P.faceKind F = k}
noncomputable instance (k : WalkKind n w d) : Fintype (KindFace n w d c hc f P select k) :=
  Fintype.ofFinite _

lemma raw_kind (s : WalkStep n w d) : walkKind n w d s =
    walkKind n w d (rawRepresentative n w d (rawPosition n w d s)) := by
  rcases s with ⟨a,e⟩ | ⟨g,o,i⟩
  · rfl
  · rcases g with g | (q | q) <;> rfl

/-- Top loose fields and every decoration field occur at most once in each
selected source face of that occurrence. -/
lemma raw_multiplicity_le_faces (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d c hc f P select p) ≤
      Fintype.card (KindFace n w d c hc f P select (walkKind n w d (rawRepresentative n w d p))) := by
  let g : RawPositionSide n w d c hc f P select p →
      KindFace n w d c hc f P select (walkKind n w d (rawRepresentative n w d p)) := fun x =>
    ⟨P.faceClass x.val,x.property.1,by
      change walkKind n w d (P.index x.val) = _
      rw [raw_kind n w d (P.index x.val),x.property.2.2]⟩
  apply Fintype.card_le_of_injective g
  intro x y h
  apply Subtype.ext
  exact raw_position_once_per_face n w d c hc f P hs hb hm
    (P.faceClass_eq.mp (congrArg Subtype.val h)) x.property.2.1 y.property.2.1
    (x.property.2.2.trans y.property.2.2.symm)

lemma raw_fan_index {x : P.Dart} {g : FanTriangle n w}
    (hr : isLetter n w (walkLabel n w d (P.index x)) = true)
    (hp : rawPosition n w d (P.index x) = .inr (.inl g)) :
    ∃ o, P.index x = .inr ⟨.inl g,o,(1 : Fin 3)⟩ := by
  cases he : P.index x with
  | inl s => rw [he] at hp; cases hp
  | inr s =>
    rcases s with ⟨k,o,i⟩
    rcases k with h | (q | q)
    · rw [he] at hp hr
      have hg : h = g := Sum.inl.inj (Sum.inr.inj hp)
      have hi := fan_letter_index n w d h o i hr
      subst h; subst i
      exact ⟨o,rfl⟩
    · rw [he] at hp; cases hp
    · rw [he] at hp; cases hp

lemma raw_fan_previous (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    {x : P.Dart} {g : FanTriangle n w} {o : Bool}
    (hx : P.index x = .inr ⟨.inl g,o,(1 : Fin 3)⟩) :
    P.index (P.pairing.face⁻¹ x) = frozenCorner n w d g o := by
  rw [P.frozen_previous_index (walkFrozenTarget n w d c hc f) hm (by rw [hx]; rfl),hx]
  cases o <;> rfl

lemma raw_fan_previous_start (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (g : FanTriangle n w) (x : RawPositionSide n w d c hc f P select (.inr (.inl g))) :
    start n w (walkLabel n w d (P.index (P.pairing.face⁻¹ x.val))) = .inr g.1 := by
  obtain ⟨o,ho⟩ := raw_fan_index n w d c hc f P x.property.2.1 x.property.2.2
  rw [raw_fan_previous n w d c hc f P hm ho,frozenCorner_start]

/-- A fan field's selected copies inject into the ACTUAL represented apex
instances, not into an assumed nominal collection of links. -/
lemma raw_fan_multiplicity_le (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (g : FanTriangle n w) :
    Fintype.card (RawPositionSide n w d c hc f P select (.inr (.inl g))) ≤
      Fintype.card (ApexInstance n w d c hc f P select g.1) := by
  let j : RawPositionSide n w d c hc f P select (.inr (.inl g)) →
      ApexInstance n w d c hc f P select g.1 := fun x =>
    apexInstanceAt n w d c hc f P select g.1 (P.pairing.face⁻¹ x.val)
      (by rw [P.faceClass_previous]; exact x.property.1)
      (raw_fan_previous_start n w d c hc f P select hm g x)
  apply Fintype.card_le_of_injective j
  intro x y h
  obtain ⟨o,ho⟩ := raw_fan_index n w d c hc f P x.property.2.1 x.property.2.2
  obtain ⟨p,hp⟩ := raw_fan_index n w d c hc f P y.property.2.1 y.property.2.2
  have hv : P.vertexClass (P.pairing.face⁻¹ x.val) = P.vertexClass (P.pairing.face⁻¹ y.val) :=
    congrArg Subtype.val h
  have hh := fan_field_once n w d c hc f P hm hred hrad
    (raw_fan_previous n w d c hc f P hm ho) (raw_fan_previous n w d c hc f P hm hp)
    (P.vertexClass_eq.mp hv)
  exact Subtype.ext ((P.pairing.face⁻¹).injective hh)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkRadialBoundary
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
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
variable (select : P.Face → Bool)

def walkApex (x : P.Dart) := isApex n w (start n w (walkLabel n w d (P.index x)))
def walkSelected (x : P.Dart) := select (P.faceClass x)
def walkRadial (x : P.Dart) : Prop := isLetter n w (walkLabel n w d (P.index x)) = false

abbrev RadialBoundarySide := P.pairing.BoundarySide (fun x => walkSelected n w d c hc f P select x = true)
  (walkRadial n w d c hc f P)

lemma walk_apex_previous (x : P.Dart) :
    walkApex n w d c hc f P (P.pairing.vertex⁻¹ x) = walkApex n w d c hc f P x := by
  exact congrArg (isApex n w) (walk_start_link_constant n w d c hc f P
    (sameCycle_inv.mp (SameCycle.rfl.apply_left)))
lemma walk_apex_paired (x : P.Dart) (hx : walkApex n w d c hc f P x = true) :
    walkApex n w d c hc f P (P.pairing.edge x) = false := by
  change isApex n w (start n w (walkLabel n w d (P.index (P.pairing.edge x)))) = false
  have he : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  rw [he]
  exact radial n w _ hx
lemma walk_apex_radial (x : P.Dart) (hx : walkApex n w d c hc f P x = true) :
    walkRadial n w d c hc f P x := by
  change isApex n w (start n w (walkLabel n w d (P.index x))) = true at hx
  change isLetter n w (walkLabel n w d (P.index x)) = false
  generalize hh : walkLabel n w d (P.index x) = l at *
  rcases l with ⟨e,o⟩
  cases e with
  | inl a => cases hx
  | inr e => rfl
lemma walk_radial_paired (x : P.Dart) :
    walkRadial n w d c hc f P (P.pairing.edge x) ↔ walkRadial n w d c hc f P x := by
  unfold walkRadial
  have he : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  rw [he]
  rfl

lemma walk_transitions_le_boundary : Fintype.card
    (P.pairing.VertexTransition (walkApex n w d c hc f P) (walkSelected n w d c hc f P select)) ≤
    Fintype.card (RadialBoundarySide n w d c hc f P select) := by
  apply P.pairing.vertex_transitions_le_boundary
  · intro x; exact congrArg select (P.faceClass_apply x)
  · exact walk_apex_previous n w d c hc f P
  · exact walk_apex_paired n w d c hc f P
  · exact walk_apex_radial n w d c hc f P
  · exact walk_radial_paired n w d c hc f P

lemma fragment_active (b : Fan n w) (z : ApexInstance n w d c hc f P select b) (x : P.Link z.val) :
    (fragmentMark n w d c hc f P select b z x).plain.active = select (P.faceClass x.val) := by
  unfold fragmentMark
  split_ifs with hs ht <;> simp_all [FanLink.Mark.plain,FanLink.State.active]

/-- Tags on actual apex corners are determined by their source dart. -/
lemma apexCorner_injective : Function.Injective
    (fun p : Σ b : Fan n w, Σ z : ApexInstance n w d c hc f P select b, P.Link z.val => p.2.2.val) := by
  rintro ⟨b,z,x⟩ ⟨a,y,k⟩ h
  have hb : b = a := Sum.inr.inj ((instance_start n w d c hc f P select b z x).symm.trans
    ((congrArg (fun t => start n w (walkLabel n w d (P.index t))) h).trans
      (instance_start n w d c hc f P select a y k)))
  subst a
  have hz : z = y := Subtype.ext (x.property.symm.trans ((congrArg P.vertexClass h).trans k.property))
  subst y
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))

variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllBoundaryIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).BoundaryIndex

def boundaryTransition (p : AllBoundaryIndex n w d c hc f P select hs hm hred hrad) :
    P.pairing.VertexTransition (walkApex n w d c hc f P) (walkSelected n w d c hc f P select) := by
  refine ⟨p.2.val.2.val,instance_apex n w d c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  have hh := p.2.property
  change (fragmentMark n w d c hc f P select p.1 p.2.val.1 p.2.val.2).plain.active ≠
    (fragmentMark n w d c hc f P select p.1 p.2.val.1 (P.linkNext p.2.val.1.val p.2.val.2)).plain.active at hh
  rw [fragment_active,fragment_active] at hh
  exact hh

lemma boundaryTransition_injective : Function.Injective
    (boundaryTransition n w d c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh : (⟨p.1,p.2.val⟩ : Σ b : Fan n w, Σ z : ApexInstance n w d c hc f P select b, P.Link z.val) =
      ⟨q.1,q.2.val⟩ := apexCorner_injective n w d c hc f P select (congrArg Subtype.val h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allBoundaryIndex_card : Fintype.card (AllBoundaryIndex n w d c hc f P select hs hm hred hrad) =
    ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).boundary := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natBoundaryIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

/-- The partial-apex error is paid by actual radial boundary sides. No
radial-side accounting identity is supplied as an extra hypothesis. -/
theorem actual_radial_sides :
    (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).boundary) ≤
      Fintype.card (RadialBoundarySide n w d c hc f P select) := by
  rw [← allBoundaryIndex_card n w d c hc f P select hs hm hred hrad]
  exact (Fintype.card_le_of_injective _
    (boundaryTransition_injective n w d c hc f P select hs hm hred hrad)).trans
    (walk_transitions_le_boundary n w d c hc f P select)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkTriangleTransport
section
namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllTriangleIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).TriangleIndex
abbrev triangleCorner (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) := p.2.val.2.val

def triangleRawDart (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) : P.Dart :=
  P.pairing.face (triangleCorner n w d c hc f P select hs hm hred hrad p)

lemma triangle_selected (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) :
    select (P.faceClass (triangleCorner n w d c hc f P select hs hm hred hrad p)) = true := by
  by_contra hh
  have hx := (mark_absent n w d c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
  have ht := p.2.property
  change fragmentMark n w d c hc f P select p.1 p.2.val.1 p.2.val.2 = .triangle at ht
  rw [hx] at ht
  cases ht

lemma triangle_raw_index (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) :
    ∃ g o, P.index (triangleRawDart n w d c hc f P select hs hm hred hrad p) =
      .inr ⟨.inl g,o,(1 : Fin 3)⟩ := by
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  have he := hm.commute ⟨p.2.val.2.val,by rw [hx]; rfl⟩
  change P.index (P.pairing.face p.2.val.2.val) =
    (walkFrozenTarget n w d c hc f).next (P.index p.2.val.2.val) at he
  refine ⟨g,o,?_⟩
  change P.index (P.pairing.face p.2.val.2.val) = _
  rw [he,hx]
  cases o <;> rfl

lemma triangleRawDart_injective : Function.Injective
    (triangleRawDart n w d c hc f P select hs hm hred hrad) := by
  intro p q h
  have hh := apexCorner_injective n w d c hc f P select
    (a₁ := ⟨p.1,p.2.val⟩) (a₂ := ⟨q.1,q.2.val⟩) (P.pairing.face.injective h)
  rcases p with ⟨b,x⟩; rcases q with ⟨a,y⟩
  have hb : b = a := congrArg Sigma.fst hh
  subst a
  have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

lemma allTriangleIndex_card :
    Fintype.card (AllTriangleIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTriangleIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

abbrev SelectedTriangleFace := {F : P.Face // select F = true ∧
  ∃ g : FanTriangle n w, P.faceKind F = .inr (.inl g)}
noncomputable instance : Fintype (SelectedTriangleFace n w d c hc f P select) := Fintype.ofFinite _

def triangleFace (p : AllTriangleIndex n w d c hc f P select hs hm hred hrad) :
    SelectedTriangleFace n w d c hc f P select := by
  refine ⟨P.faceClass (triangleCorner n w d c hc f P select hs hm hred hrad p),
    triangle_selected n w d c hc f P select hs hm hred hrad p,?_⟩
  obtain ⟨g,o,hx⟩ := mark_triangle_corner n w d c hc f P select p.1 p.2.val.1 p.2.val.2 p.2.property
  refine ⟨g,?_⟩
  change walkKind n w d (P.index p.2.val.2.val) = _
  rw [hx]
  rfl

lemma triangleFace_surjective : Function.Surjective
    (triangleFace n w d c hc f P select hs hm hred hrad) := by
  intro F
  obtain ⟨g,hg⟩ := F.property.2
  have ho := P.faceClass_out F.val
  have hg' : walkKind n w d (P.index F.val.out) = .inr (.inl g) := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact hg
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin 3), P.index F.val.out = .inr ⟨.inl g,o,i⟩ := by
    cases h : P.index F.val.out with
    | inl x => rw [h] at hg'; cases hg'
    | inr s =>
      rcases s with ⟨k,o,i⟩
      have hk : k = .inl g := Sum.inr.inj (by simpa only [h,walkKind] using hg')
      subst k
      exact ⟨o,i,rfl⟩
  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d c hc f P hm hi (if o then (0 : Fin 3) else (2 : Fin 3))
  have hface : P.faceClass y = F.val := ((P.faceClass_eq).mpr hy).symm.trans ho
  have hsel : select (P.faceClass y) = true := by rw [hface]; exact F.property.1
  have hstart : start n w (walkLabel n w d (P.index y)) = .inr g.1 := by
    change P.index y = frozenCorner n w d g o at he
    rw [he,frozenCorner_label]
    cases o <;> rfl
  let z := apexInstanceAt n w d c hc f P select g.1 y hsel hstart
  let x : P.Link z.val := ⟨y,rfl⟩
  have hnot : ¬∃ a e, P.index y = .inl (a,e) := by rw [he]; simp
  have hmark : fragmentMark n w d c hc f P select g.1 z x = .triangle := by
    unfold fragmentMark
    rw [dite_eq_left hsel,dite_eq_right hnot]
  refine ⟨⟨g.1,⟨⟨z,x⟩,hmark⟩⟩,?_⟩
  exact Subtype.ext hface

lemma selectedTriangles_le :
    Fintype.card (SelectedTriangleFace n w d c hc f P select) ≤
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d c hc f P select hs hm hred hrad]
  exact Fintype.card_le_of_surjective _ (triangleFace_surjective n w d c hc f P select hs hm hred hrad)

lemma triangleFace_injective (hb : P.NoBigon) : Function.Injective
    (triangleFace n w d c hc f P select hs hm hred hrad) := by
  intro p q he
  apply triangleRawDart_injective n w d c hc f P select hs hm hred hrad
  have hface := congrArg Subtype.val he
  change P.faceClass p.2.val.2.val = P.faceClass q.2.val.2.val at hface
  have hf : P.faceClass (triangleRawDart n w d c hc f P select hs hm hred hrad p) =
      P.faceClass (triangleRawDart n w d c hc f P select hs hm hred hrad q) := by
    simpa only [triangleRawDart,P.faceClass_apply] using hface
  obtain ⟨g,o,hp⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad p
  obtain ⟨g',o',hq⟩ := triangle_raw_index n w d c hc f P select hs hm hred hrad q
  have hk := congrArg P.faceKind hf
  change walkKind n w d (P.index (triangleRawDart n w d c hc f P select hs hm hred hrad p)) =
    walkKind n w d (P.index (triangleRawDart n w d c hc f P select hs hm hred hrad q)) at hk
  rw [hp,hq] at hk
  have hg : g = g' := Sum.inl.inj (Sum.inr.inj hk)
  apply raw_position_once_per_face n w d c hc f P hs hb hm (P.faceClass_eq.mp hf)
  · rw [hp]; cases o <;> rfl
  · rw [hq]; cases o' <;> rfl
  · rw [hp,hq,hg]; rfl

lemma selectedTriangles_eq (hb : P.NoBigon) :
    Fintype.card (SelectedTriangleFace n w d c hc f P select) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles := by
  rw [← allTriangleIndex_card n w d c hc f P select hs hm hred hrad]
  exact (Fintype.card_congr (Equiv.ofBijective _
    ⟨triangleFace_injective n w d c hc f P select hs hm hred hrad hb,
     triangleFace_surjective n w d c hc f P select hs hm hred hrad⟩)).symm

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkPayment
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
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
variable (select : P.Face → Bool)

lemma top_exceptional_incoming {x : P.Dart} {a : Top n w} {e : MacroGraph.graph.Dart}
    (hx : P.index x = .inl (a,e))
    (ha : isApex n w (start n w (walkLabel n w d (P.index x))) = true)
    (hl : dartPart n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x))) = false) :
    P.index (P.pairing.face⁻¹ x) = .inl (a,exceptionalMacro.symm) := by
  obtain ⟨k,hk⟩ := same_top_face n w d c hc f P hx
    (sameCycle_inv.mp (SameCycle.rfl.apply_right))
  have hei : walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)) =
      rev n w (walkLabel n w d (P.index (P.pairing.face⁻¹ x))) := by
    rw [walk_vertex_inverse]
    exact P.paired _
  have hax : isApex n w (start n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ x)))) = true :=
    (walk_apex_previous n w d c hc f P x).trans ha
  rw [hei,hk] at hl hax
  have hlab : macroStep n w a k.symm.adj = rev n w (macroStep n w a k.adj) :=
    macroStep_reverse n w a k.adj
  have he : k.symm = exceptionalMacro := macro_exceptional_port n w a k.symm
    (by rw [hlab]; exact hax)
    (by rw [hlab]; exact hl)
  have hh : k = exceptionalMacro.symm := congrArg SimpleGraph.Dart.symm he
  rw [hk,hh]

variable (hs : P.Simple) (hb : P.NoBigon)
  (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllPaymentIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).PaymentIndex

abbrev paymentCorner (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) := p.2.val.1.2.val
abbrev paymentBool (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) := p.2.val.2

def paymentRawDart (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) : P.Dart :=
  if paymentBool n w d c hc f P select hs hm hred hrad p then
    P.pairing.face (paymentCorner n w d c hc f P select hs hm hred hrad p)
  else P.pairing.face⁻¹ (P.pairing.face⁻¹ (paymentCorner n w d c hc f P select hs hm hred hrad p))

include hb in
lemma payment_raw_index (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) :
    ∃ a, P.index (paymentRawDart n w d c hc f P select hs hm hred hrad p) =
      .inl (a,if paymentBool n w d c hc f P select hs hm hred hrad p then looseMacro else looseMacro.symm) := by
  obtain ⟨F,hF⟩ := p.2.property.1
  obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  let a := selectedOccurrence n w d c hc f P select p.1 F
  refine ⟨a,?_⟩
  have ha := instance_apex n w d c hc f P select p.1 p.2.val.1.1 p.2.val.1.2
  have hl := p.2.property.2
  cases ho : paymentBool n w d c hc f P select hs hm hred hrad p
  · have hl' : dartPart n w (walkLabel n w d (P.index (P.pairing.vertex⁻¹ p.2.val.1.2.val))) = false := by
      simpa only [indexedFanData,ho,Bool.false_eq_true,↓reduceIte,P.linkNext_val] using hl
    have hx := top_exceptional_incoming n w d c hc f P he ha hl'
    simpa only [paymentRawDart,ho,Bool.false_eq_true,↓reduceIte] using
      exceptional_previous n w d c hc f P hs hb hx
  · have hl' : dartPart n w (macroStep n w a e.adj) = false := by
      simpa only [indexedFanData,ho,↓reduceIte,he,walkLabel] using hl
    have hh : e = exceptionalMacro := macro_exceptional_port n w a e
      (by simpa only [he,walkLabel] using ha) hl'
    have hx : P.index p.2.val.1.2.val = .inl (a,exceptionalMacro) := by rw [he,hh]
    simpa only [paymentRawDart,ho,↓reduceIte] using
      exceptional_next n w d c hc f P hs hb hx

lemma payment_selected (p : AllPaymentIndex n w d c hc f P select hs hm hred hrad) :
    select (P.faceClass (paymentRawDart n w d c hc f P select hs hm hred hrad p)) = true := by
  obtain ⟨F,hF⟩ := p.2.property.1
  have hf := mark_top_face n w d c hc f P select p.1 p.2.val.1.1 p.2.val.1.2 F hF
  have hx : select (P.faceClass p.2.val.1.2.val) = true := by rw [← hf]; exact F.property.1
  unfold paymentRawDart
  split_ifs <;> simpa only [P.faceClass_apply,P.faceClass_previous] using hx

lemma payment_param_injective : Function.Injective (fun p : AllPaymentIndex n w d c hc f P select hs hm hred hrad =>
    (paymentCorner n w d c hc f P select hs hm hred hrad p,paymentBool n w d c hc f P select hs hm hred hrad p)) := by
  rintro ⟨b,⟨⟨⟨z,x⟩,o⟩,hp⟩⟩ ⟨a,⟨⟨⟨y,k⟩,q⟩,hq⟩⟩ hh
  obtain ⟨hx,ho⟩ := Prod.mk.inj hh
  have hv := apexCorner_injective n w d c hc f P select (a₁ := ⟨b,z,x⟩) (a₂ := ⟨a,y,k⟩) hx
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
    (paymentRawDart n w d c hc f P select hs hm hred hrad) := by
  intro p q he
  apply payment_param_injective n w d c hc f P select hs hm hred hrad
  have ho : paymentBool n w d c hc f P select hs hm hred hrad p =
      paymentBool n w d c hc f P select hs hm hred hrad q := by
    obtain ⟨a,ha⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad p
    obtain ⟨b,hb⟩ := payment_raw_index n w d c hc f P select hs hb hm hred hrad q
    have hh := congrArg P.index he
    rw [ha,hb] at hh
    have hh' := congrArg (fun t : Top n w × MacroGraph.graph.Dart => t.2.fst) (Sum.inl.inj hh)
    cases hp : paymentBool n w d c hc f P select hs hm hred hrad p <;>
      cases hq : paymentBool n w d c hc f P select hs hm hred hrad q <;>
      simp only [hp,hq,Bool.false_eq_true,↓reduceIte] at hh' ⊢
    all_goals cases hh'
  refine Prod.ext ?_ ho
  unfold paymentRawDart at he
  rw [ho] at he
  split_ifs at he
  · exact P.pairing.face.injective he
  · exact (P.pairing.face⁻¹).injective ((P.pairing.face⁻¹).injective he)

lemma allPaymentIndex_card :
    Fintype.card (AllPaymentIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natPaymentIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FrozenFaceSide
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))

include hm in
lemma frozenFaceSide_exists (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ y, P.faceClass y = F.val ∧ ∃ o, P.index y = .inr ⟨k,o,j⟩ := by
  have ho := P.faceClass_out F.val
  have hk : walkKind n w d (P.index F.val.out) = .inr k := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [ho]
    exact F.property.2
  obtain ⟨o,i,hi⟩ : ∃ (o : Bool) (i : Fin ((frozenBoundary n w d).size k)),
      P.index F.val.out = .inr ⟨k,o,i⟩ := by
    cases h : P.index F.val.out with
    | inl a => rw [h] at hk; cases hk
    | inr s =>
      rcases s with ⟨k',o,i⟩
      have hh : k' = k := Sum.inr.inj (by simpa only [h,walkKind] using hk)
      subst k'
      exact ⟨o,i,rfl⟩
  obtain ⟨y,hy,he⟩ := frozen_side_exists n w d c hc f P hm hi j
  exact ⟨y,((P.faceClass_eq).mpr hy).symm.trans ho,o,he⟩

def frozenFaceDart (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) : P.Dart :=
  (frozenFaceSide_exists n w d c hc f P select hm k F j).choose
lemma frozenFaceDart_face (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    P.faceClass (frozenFaceDart n w d c hc f P select hm k F j) = F.val :=
  (frozenFaceSide_exists n w d c hc f P select hm k F j).choose_spec.1
lemma frozenFaceDart_index (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    ∃ o, P.index (frozenFaceDart n w d c hc f P select hm k F j) = .inr ⟨k,o,j⟩ :=
  (frozenFaceSide_exists n w d c hc f P select hm k F j).choose_spec.2
lemma frozenFaceDart_selected (k : FrozenCell n w d)
    (F : KindFace n w d c hc f P select (.inr k)) (j : Fin ((frozenBoundary n w d).size k)) :
    select (P.faceClass (frozenFaceDart n w d c hc f P select hm k F j)) = true := by
  rw [frozenFaceDart_face]
  exact F.property.1

lemma frozenFaceDart_injective (k : FrozenCell n w d) : Function.Injective
    (fun p : KindFace n w d c hc f P select (.inr k) × Fin ((frozenBoundary n w d).size k) =>
      frozenFaceDart n w d c hc f P select hm k p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    have hf := congrArg P.faceClass h
    simpa only [frozenFaceDart_face] using hf
  · obtain ⟨o,ho⟩ := frozenFaceDart_index n w d c hc f P select hm k p.1 p.2
    obtain ⟨o',ho'⟩ := frozenFaceDart_index n w d c hc f P select hm k q.1 q.2
    have hh := congrArg P.index h
    rw [ho,ho'] at hh
    have he : (o, p.2) = (o', q.2) := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hh)).2
    exact congrArg (fun t : Bool × Fin ((frozenBoundary n w d).size k) => t.2) he

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkTopTurns
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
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

/-- Actual source-face cardinal bound, not an assumed macro polygon. -/
lemma top_face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (x : P.Dart) (a : Top n w) (e : MacroGraph.graph.Dart) (hx : P.index x = .inl (a,e)) :
    3 ≤ Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y ∧
      isApex n w (start n w (walkLabel n w d (P.index y))) = true} := by
  let I := {y : P.Dart // P.pairing.face.SameCycle x y}
  let R := mappedMacroPolygon n w d c hc f P hs hb x a e hx
  let b : Fin R.n ≃ I := (Fintype.equivFin I).symm
  let j (y : I) : MacroGraph.graph.Dart := (same_top_face n w d c hc f P hx y.property).choose
  have hj (y : I) : P.index y.val = .inl (a,j y) :=
    (same_top_face n w d c hc f P hx y.property).choose_spec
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
      isApex n w (start n w (walkLabel n w d (P.index y))) = true} := fun p =>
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
  isApex n w (start n w (walkLabel n w d (P.index x))) = true ∧
  walkFree n w d (walkKind n w d (P.index x)) = true}
noncomputable instance : Fintype (TopTurnDart n w d c hc f P select) := Fintype.ofFinite _

abbrev FaceApexDart (F : SelectedTopFace n w d c hc f P select) :=
  {x : P.Dart // P.faceClass x = F.val ∧ isApex n w (start n w (walkLabel n w d (P.index x))) = true}
noncomputable instance (F : SelectedTopFace n w d c hc f P select) :
    Fintype (FaceApexDart n w d c hc f P select F) := Fintype.ofFinite _

lemma face_apex_card_ge (hs : P.Simple) (hb : P.NoBigon)
    (F : SelectedTopFace n w d c hc f P select) :
    3 ≤ Fintype.card (FaceApexDart n w d c hc f P select F) := by
  obtain ⟨a,ha⟩ := F.property.2
  have hk : walkKind n w d (P.index F.val.out) = .inl a := by
    change P.faceKind (P.faceClass F.val.out) = _
    rw [P.faceClass_out]; exact ha
  obtain ⟨e,he⟩ : ∃ e, P.index F.val.out = .inl (a,e) := by
    cases ht : P.index F.val.out with
    | inl s =>
      rw [ht] at hk
      exact ⟨s.2,congrArg Sum.inl (Prod.ext (Sum.inl.inj hk) rfl)⟩
    | inr s => rw [ht] at hk; cases hk
  have h := top_face_apex_card_ge n w d c hc f P hs hb F.val.out a e he
  convert h using 1
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.faceClass_eq,P.faceClass_out]
  exact and_congr eq_comm Iff.rfl

/-- The bound `sum d_z >= 3 T` at the actual selected top faces. The following
apex transport identifies these darts with the indexed fan-turn counts. -/
lemma selected_top_turns_ge (hs : P.Simple) (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤
      Fintype.card (TopTurnDart n w d c hc f P select) := by
  let I := Σ F : SelectedTopFace n w d c hc f P select, FaceApexDart n w d c hc f P select F
  let g : I → TopTurnDart n w d c hc f P select := fun p => ⟨p.2.val,by
    refine ⟨?_,p.2.property.2,?_⟩
    · rw [p.2.property.1]; exact p.1.property.1
    · have hk : walkKind n w d (P.index p.2.val) = .inl (faceOccurrence n w d c hc f P select p.1) := by
        change P.faceKind (P.faceClass p.2.val) = _
        rw [p.2.property.1]; exact faceOccurrence_kind n w d c hc f P select p.1
      rw [hk]; rfl⟩
  have hg : Function.Injective g := by
    rintro ⟨F,x⟩ ⟨G,y⟩ h
    have hv : x.val = y.val := congrArg Subtype.val h
    have hf : F = G := Subtype.ext (x.property.1.symm.trans ((congrArg P.faceClass hv).trans y.property.1))
    subst G
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun F _ => face_apex_card_ge n w d c hc f P select hs hb F)
  have hh' : 3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤ Fintype.card I := by
    rw [Fintype.card_sigma]
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm] using hh
  exact hh'.trans (Fintype.card_le_of_injective g hg)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkTurnTransport
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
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
variable (select : P.Face → Bool)


variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

abbrev AllTurnIndex := Σ b : Fan n w,
  (indexedFanData n w d c hc f P select b hs hm hred hrad).TurnIndex

def allTurnDart (p : AllTurnIndex n w d c hc f P select hs hm hred hrad) :
    TopTurnDart n w d c hc f P select := by
  refine ⟨p.2.val.2.val,?_,instance_apex n w d c hc f P select p.1 p.2.val.1 p.2.val.2,?_⟩
  · by_contra hh
    have he := (mark_absent n w d c hc f P select p.1 p.2.val.1 p.2.val.2).mpr hh
    obtain ⟨F,hF⟩ := p.2.property
    change fragmentMark n w d c hc f P select p.1 p.2.val.1 p.2.val.2 = .top F at hF
    rw [he] at hF
    cases hF
  · obtain ⟨F,hF⟩ := p.2.property
    obtain ⟨e,he⟩ := mark_top_index n w d c hc f P select p.1 p.2.val.1 p.2.val.2 F hF
    rw [he]; rfl

lemma allTurnDart_surjective : Function.Surjective
    (allTurnDart n w d c hc f P select hs hm hred hrad) := by
  intro x
  obtain ⟨b,hb⟩ : ∃ b, start n w (walkLabel n w d (P.index x.val)) = .inr b := by
    cases he : start n w (walkLabel n w d (P.index x.val)) with
    | inl a => have hh := x.property.2.1; rw [he] at hh; cases hh
    | inr b => exact ⟨b,rfl⟩
  let z := apexInstanceAt n w d c hc f P select b x.val x.property.1 hb
  let y : P.Link z.val := ⟨x.val,rfl⟩
  have ht : ∃ a e, P.index x.val = .inl (a,e) := by
    cases he : P.index x.val with
    | inl s => exact ⟨s.1,s.2,rfl⟩
    | inr s => have hh := x.property.2.2; rw [he] at hh; cases hh
  have hmark : ∃ F, fragmentMark n w d c hc f P select b z y = .top F := by
    unfold fragmentMark
    exact ⟨_,by rw [dite_eq_left x.property.1,dite_eq_left ht]⟩
  exact ⟨⟨b,⟨⟨z,y⟩,hmark⟩⟩,Subtype.ext rfl⟩

lemma allTurnIndex_card :
    Fintype.card (AllTurnIndex n w d c hc f P select hs hm hred hrad) =
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).turns := by
  rw [← Nat.card_eq_fintype_card]
  exact FanLink.IndexedFanData.family_natTurnIndex_card
    (fun b => indexedFanData n w d c hc f P select b hs hm hred hrad)

/-- All selected top apex darts are really fan turns. Together with the
actual macro cycle bound this supplies the source `sum d_z >= 3T`. -/
theorem actual_turns_ge (hb : P.NoBigon) :
    3 * Fintype.card (SelectedTopFace n w d c hc f P select) ≤
      ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).turns := by
  have h1 := selected_top_turns_ge n w d c hc f P select hs hb
  have h2 := Fintype.card_le_of_surjective _
    (allTurnDart_surjective n w d c hc f P select hs hm hred hrad)
  exact h1.trans (h2.trans_eq (allTurnIndex_card n w d c hc f P select hs hm hred hrad))

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end
