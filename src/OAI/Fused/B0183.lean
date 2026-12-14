-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0064
import OAI.Fused.B0163
import OAI.Fused.B0011
import OAI.Fused.B0140
import OAI.Fused.B0112
import OAI.Fused.B0165
import OAI.Fused.B0142
import OAI.Fused.B0141

-- SOURCE OAI.Geometry.HyperbolicGroups.WordPicture
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable {A : Type u}

def invLetter (a : A × Bool) : A × Bool := (a.1,!a.2)
@[simp] lemma invLetter_invLetter (a : A × Bool) : invLetter (invLetter a) = a := by
  rcases a with ⟨a,b⟩; cases b <;> rfl

def SymmetricRelator (R : Set (Word A)) (w : Word A) : Prop :=
  w ∈ R ∨ FreeGroup.invRev w ∈ R

lemma symmetricRelator_inv {R : Set (Word A)} {w : Word A} (h : SymmetricRelator R w) :
    SymmetricRelator R (FreeGroup.invRev w) := by
  rcases h with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- Finite, genuinely genus-zero van Kampen side-pairings, with a literal
outside word and enumerated indexed relator boundaries on every interior
face. There is no disk-existence or isoperimetric field. -/
structure WordPicture (R : Set (Word A)) (w : Word A) where
  Dart : Type
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  genusZero : pairing.GenusZero
  label : Dart → A × Bool
  paired : ∀ x, label (pairing.edge x) = invLetter (label x)
  outside : List Dart
  boundary : IsBoundary pairing.face outside
  word : outside.map label = w
  interior : ∀ x, x ∉ outside → ∃ xs : List Dart,
    IsBoundary pairing.face xs ∧ x ∈ xs ∧ SymmetricRelator R (xs.map label)
attribute [instance] WordPicture.finite WordPicture.decEq

namespace WordPicture
variable {R : Set (Word A)} {w : Word A} (P : WordPicture R w)

lemma respects : P.pairing.Respects P.label (fun _ => ()) invLetter :=
  ⟨fun _ => rfl,P.paired⟩

def mirror : WordPicture R (FreeGroup.invRev w) where
  Dart := P.Dart
  pairing := P.pairing.mirror
  genusZero := P.pairing.mirror_genusZero P.genusZero
  label := invLetter ∘ P.label
  paired := fun x => by
    change invLetter (P.label (P.pairing.edge x)) = invLetter (invLetter (P.label x))
    rw [P.paired]
  outside := P.outside.reverse
  boundary := P.boundary.reverse
  word := by
    simp only [List.map_reverse,List.map_map,← P.word,FreeGroup.invRev]
    rfl
  interior := by
    intro x hx
    have hx' : x ∉ P.outside := by simpa using hx
    obtain ⟨xs,hs,hm,hr⟩ := P.interior x hx'
    refine ⟨xs.reverse,hs.reverse,by simpa using hm,?_⟩
    convert symmetricRelator_inv hr using 1
    simp only [List.map_reverse,List.map_map,FreeGroup.invRev]
    rfl

/-- No faces are required to fill the empty word. -/
def empty (R : Set (Word A)) : WordPicture R [] where
  Dart := PEmpty
  pairing := {
    face := 1
    edge := 1
    edge_sq := one_mul _
    edge_ne := fun x => PEmpty.elim x }
  genusZero := by
    simp only [PictureMap.GenusZero,PictureMap.euler,PictureMap.vertex,
      cycles,defect,Fintype.card_pempty,one_mul,support_one,Finset.card_empty,
      cycleType_one,Multiset.card_zero,Nat.cast_zero,sub_zero,add_zero,Int.zero_ediv,
      zero_eq_mul]
    right
    norm_cast
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun x => Quotient.inductionOn x (fun x => PEmpty.elim x)⟩
  label := PEmpty.elim
  paired := fun x => PEmpty.elim x
  outside := []
  boundary := ⟨by simp,fun _ h => False.elim (List.not_mem_nil h)⟩
  word := rfl
  interior := fun x => PEmpty.elim x

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureBase
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

lemma finRange_boundary (n : ℕ) : IsBoundary (finRotate n) (List.finRange n) := by
  refine ⟨List.nodup_finRange n,?_⟩
  intro x _
  let : NeZero n := x.neZero
  have hi : x.val < (List.finRange n).length := by simp
  have hh := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n) x.val hi
  simp only [List.length_finRange,List.getElem_finRange] at hh
  have he : (List.finRange n).formPerm x = ⟨(x.val+1)%n,Nat.mod_lt _ (NeZero.pos n)⟩ := hh
  rw [he,finRotate_apply]
  apply Fin.ext
  change (x.val + 1 % n) % n = (x.val + 1) % n
  exact Nat.add_mod_mod _ _ _

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture

/-- The two sides of a genuine relator disk and its distinguished exterior.
Every side is separately indexed, even when its letter is repeated. -/
def polygon (hw : w ∈ R) (hne : w ≠ []) : WordPicture R w where
  Dart := Bool × Fin w.length
  pairing := PolygonSphere.pairing (finRotate w.length)
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,List.length_pos_iff.mpr hne⟩
  label := fun x => if x.1 then w[x.2.val] else invLetter w[x.2.val]
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange w.length).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.map_getElem_finRange w
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange w.length).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · have he : List.map (fun x : Bool × Fin w.length => if x.1 then w[x.2.val] else invLetter w[x.2.val])
            ((List.finRange w.length).reverse.map (fun i => (false,i))) = FreeGroup.invRev w := by
          simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
          change ((List.finRange w.length).map (invLetter ∘ fun i => w[i.val])).reverse = _
          rw [← List.map_map,List.map_getElem_finRange]
          rfl
        rw [he]
        exact Or.inr (by simpa using hw)

lemma of_relator (hw : w ∈ R) : Nonempty (WordPicture R w) := by
  by_cases h : w = []
  · subst w; exact ⟨empty R⟩
  · exact ⟨polygon hw h⟩

/-- A freely canceling pair is the boundary of a single thickened edge,
with no interior cell. -/
def freePair (R : Set (Word A)) (a : A × Bool) : WordPicture R [a,invLetter a] where
  Dart := Bool
  pairing := {
    face := swap false true
    edge := swap false true
    edge_sq := swap_mul_self _ _
    edge_ne := by intro b; cases b <;> decide }
  genusZero := by
    let M : PictureMap Bool := {
      face := swap false true
      edge := swap false true
      edge_sq := swap_mul_self _ _
      edge_ne := by intro b; cases b <;> decide }
    change M.GenusZero
    have hc : ∀ x y, M.components x y := by
      intro x y
      cases x <;> cases y
      · exact M.components.refl' _
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := false)).apply_right
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := true)).apply_right
      · exact M.components.refl' _
    let : Subsingleton (Quotient M.components) := ⟨by
      intro x y
      induction x,y using Quotient.inductionOn₂ with
      | h x y => exact Quotient.sound (hc x y)⟩
    have hd : Nat.card (Quotient M.components) = 1 := Nat.card_unique
    change M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)
    rw [hd]
    norm_num [M,PictureMap.euler,PictureMap.vertex,cycles,defect]
    rw [isSwap_iff_cycleType.mp (show (swap false true).IsSwap from ⟨false,true,by decide,rfl⟩)]
    norm_num
  label := fun b => if b then invLetter a else a
  paired := by
    intro b
    cases b <;> simp [invLetter_invLetter]
  outside := [false,true]
  boundary := ⟨by simp,fun _ _ => rfl⟩
  word := rfl
  interior := by intro b hb; cases b <;> exact False.elim (hb (by simp))

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureAppend
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs ys : List D}
lemma splice_nonempty (hx : IsBoundary f xs) (hy : IsBoundary f ys)
    (hxn : xs ≠ []) (hyn : ys ≠ []) (hd : ∀ x ∈ xs, x ∉ ys) :
    IsBoundary (f * swap (xs.getLast hxn) (ys.getLast hyn)) (xs++ys) := by
  obtain ⟨b,r,rfl⟩ := List.exists_cons_of_ne_nil hyn
  have h := splice_append (l := xs.dropLast) (a := xs.getLast hxn)
    (by simpa only [List.dropLast_append_getLast] using hx) hy
    (by simpa only [List.dropLast_append_getLast] using hd)
  simpa only [List.dropLast_append_getLast] using h
lemma splice_away (hx : IsBoundary f xs) {a b : D} (ha : a ∉ xs) (hb : b ∉ xs) :
    IsBoundary (f * swap a b) xs := by
  refine ⟨hx.nodup,?_⟩
  intro x hm
  have hxa : x ≠ a := fun h => ha (h ▸ hm)
  have hxb : x ≠ b := fun h => hb (h ▸ hm)
  rw [mul_apply,swap_apply_of_ne_of_ne hxa hxb]
  exact hx.turn x hm
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {u v : Word A}
namespace WordPicture
variable (P : WordPicture R u) (Q : WordPicture R v)

/-- Literal concatenation by a genus-zero connected sum at exterior corners. -/
def appendNonempty (hp : P.outside ≠ []) (hq : Q.outside ≠ []) : WordPicture R (u++v) where
  Dart := P.Dart ⊕ Q.Dart
  pairing := (P.pairing.sum Q.pairing).splice
    (Sum.inl (P.outside.getLast hp)) (Sum.inr (Q.outside.getLast hq))
  genusZero := (P.pairing.sum Q.pairing).splice_genusZero
    (P.pairing.sum_genusZero Q.pairing P.genusZero Q.genusZero) _ _
    (P.pairing.sum_not_components Q.pairing _ _)
  label := Sum.elim P.label Q.label
  paired := by
    intro x; cases x with
    | inl x => exact P.paired x
    | inr x => exact Q.paired x
  outside := P.outside.map Sum.inl ++ Q.outside.map Sum.inr
  boundary := by
    have hp' : P.outside.map (Sum.inl (β := Q.Dart)) ≠ [] := by simpa using hp
    have hq' : Q.outside.map (Sum.inr (α := P.Dart)) ≠ [] := by simpa using hq
    have h := IsBoundary.splice_nonempty
      (P.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl))
      (Q.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl))
      hp' hq' (by simp only [List.mem_map]; rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩; cases he)
    simpa only [List.getLast_map,PictureMap.splice] using h
  word := by simp only [List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,P.word,Q.word]
  interior := by
    intro z hz
    cases z with
    | inl x =>
      have hx : x ∉ P.outside := by intro hx; exact hz (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ P.outside := by
        intro a ha hoa
        exact hx (P.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inl,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
          (by simp)
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inl] using hr
    | inr x =>
      have hx : x ∉ Q.outside := by intro hx; exact hz (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := Q.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
        intro a ha hoa
        exact hx (Q.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inr,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
          (by simp)
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inr] using hr

def append : WordPicture R (u++v) := by
  by_cases hp : P.outside = []
  · have hu : u = [] := by rw [← P.word,hp]; rfl
    simpa only [hu,List.nil_append] using Q
  by_cases hq : Q.outside = []
  · have hv : v = [] := by rw [← Q.word,hq]; rfl
    simpa only [hv,List.append_nil] using P
  exact P.appendNonempty Q hp hq
end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedWordPicture
section
namespace OAI

/-! Persistent cell identities on word pictures. Unlike a bare relator witness,
this marking remembers which actual cell each interior face uses. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*}
  {R : Set (Word E)} {w : Word E}
  (B : PolygonTarget.Boundary C (E × Bool) V) (P : WordPicture R w)

structure Indexing where
  index : P.Dart → Option B.Side
  outside : ∀ x, index x = none ↔ x ∈ P.outside
  commute : ∀ x, index (P.pairing.face x) = (index x).map B.next
  injective : ∀ {x y : P.Dart}, P.pairing.face.SameCycle x y →
    ∀ s, index x = some s → index y = some s → x = y
  label : ∀ x s, index x = some s → P.label x = B.sideLabel s

namespace Indexing
variable {B P} (I : Indexing B P)

include I in
lemma outside_face (x : P.Dart) : P.pairing.face x ∈ P.outside ↔ x ∈ P.outside := by
  rw [← I.outside, I.commute, Option.map_eq_none_iff, I.outside]

lemma commute_inv (x : P.Dart) :
    I.index (P.pairing.face⁻¹ x) = (I.index x).map B.next.symm := by
  have hh := I.commute (P.pairing.face⁻¹ x)
  simp only [Perm.inv_def,Equiv.apply_symm_apply] at hh
  rw [hh,Option.map_map]
  simp only [Function.comp_def,Perm.inv_def,Equiv.symm_apply_apply]
  cases I.index (P.pairing.face.symm x) <;> rfl

lemma reverse_prev (s : B.Side) : B.opposite (B.next⁻¹ s) = B.next (B.opposite s) := by
  have hh := congrArg B.next (B.reverse_next (B.next⁻¹ s))
  simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hh.symm

def mirror (hrev : B.rev = invLetter) : Indexing B P.mirror where
  index x := (I.index x).map B.opposite
  outside x := by
    change P.Dart at x
    change (I.index x).map B.opposite = none ↔ x ∈ P.outside.reverse
    rw [Option.map_eq_none_iff,I.outside,List.mem_reverse]
  commute x := by
    change P.Dart at x
    change (I.index (P.pairing.face⁻¹ x)).map B.opposite = _
    rw [I.commute_inv,Option.map_map,Option.map_map]
    congr 1
    funext s
    exact reverse_prev s
  injective hxy s hx hy := by
    obtain ⟨a,ha,has⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b,hb,hbs⟩ := Option.map_eq_some_iff.mp hy
    have he : a = b := B.opposite.injective (has.trans hbs.symm)
    exact I.injective (sameCycle_inv.mp hxy) a ha (he ▸ hb)
  label x s hx := by
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hx
    change invLetter (P.label x) = _
    rw [I.label x a ha,B.edge_opposite,hrev]

variable {A : Type*} [AddCommGroup A]

/-- Count one marked corner of every interior face. Exterior corners contribute
zero. This uses independent cell coefficients, not the word image. -/
def cornerWeight (weight : C → A) (s : Option B.Side) : A :=
  match s with
  | none => 0
  | some s => if s.2.2.val = 0 then B.weight weight s else 0

def chain (weight : C → A) : A := ∑ x : P.Dart, cornerWeight weight (I.index x)

lemma cornerWeight_opposite (weight : C → A) (s : Option B.Side) :
    cornerWeight weight (s.map B.opposite) = - cornerWeight weight s := by
  cases s with
  | none => exact (neg_zero).symm
  | some s =>
    rcases s with ⟨c,b,i⟩
    by_cases hi : i.val = 0 <;> cases b <;>
      simp [cornerWeight,PolygonTarget.Boundary.opposite,PolygonTarget.Boundary.weight,hi]

lemma mirror_chain (hrev : B.rev = invLetter) (weight : C → A) :
    (I.mirror hrev).chain weight = - I.chain weight := by
  change (∑ x : P.Dart, cornerWeight weight ((I.index x).map B.opposite)) = _
  simp only [cornerWeight_opposite,Finset.sum_neg_distrib,chain]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonBoundaryList
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C L V : Type*} (B : PolygonTarget.Boundary C L V)

/-- The literal positive indexed attaching word, with no quotienting of
repeated labels or cyclic starting positions. -/
def positiveSides (c : C) : List B.Side :=
  (List.finRange (B.size c)).map (fun i => ⟨c,true,i⟩)

def attachingWord (c : C) : List L := List.ofFn (B.label c)

lemma positiveSides_boundary (c : C) : IsBoundary B.next (B.positiveSides c) := by
  change IsBoundary B.next ((List.finRange (B.size c)).map (fun i => (⟨c,true,i⟩ : B.Side)))
  apply (finRange_boundary (B.size c)).map (fun i : Fin (B.size c) => (⟨c,true,i⟩ : B.Side))
  · intro x y h
    exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2) |>.2
  · intro x
    rfl

lemma positiveSides_label (c : C) : (B.positiveSides c).map B.sideLabel = B.attachingWord c := by
  simp only [positiveSides,List.map_map,sideLabel,Function.comp_def,ite_true]
  exact List.ofFn_eq_map.symm

lemma positiveSides_mem (c : C) {s : B.Side} (hs : s ∈ B.positiveSides c) :
    s.1 = c ∧ s.2.1 = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl,rfl⟩

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → L)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))

/-- A single additional outside polygon, with a separate cell index. -/
def withOutside : PolygonTarget.Boundary (C ⊕ Unit) L V where
  size := Sum.elim B.size (fun _ => ell)
  positive := by rintro (c | c); exact B.positive c; exact hell
  label := fun c => match c with | .inl c => B.label c | .inr _ => word
  start := B.start
  rev := B.rev
  inv := B.inv
  closed := by rintro (c | c) i; exact B.closed c i; exact closed i

/-- `none` marks every genuine target cell, while the two exterior
orientations remain separately identifiable. -/
def outsideTag : (B.withOutside ell hell word closed).Side → Option Bool :=
  fun s => match s.1 with | .inl _ => none | .inr _ => some s.2.1

lemma positive_inside_tag (c : C) (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inl c)) :
    B.outsideTag ell hell word closed s = none ∧
    B.outsideTag ell hell word closed ((B.withOutside ell hell word closed).opposite s) = none := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl,rfl⟩

lemma positive_outside_tag (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inr ())) :
    B.outsideTag ell hell word closed s = some true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  rfl

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureExist
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs : List D}
lemma rotate (h : IsBoundary f xs) (n : ℕ) : IsBoundary f (xs.rotate n) := by
  refine ⟨by simpa using h.nodup,?_⟩
  intro x hx
  rw [List.formPerm_rotate _ h.nodup]
  exact h.turn x (List.mem_rotate.mp hx)
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

def rotate (n : ℕ) : WordPicture R (w.rotate n) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := P.label
  paired := P.paired
  outside := P.outside.rotate n
  boundary := P.boundary.rotate n
  word := by rw [List.map_rotate,P.word]
  interior := by intro x hx; exact P.interior x (by simpa using hx)

def conjugateLetter (a : A × Bool) : WordPicture R (a::(w++[invLetter a])) := by
  have P' := (P.append (freePair R (invLetter a))).rotate (w.length+1)
  have he : (w++[invLetter a,invLetter (invLetter a)]).rotate (w.length+1) =
      a::(w++[invLetter a]) := by
    rw [invLetter_invLetter]
    have hh := List.rotate_append_length_eq (w++[invLetter a]) [a]
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using hh
  rw [he] at P'
  exact P'

def conjugate (q : Word A) : WordPicture R (q++w++FreeGroup.invRev q) := by
  induction q with
  | nil => simpa using P
  | cons a q ih =>
    have h := ih.conjugateLetter a
    rw [FreeGroup.invRev_cons,show FreeGroup.invRev [a] = [invLetter a] from rfl]
    simpa only [List.cons_append,List.append_assoc] using h
end WordPicture

/-- Elements represented by actual finite genus-zero diagrams. The subgroup
and its normality are proved by gluing, reflecting and attaching a whisker. -/
def pictureSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier g := ∃ w, FreeGroup.mk w = g ∧ Nonempty (WordPicture R w)
  one_mem' := ⟨[],rfl,⟨WordPicture.empty R⟩⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,⟨P⟩⟩ ⟨v,rfl,⟨Q⟩⟩
    exact ⟨u++v,rfl,⟨P.append Q⟩⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,⟨P⟩⟩
    exact ⟨FreeGroup.invRev u,rfl,⟨P.mirror⟩⟩

instance (R : Set (Word A)) : (pictureSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,⟨P⟩⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,⟨P.conjugate q⟩⟩

/-- Van Kampen realization at the freely represented boundary level: every
null element has an actual finite genus-zero side-pairing with only the
specified relator faces. The next literal-boundary step is free folding. -/
theorem picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ v, FreeGroup.mk v = FreeGroup.mk w ∧ Nonempty (WordPicture R v) := by
  apply (Subgroup.normalClosure_le_normal (N := pictureSubgroup R) ?_) (PresentedGroup.mk_eq_one_iff.mp h)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,rfl,WordPicture.of_relator hv⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureAppend
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {u v : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V}
  {P : WordPicture R u} {Q : WordPicture R v}
namespace Indexing
variable (I : Indexing B P) (J : Indexing B Q)
  (hp : P.outside ≠ []) (hq : Q.outside ≠ [])

lemma append_left_boundary {x : P.Dart} (hx : x ∉ P.outside) :
    ∃ xs : List P.Dart, IsBoundary P.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inl) := by
  obtain ⟨xs,hs,hxm,_⟩ := P.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ P.outside := by
    intro a ha hoa
    exact hx (P.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
    (by simp)

lemma append_right_boundary {x : Q.Dart} (hx : x ∉ Q.outside) :
    ∃ xs : List Q.Dart, IsBoundary Q.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inr) := by
  obtain ⟨xs,hs,hxm,_⟩ := Q.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
    intro a ha hoa
    exact hx (Q.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
    (by simp)
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))

def appendNonempty : Indexing B (P.appendNonempty Q hp hq) where
  index := Sum.elim I.index J.index
  outside x := by
    change P.Dart ⊕ Q.Dart at x
    change Sum.elim I.index J.index x = none ↔
      x ∈ P.outside.map Sum.inl ++ Q.outside.map Sum.inr
    have hmem {α β : Type} (xs : List α) (ys : List β) (z : α ⊕ β) :
        Sum.elim (fun x => x ∈ xs) (fun y => y ∈ ys) z ↔
          z ∈ xs.map Sum.inl ++ ys.map Sum.inr := by
      cases z <;> simp
    cases x with
    | inl x => exact (I.outside x).trans (hmem P.outside Q.outside (.inl x))
    | inr x => exact (J.outside x).trans (hmem P.outside Q.outside (.inr x))
  commute x := by
    change P.Dart ⊕ Q.Dart at x
    let j := Sum.elim I.index J.index
    let a : P.Dart ⊕ Q.Dart := .inl (P.outside.getLast hp)
    let b : P.Dart ⊕ Q.Dart := .inr (Q.outside.getLast hq)
    have ha : j a = none := (I.outside _).mpr (List.getLast_mem hp)
    have hb : j b = none := (J.outside _).mpr (List.getLast_mem hq)
    have hs : j (swap a b x) = j x := by
      by_cases hxa : x = a
      · subst x; rw [swap_apply_left,ha,hb]
      by_cases hxb : x = b
      · subst x; rw [swap_apply_right,ha,hb]
      rw [swap_apply_of_ne_of_ne hxa hxb]
    have hc : ∀ z, j ((P.pairing.sum Q.pairing).face z) = (j z).map B.next := by
      intro z; cases z with
      | inl z => exact I.commute z
      | inr z => exact J.commute z
    exact (hc (swap a b x)).trans (congrArg (Option.map B.next) hs)
  injective := by
    intro x y hxy s hx hy
    change P.Dart ⊕ Q.Dart at x y
    cases x with
    | inl x =>
      have hxo : x ∉ P.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((I.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_left_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inl (I.injective (hs.sameCycle hxm hy') s hx hy)
    | inr x =>
      have hxo : x ∉ Q.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((J.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_right_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inr (J.injective (hs.sameCycle hxm hy') s hx hy)
  label x s hx := by
    cases x with
    | inl x => exact I.label x s hx
    | inr x => exact J.label x s hx

variable {A : Type*} [AddCommGroup A]
lemma append_chain (weight : C → A) :
    (I.appendNonempty J hp hq).chain weight = I.chain weight + J.chain weight := by
  change (∑ x : P.Dart ⊕ Q.Dart, cornerWeight weight (Sum.elim I.index J.index x)) = _
  rw [Fintype.sum_sum_type]
  rfl

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureBasic
section
namespace OAI

/-! Exact cell disks, free spurs and cyclic basepoint changes with persistent
cell-side identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {w : Word E} {B : PolygonTarget.Boundary C (E × Bool) V}

namespace Indexing

def empty (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) :
    Indexing B (WordPicture.empty R) where
  index := PEmpty.elim
  outside := fun x => PEmpty.elim x
  commute := fun x => PEmpty.elim x
  injective := fun {x} => PEmpty.elim x
  label := fun x => PEmpty.elim x

lemma empty_chain (weight : C → A) : (empty B R).chain weight = 0 := by
  change (∑ x : PEmpty, cornerWeight (B := B) weight (PEmpty.elim x)) = 0
  exact Finset.sum_eq_zero (fun x _ => PEmpty.elim x)

def freePair (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) (a : E × Bool) :
    Indexing B (WordPicture.freePair R a) where
  index _ := none
  outside x := by
    change Bool at x
    change (none : Option B.Side) = none ↔ x ∈ ([false,true] : List Bool)
    refine iff_of_true rfl ?_
    cases x with
    | false => exact List.mem_cons_self
    | true => exact List.mem_cons_of_mem _ List.mem_cons_self
  commute _ := rfl
  injective := by intros; contradiction
  label := by intros; contradiction

lemma freePair_chain (weight : C → A) (a : E × Bool) : (freePair B R a).chain weight = 0 := by
  simp [chain,freePair,cornerWeight]

def rotate {P : WordPicture R w} (I : Indexing B P) (k : ℕ) : Indexing B (P.rotate k) where
  index := I.index
  outside x := by
    change P.Dart at x
    exact (I.outside x).trans List.mem_rotate.symm
  commute := I.commute
  injective := I.injective
  label := I.label

lemma rotate_chain {P : WordPicture R w} (I : Indexing B P) (weight : C → A) (k : ℕ) :
    (I.rotate k).chain weight = I.chain weight := rfl
end Indexing

variable (B) (hrev : B.rev = invLetter) (c : C)
/-- The literal indicated cell, not a reselected word-equivalent relator. -/
def cellDisk : WordPicture (Set.range B.attachingWord) (B.attachingWord c) where
  Dart := Bool × Fin (B.size c)
  pairing := PolygonSphere.pairing (finRotate (B.size c))
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,B.positive c⟩
  label x := if x.1 then B.label c x.2 else invLetter (B.label c x.2)
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange (B.size c)).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.ofFn_eq_map.symm
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange (B.size c)).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · right
        refine ⟨c,?_⟩
        simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
        symm
        change FreeGroup.invRev (((List.finRange (B.size c)).map (invLetter ∘ B.label c)).reverse) = _
        rw [←List.map_map,←List.ofFn_eq_map]
        change FreeGroup.invRev (FreeGroup.invRev (B.attachingWord c)) = _
        exact FreeGroup.invRev_invRev

def cellDiskIndex : Indexing B (cellDisk B c) where
  index x := if x.1 then none else some ⟨c,false,x.2⟩
  outside x := by
    change Bool × Fin (B.size c) at x
    rcases x with ⟨b,i⟩
    have ht : (true,i) ∈ (List.finRange (B.size c)).map (fun j => (true,j)) :=
      List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have hf : (false,i) ∉ (List.finRange (B.size c)).map (fun j => (true,j)) := by
      rintro h
      obtain ⟨j,_,he⟩ := List.mem_map.mp h
      have he := congrArg Prod.fst he
      cases he
    cases b with
    | false => exact iff_of_false (Option.some_ne_none _) hf
    | true => exact iff_of_true rfl ht
  commute x := by
    rcases x with ⟨b,i⟩
    cases b <;> rfl
  injective := by
    rintro ⟨b,i⟩ ⟨b',j⟩ hxy s hi hj
    cases b <;> cases b' <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.some.injEq,
      reduceCtorEq] at hi hj
    subst s
    have hij : i = j := by simpa using hj.symm
    exact congrArg (fun k => (false,k)) hij
  label x s hx := by
    rcases x with ⟨b,i⟩
    cases b with
    | true => contradiction
    | false =>
      simp only [Bool.false_eq_true,ite_false,Option.some.injEq] at hx
      subst s
      change invLetter (B.label c i) = B.rev (B.label c i)
      rw [hrev]

lemma cellDisk_chain (weight : C → A) :
    (cellDiskIndex B hrev c).chain weight = -weight c := by
  classical
  change (∑ x : Bool × Fin (B.size c), Indexing.cornerWeight weight
    (if x.1 then none else some ⟨c,false,x.2⟩)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,Indexing.cornerWeight,
    PolygonTarget.Boundary.weight,Finset.sum_const_zero]
  have he : (∑ i : Fin (B.size c), if i.val = 0 then -weight c else 0) = -weight c := by
    have hh : ∀ i : Fin (B.size c), i.val = 0 ↔ i = ⟨0,B.positive c⟩ := fun i => by simp only [Fin.ext_iff]
    simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [zero_add] using he

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureFold
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

/-- Free boundary cancellation lands in a new actual genus-zero diagram,
retaining every interior relator face, with all repeated side indices intact. -/
def foldAt {l r : List P.Dart} {a b : P.Dart} (he : P.outside = l++a::b::r)
    (hc : P.label a = invLetter (P.label b)) : WordPicture R ((l++r).map P.label) := by
  have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
  have hab : a ≠ b := by
    have hn := (List.nodup_append.mp hb.nodup).2.1
    exact fun he => (List.nodup_cons.mp hn).1 (by simp [he])
  let M := P.pairing.boundaryFold hab hb.middle_next
  have hp := IsBoundary.middle_offpair hb.nodup
  refine {
    Dart := {x // OffPair a b x}
    pairing := M
    genusZero := P.pairing.boundaryFold_genusZero hab hb.middle_next P.genusZero
    label := P.label ∘ Subtype.val
    paired := (P.pairing.boundaryFold_respects hab hb.middle_next P.respects hc).2
    outside := (l++r).attachWith (OffPair a b) hp
    boundary := P.pairing.boundaryFold_boundary hb hab
    word := List.attachWith_map_val hp
    interior := ?_ }
  intro x hx
  have hxo : x.val ∉ P.outside := by
    intro hm
    have he' : x.val ∈ l++r := by
      rw [he] at hm
      simp only [List.mem_append,List.mem_cons] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · rcases hm with ha | hb | hr
        · exact False.elim (x.property.1 ha)
        · exact False.elim (x.property.2 hb)
        · exact Or.inr hr
    exact hx ((List.mem_attachWith hp x).mpr he')
  obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x.val hxo
  have hdis : ∀ y ∈ xs, y ∉ P.outside := by
    intro y hy hyo
    exact hxo (P.boundary.mem_of_sameCycle hyo (hxs.sameCycle hy hxm))
  have ha : a ∈ P.outside := by rw [he]; simp
  have hb' : b ∈ P.outside := by rw [he]; simp
  have hp' : ∀ y ∈ xs, OffPair a b y := by
    intro y hy
    exact ⟨fun he => hdis y hy (he ▸ ha),fun he => hdis y hy (he ▸ hb')⟩
  refine ⟨xs.attachWith (OffPair a b) hp',?_,(List.mem_attachWith hp' x).mpr hxm,?_⟩
  · apply hxs.lift hp' M.face
    intro y hy
    apply P.pairing.boundaryFold_other_face hab hb.middle_next
    intro hf
    exact hdis y hy (P.boundary.mem_of_sameCycle ha hf)
  · simpa only [Function.comp_def,List.attachWith_map_val] using hr

include P

lemma of_step {v : Word A} (h : FreeGroup.Red.Step w v) : Nonempty (WordPicture R v) := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls,rs,he,hl,hrs⟩ := List.map_eq_append_iff.mp P.word
    obtain ⟨a,rs',hr,ha,hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b',rs'',hr',hb,hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : P.outside = ls++a::b'::rs'' := by rw [he,hr,hr']
    have hc : P.label a = invLetter (P.label b') := by rw [ha,hb]; simp [invLetter]
    have H := P.foldAt hout hc
    have hw : (ls++rs'').map P.label = l++r := by rw [List.map_append,hl,hrs'']
    exact ⟨hw ▸ H⟩

lemma of_red {v : Word A} (h : FreeGroup.Red w v) : Nonempty (WordPicture R v) := by
  induction h with
  | refl => exact ⟨P⟩
  | tail h h' ih => obtain ⟨Q⟩ := ih; exact Q.of_step h'

end WordPicture

/-- Source disk producer with a freely reduced exterior: a null word admits
an actual finite genus-zero relator diagram whose literal boundary is a
reduction of that word, hence has no greater boundary length. No diagram or
planarity hypothesis is assumed. -/
theorem reduced_picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ z, FreeGroup.Red w z ∧ Nonempty (WordPicture R z) := by
  obtain ⟨v,hv,⟨P⟩⟩ := picture_existence w h
  obtain ⟨z,hvz,hwz⟩ := FreeGroup.Red.exact.mp hv
  exact ⟨z,hwz,P.of_red hvz⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureLiteral
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w v : Word A}
namespace WordPicture

/-- Inserting a freely canceling pair is attaching a thickened edge at the
specified exterior corner, including the formerly empty exterior. -/
def insertAt (P : WordPicture R w) {l r : Word A} (he : w = l++r) (a : A × Bool) :
    WordPicture R (l++a::invLetter a::r) := by
  have P' := P.rotate l.length
  have he' : w.rotate l.length = r++l := by rw [he,List.rotate_append_length_eq]
  rw [he'] at P'
  have Q := (P'.append (freePair R a)).rotate r.length
  have he'' : ((r++l)++[a,invLetter a]).rotate r.length = l++a::invLetter a::r := by
    rw [List.append_assoc,List.rotate_append_length_eq]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact he'' ▸ Q

lemma of_reverse_step (P : WordPicture R v) (h : FreeGroup.Red.Step w v) :
    Nonempty (WordPicture R w) := by
  cases h with
  | @not l r x b => exact ⟨P.insertAt rfl (x,b)⟩

lemma of_reverse_red (h : FreeGroup.Red w v) :
    Nonempty (WordPicture R v) → Nonempty (WordPicture R w) := by
  induction h with
  | refl => exact id
  | tail h h' ih => rintro ⟨P⟩; exact ih (P.of_reverse_step h')

lemma of_free_eq (P : WordPicture R w) (he : FreeGroup.mk w = FreeGroup.mk v) :
    Nonempty (WordPicture R v) := by
  obtain ⟨z,hw,hv⟩ := FreeGroup.Red.exact.mp he
  exact of_reverse_red hv (P.of_red hw)

end WordPicture

/-- Literal van Kampen disk realization from the ordinary presented group.
All sides and relator boundaries are indexed; the map is genuinely finite
and genus zero. There is no disk realization, area bound, or planarity premise.
This producer handles arbitrary (not just reduced or nonempty) null words. -/
theorem literal_picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    Nonempty (WordPicture R w) := by
  obtain ⟨v,hv,⟨P⟩⟩ := picture_existence w h
  exact P.of_free_eq hv

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureCell
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {S L V B : Type*} [DecidableEq S] [AddCommMonoid B]
namespace CellTarget
variable (T : CellTarget S L V B)

omit [DecidableEq S] in
lemma opposite_inv_next (s : S) : T.opposite (T.next⁻¹ s) = T.next (T.opposite s) := by
  have h := semiconj_perm_inv T.reverse_next s
  simpa only [inv_inv] using h

lemma reverse_boundary {xs : List S} (h : IsBoundary T.next xs) :
    IsBoundary T.next (xs.reverse.map T.opposite) := by
  have hrev : IsBoundary T.next⁻¹ xs.reverse := by
    refine ⟨by simpa using h.nodup,?_⟩
    intro x hx
    rw [List.formPerm_reverse]
    have hx' : x ∈ xs := List.mem_reverse.mp hx
    have hy : xs.formPerm⁻¹ x ∈ xs := by
      apply List.mem_of_formPerm_apply_mem
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx'
    apply T.next.injective
    rw [Perm.inv_def,Equiv.apply_symm_apply,h.turn _ hy,Perm.inv_def,Equiv.apply_symm_apply]
  exact hrev.map T.opposite T.opposite.injective T.opposite_inv_next

omit [DecidableEq S] in
lemma reverse_boundary_labels {xs : List S} :
    (xs.reverse.map T.opposite).map T.edge = (xs.map (T.rev ∘ T.edge)).reverse := by
  simp only [List.map_map,List.map_reverse,Function.comp_def,T.edge_opposite]

end CellTarget
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)

/-- Each relator is represented by its genuine enumerated indexed target
boundary. Coherent cellular maps are CONSTRUCTED from this attaching data;
side labels need not be injective. -/
theorem cellular_index
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w) :
    ∃ j : P.Dart → S, IndexedFaceMap P.pairing.face T.next j ∧
      ∀ x, T.edge (j x) = P.label x := by
  apply indexedFaceMap_exists
  intro x
  by_cases hx : x ∈ P.outside
  · obtain ⟨ys,hy,hyw⟩ := hw
    exact ⟨P.outside,ys,P.boundary,hx,hy,P.word.trans hyw.symm⟩
  · obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
    rcases hr with hr | hr
    · obtain ⟨ys,hys,hy⟩ := hR _ hr
      exact ⟨xs,ys,hxs,hxm,hys,hy.symm⟩
    · obtain ⟨ys,hys,hy⟩ := hR _ hr
      refine ⟨xs,ys.reverse.map T.opposite,hxs,hxm,T.reverse_boundary hys,?_⟩
      rw [T.reverse_boundary_labels,hinv]
      have he : (ys.map (invLetter ∘ T.edge)).reverse = FreeGroup.invRev (ys.map T.edge) := by
        simp only [FreeGroup.invRev,List.map_map,invLetter,Function.comp_def]
      rw [he,hy,FreeGroup.invRev_invRev]

/-- An actual mapped cellular picture, with the SAME side pairing and genus,
not a new picture-existence or normality assumption. The arbitrary exterior
must be supplied as its own target polygon, not confused with a relator. -/
theorem cellular_picture
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w) :
    ∃ Q : CellPicture T, HEq Q.pairing P.pairing := by
  obtain ⟨j,hj,hl⟩ := P.cellular_index T hinv hR hw
  let Q : CellPicture T := {
    Dart := P.Dart
    pairing := P.pairing
    index := j
    mapped := hj
    respects := T.respects_of_edge P.pairing j hj (by
      intro x
      rw [hl,hl,hinv]
      exact P.paired x)
    genusZero := P.genusZero }
  exact ⟨Q,HEq.rfl⟩

end WordPicture

/-- Literal null words produce actual indexed target-cell pictures whenever
these are the given attaching polygons together with one exterior polygon. -/
theorem cellular_picture_existence
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r)
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    Nonempty (CellPicture.{0} T) := by
  obtain ⟨P⟩ := literal_picture_existence w h
  obtain ⟨Q,_⟩ := P.cellular_picture T hinv hR hw
  exact ⟨Q⟩

end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureMarked
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B K : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)

/-- Coherent indexing retains a distinguished face tag. In particular the
outside can only map to the positive exterior polygon; no opposite exterior
face or extra exterior face is silently introduced. -/
theorem cellular_index_tag (tag : S → K) (inside outside : K)
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r ∧
      (∀ y ∈ ys, tag y = inside ∧ tag (T.opposite y) = inside))
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w ∧
      (∀ y ∈ ys, tag y = outside)) :
    ∃ j : P.Dart → S, IndexedFaceMap P.pairing.face T.next j ∧
      (∀ x, T.edge (j x) = P.label x) ∧
      ∀ x, tag (j x) = if x ∈ P.outside then outside else inside := by
  let lab : P.Dart → K × (A × Bool) :=
    fun x => (if x ∈ P.outside then outside else inside, P.label x)
  let edge : S → K × (A × Bool) := fun s => (tag s,T.edge s)
  have hex : ∀ x : P.Dart, ∃ xs : List P.Dart, ∃ ys : List S,
      IsBoundary P.pairing.face xs ∧ x ∈ xs ∧ IsBoundary T.next ys ∧
        xs.map lab = ys.map edge := by
    intro x
    by_cases hx : x ∈ P.outside
    · obtain ⟨ys,hy,hyw,hyt⟩ := hw
      refine ⟨P.outside,ys,P.boundary,hx,hy,?_⟩
      have he1 : P.outside.map lab = P.outside.map (fun x => (outside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,ite_eq_left hz]
      have he2 : ys.map edge = ys.map (fun y => (outside,T.edge y)) := by
        apply List.map_congr_left
        intro z hz
        simp only [edge,hyt z hz]
      rw [he1,he2]
      change P.outside.map ((fun l => (outside,l)) ∘ P.label) =
        ys.map ((fun l => (outside,l)) ∘ T.edge)
      rw [← List.map_map,← List.map_map,P.word,hyw]
    · obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hout : ∀ z ∈ xs, z ∉ P.outside := by
        intro z hz hzo
        exact hx (P.boundary.mem_of_sameCycle hzo (hxs.sameCycle hz hxm))
      have he1 : xs.map lab = xs.map (fun x => (inside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,ite_eq_right (hout z hz)]
      have present : ∀ ys : List S, IsBoundary T.next ys →
          ys.map T.edge = xs.map P.label → (∀ y ∈ ys, tag y = inside) →
          ∃ xs' ys', IsBoundary P.pairing.face xs' ∧ x ∈ xs' ∧ IsBoundary T.next ys' ∧
            xs'.map lab = ys'.map edge := by
        intro ys hys he htag
        refine ⟨xs,ys,hxs,hxm,hys,?_⟩
        have he2 : ys.map edge = ys.map (fun y => (inside,T.edge y)) := by
          apply List.map_congr_left
          intro z hz
          simp only [edge,htag z hz]
        rw [he1,he2]
        change xs.map ((fun l => (inside,l)) ∘ P.label) =
          ys.map ((fun l => (inside,l)) ∘ T.edge)
        rw [← List.map_map,← List.map_map,he]
      rcases hr with hr | hr
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        exact present ys hys hy (fun y hy => (ht y hy).1)
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        apply present (ys.reverse.map T.opposite) (T.reverse_boundary hys)
        · rw [T.reverse_boundary_labels,hinv]
          have he : (ys.map (invLetter ∘ T.edge)).reverse = FreeGroup.invRev (ys.map T.edge) := by
            simp only [FreeGroup.invRev,List.map_map,invLetter,Function.comp_def]
          rw [he,hy,FreeGroup.invRev_invRev]
        · intro y hy
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
          exact (ht z (List.mem_reverse.mp hz)).2
  obtain ⟨j,hj,hl⟩ := indexedFaceMap_exists _ _ lab edge hex
  exact ⟨j,hj,(fun x => congrArg Prod.snd (hl x)),(fun x => congrArg Prod.fst (hl x))⟩

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryRotation
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]
lemma IsBoundary.rotate_append {p : Perm D} {l r : List D}
    (h : IsBoundary p (l++r)) : IsBoundary p (r++l) := by
  simpa only [List.rotate_append_length_eq] using h.rotate l.length

lemma IsBoundary.adjacent_rotate {p : Perm D} {xs : List D} (h : IsBoundary p xs)
    {a b : D} (ha : a ∈ xs) (hab : a ≠ b) (hp : p a = b) :
    ∃ k < xs.length, ∃ z, xs.rotate k = a::b::z := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp ha
  have hb : IsBoundary p ((a::r)++l) := (he ▸ h).rotate_append
  have hlen : r++l ≠ [] := by
    intro hn
    have hc := hb.turn a (by simp)
    rw [List.cons_append,hn,List.formPerm_singleton,one_apply,hp] at hc
    exact hab hc.symm
  obtain ⟨c,z,hz⟩ : ∃ c z, r++l = c::z := List.exists_cons_of_ne_nil hlen
  have hc := hb.turn a (by simp)
  rw [List.cons_append,hz,List.formPerm_apply_head _ _ _ (by simpa only [List.cons_append,hz] using hb.nodup),hp] at hc
  refine ⟨l.length,by simp [he],z,?_⟩
  rw [he,List.rotate_append_length_eq,List.cons_append,hz,hc]

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
namespace Homotopy
variable {A : Type*} {R : Set (Word A)} {u v : Word A} {k : ℕ}
/-- Moving the boundary basepoint is area-free for a null word; it is not
asserted that a cyclic shift represents the same free-group element. -/
lemma rotate_null (h : Homotopy R (v++u) [] k) : Homotopy R (u++v) [] k := by
  have hf : FreeGroup.mk (u++v) = FreeGroup.mk (u++(v++u)++FreeGroup.invRev u) := by
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group
  simpa only [Nat.zero_add] using (Homotopy.free hf).trans (h.conjugate u)
lemma unrotate_null {w : Word A} (i : ℕ) (hi : i ≤ w.length)
    (h : Homotopy R (w.rotate i) [] k) : Homotopy R w [] k := by
  rw [List.rotate_eq_drop_append_take hi] at h
  simpa only [List.take_append_drop] using h.rotate_null
end Homotopy

namespace WordPicture
open HyperbolicObstruction.PictureSwitch
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

lemma all_outside_rotate (h : ∀ x, x ∈ P.outside) (k : ℕ) :
    ∀ x, x ∈ (P.rotate k).outside := fun x => List.mem_rotate.mpr (h x)

lemma all_outside_fold {l r : List P.Dart} {a b : P.Dart}
    (he : P.outside = l++a::b::r) (hc : P.label a = invLetter (P.label b))
    (h : ∀ x, x ∈ P.outside) : ∀ x, x ∈ (P.foldAt he hc).outside := by
  intro x
  change x ∈ (l++r).attachWith (OffPair a b) _
  apply (List.mem_attachWith _ x).mpr
  have hx := h x.val
  rw [he] at hx
  simp only [List.mem_append,List.mem_cons] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · rcases hx with ha | hb | hx
    · exact False.elim (x.property.1 ha)
    · exact False.elim (x.property.2 hb)
    · exact Or.inr hx

end WordPicture
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeEraseBoundary
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace IsBoundary

lemma erase_head {f : Perm D} {a : D} {xs : List D} (h : IsBoundary f (a::xs)) :
    IsBoundary (bypass f a) xs := by
  refine ⟨h.nodup.of_cons,?_⟩
  intro x hx
  have ha : x ≠ a := fun he => (List.nodup_cons.mp h.nodup).1 (he ▸ hx)
  rw [← bypass_formPerm_head a xs h.nodup]
  rw [bypass_away _ _ _ ha,bypass_away _ _ _ ha,
    h.turn x (List.mem_cons_of_mem _ hx),h.turn a (by simp)]

lemma erase_at {f : Perm D} {a : D} {l r : List D} (h : IsBoundary f (l++a::r)) :
    IsBoundary (bypass f a) (l++r) := by
  have hh : IsBoundary f (a::(r++l)) := by
    simpa only [List.cons_append] using h.rotate_append
  exact hh.erase_head.rotate_append

/-- The two actual face cycles are spliced at the deleted paired sides. -/
lemma splice_heads {f : Perm D} {a b : D} {l r : List D}
    (hl : IsBoundary f (a::l)) (hr : IsBoundary f (b::r))
    (hd : ∀ x ∈ a::l, x ∉ b::r) :
    IsBoundary (f * swap a b) (a::(r++b::l)) := by
  have hl' : IsBoundary f (l++[a]) := by
    simpa using (hl.rotate_append (l := [a]) (r := l))
  have hr' : IsBoundary f (r++[b]) := by
    simpa using (hr.rotate_append (l := [b]) (r := r))
  obtain ⟨c,s,hs⟩ : ∃ c s, r++[b] = c::s := List.exists_cons_of_ne_nil (by simp)
  have hh := hl'.splice_append (hs ▸ hr') (by
    intro x hx hy
    apply hd x (by simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hx)
    rw [← hs] at hy
    simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hy)
  have hb : (c::s).getLast (by simp) = b := by simpa only [hs] using (List.getLast_append_singleton (a := b) r)
  rw [hb,← hs,List.append_assoc] at hh
  have hh' : IsBoundary (f*swap a b) (([a]++(r++[b]))++l) := hh.rotate_append
  simpa only [List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] using hh'

omit [DecidableEq D] in
lemma splice_heads_offpair {a b : D} {l r : List D}
    (hn : (a::(r++b::l)).Nodup) : ∀ x ∈ r++l, OffPair a b x := by
  intro x hx
  have hh := List.nodup_cons.mp hn
  have hrl := List.nodup_append.mp hh.2
  refine ⟨?_,?_⟩
  · intro he
    apply hh.1
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (he ▸ hx)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (he ▸ hx))
  · intro he
    rcases List.mem_append.mp hx with hx | hx
    · exact hrl.2.2 x hx b (by simp) he
    · exact (List.nodup_cons.mp hrl.2.1).1 (he ▸ hx)

end IsBoundary
namespace PictureMap
variable (M : PictureMap D) {a : D} {l r : List D}

theorem eraseEdge_boundary (hl : IsBoundary M.face (a::l))
    (hr : IsBoundary M.face (M.edge a::r))
    (hne : ¬ M.face.SameCycle a (M.edge a)) :
    ∃ hp : ∀ x ∈ r++l, OffPair a (M.edge a) x,
      IsBoundary (M.eraseEdge a).face ((r++l).attachWith _ hp) := by
  have hs := hl.splice_heads hr (hl.disjoint hr (by simp) (by simp) hne)
  have hp := IsBoundary.splice_heads_offpair hs.nodup
  refine ⟨hp,?_⟩
  have hh : IsBoundary (bypassPair (M.face*swap a (M.edge a)) a (M.edge a)) (r++l) :=
    hs.erase_head.erase_at
  apply hh.lift hp (M.eraseEdge a).face
  intro x hx
  rfl

end PictureMap
end HyperbolicObstruction.PictureSwitch
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPicturePeel
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace PictureMap
variable (M : PictureMap D) {a : D} {xs : List D}

lemma eraseEdge_other_boundary (h : IsBoundary M.face xs)
    (ha : a ∉ xs) (hb : M.edge a ∉ xs) :
    IsBoundary (M.eraseEdge a).face
      (xs.attachWith (OffPair a (M.edge a))
        (fun _ hx => ⟨fun he => ha (he ▸ hx), fun he => hb (he ▸ hx)⟩)) := by
  apply h.lift
  intro x hx
  have hxa : x ≠ a := fun he => ha (he ▸ hx)
  have hxb : x ≠ M.edge a := fun he => hb (he ▸ hx)
  have hfa : M.face x ≠ a := fun he => ha (he ▸ h.invariant hx)
  have hfb : M.face x ≠ M.edge a := fun he => hb (he ▸ h.invariant hx)
  change bypassPair (M.face*swap a (M.edge a)) a (M.edge a) x = M.face x
  rw [bypassPair,bypass_away _ _ _ hxb,bypass_away _ _ _ hxa]
  simp only [mul_apply,swap_apply_of_ne_of_ne hxa hxb,ite_eq_right hfa,ite_eq_right hfb]

end PictureMap
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

/-- Peeling a genuine interior face adjacent to the outside deletes one
paired edge and retains every other indexed relator boundary and label. -/
def peelAt {a : P.Dart} {l r : List P.Dart} (he : P.outside = a::l)
    (hr : IsBoundary P.pairing.face (P.pairing.edge a::r))
    (hne : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    WordPicture R ((r++l).map P.label) := by
  have hl : IsBoundary P.pairing.face (a::l) := he ▸ P.boundary
  have hs := hl.splice_heads hr (hl.disjoint hr (by simp) (by simp) hne)
  have hp := IsBoundary.splice_heads_offpair hs.nodup
  let M := P.pairing.eraseEdge a
  refine {
    Dart := {x // OffPair a (P.pairing.edge a) x}
    pairing := M
    genusZero := P.pairing.eraseEdge_genusZero a P.genusZero hne
    label := P.label ∘ Subtype.val
    paired := fun x => P.paired x.val
    outside := (r++l).attachWith (OffPair a (P.pairing.edge a)) hp
    boundary := ?_
    word := List.attachWith_map_val hp
    interior := ?_ }
  · apply hs.erase_head.erase_at.lift hp
    intro x hx
    rfl
  · intro x hx
    have hxrl : x.val ∉ r++l := fun h => hx ((List.mem_attachWith hp x).mpr h)
    have hxo : x.val ∉ P.outside := by
      rw [he]
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.1 h
      · exact hxrl (List.mem_append_right _ h)
    have hxi : x.val ∉ P.pairing.edge a::r := by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.2 h
      · exact hxrl (List.mem_append_left _ h)
    obtain ⟨xs,hxs,hxm,hrel⟩ := P.interior x.val hxo
    have ha : a ∉ xs := by
      intro ha
      exact hxo (P.boundary.mem_of_sameCycle (by rw [he]; simp) (hxs.sameCycle ha hxm))
    have hb : P.pairing.edge a ∉ xs := by
      intro hb
      exact hxi (hr.mem_of_sameCycle (by simp) (hxs.sameCycle hb hxm))
    have hp' : ∀ y ∈ xs, OffPair a (P.pairing.edge a) y :=
      fun y hy => ⟨fun he => ha (he ▸ hy),fun he => hb (he ▸ hy)⟩
    refine ⟨xs.attachWith _ hp',P.pairing.eraseEdge_other_boundary hxs ha hb,
      (List.mem_attachWith hp' x).mpr hxm,?_⟩
    simpa only [Function.comp_def,List.attachWith_map_val] using hrel

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.OneFaceFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

/-- Base case of planar extraction, proved from the combinatorial Euler
definition: a genus-zero picture with no interior darts has a zero-area
word filling. It is NOT postulated as a property of a picture. -/
theorem one_face_filling {w : Word A} (P : WordPicture R w) (hall : ∀ x, x ∈ P.outside) :
    Homotopy R w [] 0 := by
  by_cases he : P.outside = []
  · have hw : w = [] := by rw [← P.word,he]; rfl
    subst w
    exact .refl _
  obtain ⟨x,hx⟩ := P.pairing.single_face_leaf P.genusZero P.boundary hall he
  obtain ⟨i,hi,z,hz⟩ := P.boundary.adjacent_rotate (hall (P.pairing.edge x))
    (P.pairing.edge_ne x) hx
  let Q := P.rotate i
  have hq : Q.outside = []++P.pairing.edge x::x::z := hz
  have hc : Q.label (P.pairing.edge x) = invLetter (Q.label x) := P.paired x
  have H := one_face_filling (w := _) (Q.foldAt hq hc)
    (Q.all_outside_fold hq hc (P.all_outside_rotate hall i))
  have hword : w.rotate i = Q.label (P.pairing.edge x) :: Q.label x :: z.map Q.label :=
    Q.word.symm.trans (congrArg (List.map Q.label) hq)
  have hf : Homotopy R (w.rotate i) (z.map P.label) 0 := by
    rw [hword]
    apply Homotopy.free
    have hh : FreeGroup.mk [Q.label (P.pairing.edge x),Q.label x] = 1 := by
      rw [hc]
      change FreeGroup.mk (FreeGroup.invRev [Q.label x] ++ [Q.label x]) = 1
      rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,inv_mul_cancel]
    change FreeGroup.mk ([Q.label (P.pairing.edge x),Q.label x] ++ z.map Q.label) = _
    rw [← FreeGroup.mul_mk,hh,one_mul]
    rfl
  have hfill : Homotopy R (w.rotate i) [] 0 := by
    simpa only [List.nil_append,Nat.zero_add] using hf.trans H
  apply Homotopy.unrotate_null i _ hfill
  have heq : P.outside.length = w.length := by simpa using congrArg List.length P.word
  omega
termination_by Fintype.card P.Dart
decreasing_by
  have hc := card_offPair (P.pairing.edge_ne x)
  change Fintype.card {y : P.Dart // OffPair (P.pairing.edge x) x y} < Fintype.card P.Dart
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end
