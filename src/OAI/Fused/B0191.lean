-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0183
import OAI.Fused.B0112
import OAI.Fused.B0165
import OAI.Fused.B0162
import OAI.Fused.B0141
import OAI.Fused.B0142
import OAI.Fused.B0154
import OAI.Fused.B0184
import OAI.Fused.B0163

-- SOURCE OAI.Geometry.HyperbolicGroups.OutsideComponentFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

/-- Components with no relator face are trees in genus zero even when the
whole picture has unrelated closed components. -/
theorem isolated_outside_filling
    (hclosed : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside) :
    Homotopy R w [] 0 := by
  let p : P.Dart → Prop := fun x => x ∈ P.outside
  have hf : ∀ x, p (P.pairing.face x) ↔ p x := by
    intro x
    constructor
    · intro hx
      exact P.boundary.mem_of_sameCycle hx (SameCycle.rfl.apply_right.symm)
    · exact P.boundary.invariant
  have he : ∀ x, p (P.pairing.edge x) ↔ p x := by
    intro x
    constructor
    · intro hx
      simpa only [P.pairing.edge_edge] using hclosed _ hx
    · exact hclosed x
  let Q : WordPicture R w := {
    Dart := {x // p x}
    finite := @Subtype.fintype P.Dart p (fun x => Classical.propDecidable (p x)) P.finite
    pairing := P.pairing.restrict p hf he
    genusZero := P.pairing.restrict_genusZero p P.genusZero hf he
    label := fun x => P.label x.val
    paired := fun x => P.paired x.val
    outside := P.outside.attachWith p (fun _ hx => hx)
    boundary := P.boundary.lift (fun _ hx => hx) _ (fun _ _ => rfl)
    word := by
      rw [List.attachWith_map_val]
      exact P.word
    interior := fun x hx => False.elim (hx ((List.mem_attachWith _ x).mpr x.property)) }
  apply Q.one_face_filling
  intro x
  change x ∈ P.outside.attachWith p (fun _ hx => hx)
  exact (List.mem_attachWith _ x).mpr x.property

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureExistence
section
namespace OAI

/-! Literal nullword disks with chosen persistent cell identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {w : Word E}

lemma outsideInvariant (P : WordPicture R w) (x : P.Dart) :
    P.pairing.face x ∈ P.outside ↔ x ∈ P.outside :=
  ⟨fun h => P.boundary.mem_of_sameCycle h SameCycle.rfl.apply_left,
    fun h => P.boundary.mem_of_sameCycle h SameCycle.rfl.apply_right⟩

abbrev InsideDart (P : WordPicture R w) := {x : P.Dart // x ∉ P.outside}
def insideFace (P : WordPicture R w) : Perm P.InsideDart :=
  P.pairing.face.subtypePerm (fun x => not_congr (P.outsideInvariant x))

variable {B : PolygonTarget.Boundary C (E × Bool) V} (P : WordPicture R w)

/-- Convert a coherent map on the genuine interior faces into a persistent
optional index on the entire diagram. -/
def Indexing.ofInterior (j : P.InsideDart → B.Side)
    (hj : IndexedFaceMap P.insideFace B.next j)
    (hl : ∀ x, P.label x.val = B.sideLabel (j x)) : Indexing B P where
  index x := if hx : x ∈ P.outside then none else some (j ⟨x,hx⟩)
  outside x := by by_cases hx : x ∈ P.outside <;> simp [hx]
  commute x := by
    by_cases hx : x ∈ P.outside
    · simp [hx,(P.outsideInvariant x).mpr hx]
    · have hf : P.pairing.face x ∉ P.outside := fun h => hx ((P.outsideInvariant x).mp h)
      simp only [dite_eq_right hx,dite_eq_right hf,Option.map_some]
      exact congrArg some (hj.commute ⟨x,hx⟩)
  injective := by
    intro x y hxy s hx hy
    by_cases hxo : x ∈ P.outside
    · simp [hxo] at hx
    by_cases hyo : y ∈ P.outside
    · simp [hyo] at hy
    simp only [dite_eq_right hxo,dite_eq_right hyo,Option.some.injEq] at hx hy
    exact congrArg Subtype.val (hj.injective (sameCycle_subtypePerm.mpr hxy) (hx.trans hy.symm))
  label x s hx := by
    by_cases hxo : x ∈ P.outside
    · simp [hxo] at hx
    simp only [dite_eq_right hxo,Option.some.injEq] at hx
    exact (hl ⟨x,hxo⟩).trans (congrArg B.sideLabel hx)

variable (B)
lemma indexing_exists (hrev : B.rev = invLetter)
    (P : WordPicture (Set.range B.attachingWord) w) : Nonempty (Indexing B P) := by
  let T := B.target (fun _ => (0 : ℤ)) (fun _ => false) (by intro l h; cases h)
  have hex : ∀ x : P.InsideDart, ∃ xs : List P.InsideDart, ∃ ys : List B.Side,
      IsBoundary P.insideFace xs ∧ x ∈ xs ∧ IsBoundary B.next ys ∧
        xs.map (P.label ∘ Subtype.val) = ys.map B.sideLabel := by
    intro x
    obtain ⟨xs,hs,hxm,hr⟩ := P.interior x.val x.property
    have hdis : ∀ a ∈ xs, a ∉ P.outside := by
      intro a ha hoa
      exact x.property (P.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
    have hb : IsBoundary P.insideFace (xs.attachWith (fun a => a ∉ P.outside) hdis) :=
      hs.lift hdis P.insideFace (fun _ _ => rfl)
    have hm : x ∈ xs.attachWith (fun a => a ∉ P.outside) hdis :=
      (List.mem_attachWith hdis x).mpr hxm
    rcases hr with ⟨c,hc⟩ | ⟨c,hc⟩
    · refine ⟨_,B.positiveSides c,hb,hm,B.positiveSides_boundary c,?_⟩
      simpa only [Function.comp_def,List.attachWith_map_val,B.positiveSides_label] using hc.symm
    · refine ⟨_,(B.positiveSides c).reverse.map B.opposite,hb,hm,T.reverse_boundary (B.positiveSides_boundary c),?_⟩
      have hh := T.reverse_boundary_labels (xs := B.positiveSides c)
      change ((B.positiveSides c).reverse.map B.opposite).map B.sideLabel =
        ((B.positiveSides c).map (B.rev ∘ B.sideLabel)).reverse at hh
      rw [hh,hrev]
      have he : ((B.positiveSides c).map (invLetter ∘ B.sideLabel)).reverse =
          FreeGroup.invRev (B.attachingWord c) := by
        rw [← List.map_map,B.positiveSides_label]
        rfl
      rw [he,hc,FreeGroup.invRev_invRev]
      exact List.attachWith_map_val hdis
  obtain ⟨j,hj,hl⟩ := indexedFaceMap_exists P.insideFace B.next
    (P.label ∘ Subtype.val) B.sideLabel hex
  exact ⟨Indexing.ofInterior P j hj (fun x => (hl x).symm)⟩

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureFold
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {w : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R w}
namespace Indexing
variable (I : Indexing B P) {l r : List P.Dart} {a b : P.Dart}
  (he : P.outside = l++a::b::r) (hc : P.label a = invLetter (P.label b))

lemma fold_outside (x : (P.foldAt he hc).Dart) :
    x.val ∈ P.outside ↔ x ∈ (P.foldAt he hc).outside := by
  change {x : P.Dart // OffPair a b x} at x
  change x.val ∈ P.outside ↔ x ∈ (l++r).attachWith (OffPair a b) _
  rw [List.mem_attachWith,he]
  simp only [List.mem_append,List.mem_cons,x.property.1,x.property.2,false_or]

def foldAt : Indexing B (P.foldAt he hc) where
  index x := I.index x.val
  outside x := (I.outside x.val).trans (fold_outside he hc x)
  commute x := by
    by_cases hxo : x.val ∈ P.outside
    · have hxo' := (fold_outside he hc x).mp hxo
      have hfo := (P.foldAt he hc).boundary.invariant hxo'
      have hh := (fold_outside he hc _).mpr hfo
      rw [(I.outside _).mpr hh,(I.outside _).mpr hxo]
      rfl
    · have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
      have hab : a ≠ b := by
        have hn := (List.nodup_append.mp hb.nodup).2.1
        exact fun h => (List.nodup_cons.mp hn).1 (by simp [h])
      have hh := P.pairing.boundaryFold_other_face hab hb.middle_next x (by
        intro hh
        exact hxo (P.boundary.mem_of_sameCycle (by rw [he]; simp) hh))
      change I.index ((P.pairing.boundaryFold hab hb.middle_next).face x).val = _
      rw [hh]
      exact I.commute x.val
  injective hxy s hx hy := by
    have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
    have hab : a ≠ b := by
      have hn := (List.nodup_append.mp hb.nodup).2.1
      exact fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    apply Subtype.ext
    apply I.injective _ s hx hy
    exact (P.pairing.boundaryFold_face_orbits hab hb.middle_next _ _).mp hxy
  label x s hx := I.label x.val s hx

variable {A : Type*} [AddCommGroup A]
lemma fold_chain (weight : C → A) : (I.foldAt he hc).chain weight = I.chain weight := by
  have ha : I.index a = none := (I.outside a).mpr (by rw [he]; simp)
  have hb : I.index b = none := (I.outside b).mpr (by rw [he]; simp)
  change (∑ x : {x : P.Dart // OffPair a b x}, cornerWeight weight (I.index x.val)) = _
  erw [HyperbolicObstruction.sum_subtype_eq_ite (OffPair a b)
    (fun x : P.Dart => cornerWeight weight (I.index x))]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hxa : x = a
  · subst x; simp [OffPair,ha,cornerWeight]
  by_cases hxb : x = b
  · subst x; simp [OffPair,hb,cornerWeight]
  simp [OffPair,hxa,hxb]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPictureReduction
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {w : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V} {P : WordPicture R w}
namespace Indexing
variable (I : Indexing B P) (weight : C → A)

lemma of_eq {v : Word E} (hw : w = v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  subst v
  exact ⟨P,I,rfl⟩

lemma of_step {v : Word E} (h : FreeGroup.Red.Step w v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls,rs,he,hl,hrs⟩ := List.map_eq_append_iff.mp P.word
    obtain ⟨a,rs',hr,ha,hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b',rs'',hr',hb,hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : P.outside = ls++a::b'::rs'' := by rw [he,hr,hr']
    have hc : P.label a = invLetter (P.label b') := by rw [ha,hb]; simp [invLetter]
    have hw : (ls++rs'').map P.label = l++r := by rw [List.map_append,hl,hrs'']
    obtain ⟨Q,J,hJ⟩ := (I.foldAt hout hc).of_eq weight hw
    exact ⟨Q,J,hJ.trans (I.fold_chain hout hc weight)⟩

lemma of_red {v : Word E} (h : FreeGroup.Red w v) :
    ∃ Q : WordPicture R v, ∃ J : Indexing B Q, J.chain weight = I.chain weight := by
  induction h with
  | refl => exact ⟨P,I,rfl⟩
  | tail h h' ih =>
    obtain ⟨Q,J,hJ⟩ := ih
    obtain ⟨S,K,hK⟩ := J.of_step weight h'
    exact ⟨S,K,hK.trans hJ⟩

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedDiskUniqueness
section
namespace OAI

/-! Disk-chain uniqueness follows from actual genus-zero sphere vanishing.
All operations retain the originally chosen precise interior cell identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture.Indexing
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {B : PolygonTarget.Boundary C (E × Bool) V}
  (hrev : B.rev = invLetter) (weight : C → A)
  (H : ∀ (S : WordPicture R []) (K : Indexing B S), K.chain weight = 0)

include hrev H in
lemma chain_unique {w : Word E} (P Q : WordPicture R w)
    (I : Indexing B P) (J : Indexing B Q) : I.chain weight = J.chain weight := by
  classical
  by_cases hw : w = []
  · subst w
    rw [H P I,H Q J]
  have hp : P.outside ≠ [] := by
    intro hp; apply hw; rw [← P.word,hp]; rfl
  have hq : Q.mirror.outside ≠ [] := by
    intro hq
    have hq' : Q.outside = [] := List.reverse_eq_nil_iff.mp hq
    apply hw; rw [← Q.word,hq']; rfl
  let K := I.appendNonempty (J.mirror hrev) hp hq
  have hred : FreeGroup.Red (w ++ FreeGroup.invRev w) [] := by
    have he : FreeGroup.reduce (w ++ FreeGroup.invRev w) = [] := by
      rw [← FreeGroup.toWord_mk,← FreeGroup.mul_mk,← FreeGroup.inv_mk,mul_inv_cancel,FreeGroup.toWord_one]
    simpa only [he] using (FreeGroup.reduce.red (L := w ++ FreeGroup.invRev w))
  obtain ⟨S,L,hL⟩ := K.of_red weight hred
  have hz := H S L
  rw [hL] at hz
  change (I.appendNonempty (J.mirror hrev) hp hq).chain weight = 0 at hz
  rw [append_chain,mirror_chain] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)

include hrev H in
lemma chain_free_eq {u v : Word E} (P : WordPicture R u) (Q : WordPicture R v)
    (I : Indexing B P) (J : Indexing B Q) (he : FreeGroup.mk u = FreeGroup.mk v) :
    I.chain weight = J.chain weight := by
  obtain ⟨w,hu,hv⟩ := FreeGroup.Red.exact.mp he
  obtain ⟨P',I',hI⟩ := I.of_red weight hu
  obtain ⟨Q',J',hJ⟩ := J.of_red weight hv
  exact hI.symm.trans ((chain_unique hrev weight H P' Q' I' J').trans hJ)

end HyperbolicObstruction.WordPictures.WordPicture.Indexing
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonDiskProducer
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C A V M : Type*} [AddCommGroup M]
variable (B : PolygonTarget.Boundary C (A × Bool) V)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → A × Bool)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))
variable (weight : C → M) (apex : V → Bool)
  (radial : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false)

abbrev outsideTarget := (B.withOutside ell hell word closed).target
  (Sum.elim weight (fun _ => 0)) apex radial

/-- Every nonempty literal null word produces an actual mapped genus-zero
cell picture with ONE distinguished exterior boundary. Every other face maps
with its own indexed enumeration to a genuine attaching polygon, in either
orientation. The exterior has positive orientation and coefficient zero. -/
theorem nullWord_picture (hinv : B.rev = invLetter)
    (h : PresentedGroup.mk (FreeGroup.mk '' Set.range B.attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : CellPicture.{0} (B.outsideTarget ell hell word closed weight apex radial))
      (xs : List Q.Dart), IsBoundary Q.pairing.face xs ∧
      xs.map ((B.outsideTarget ell hell word closed weight apex radial).edge ∘ Q.index) = List.ofFn word ∧
      ∀ x, B.outsideTag ell hell word closed (Q.index x) =
        if x ∈ xs then some true else none := by
  let : DecidableEq (C ⊕ Unit) := Classical.decEq _
  let T := B.outsideTarget ell hell word closed weight apex radial
  have ht : T.rev = invLetter := hinv
  obtain ⟨P⟩ := literal_picture_existence (List.ofFn word) h
  have hR : ∀ r ∈ Set.range B.attachingWord,
      ∃ ys : List (B.withOutside ell hell word closed).Side,
        IsBoundary T.next ys ∧ ys.map T.edge = r ∧
        (∀ y ∈ ys, B.outsideTag ell hell word closed y = none ∧
          B.outsideTag ell hell word closed (T.opposite y) = none) := by
    rintro r ⟨c,rfl⟩
    refine ⟨(B.withOutside ell hell word closed).positiveSides (.inl c),
      (B.withOutside ell hell word closed).positiveSides_boundary _,?_,?_⟩
    · exact (B.withOutside ell hell word closed).positiveSides_label _
    · exact B.positive_inside_tag ell hell word closed c
  have hw : ∃ ys : List (B.withOutside ell hell word closed).Side,
      IsBoundary T.next ys ∧ ys.map T.edge = List.ofFn word ∧
      (∀ y ∈ ys, B.outsideTag ell hell word closed y = some true) := by
    refine ⟨(B.withOutside ell hell word closed).positiveSides (.inr ()),
      (B.withOutside ell hell word closed).positiveSides_boundary _,?_,?_⟩
    · exact (B.withOutside ell hell word closed).positiveSides_label _
    · exact B.positive_outside_tag ell hell word closed
  obtain ⟨j,hj,hl,hmark⟩ := P.cellular_index_tag T ht
    (B.outsideTag ell hell word closed) none (some true) hR hw
  let Q : CellPicture T := {
    Dart := P.Dart
    pairing := P.pairing
    index := j
    mapped := hj
    respects := T.respects_of_edge P.pairing j hj (by
      intro x
      rw [hl,hl,ht]
      exact P.paired x)
    genusZero := P.genusZero }
  refine ⟨Q,P.outside,P.boundary,?_,hmark⟩
  have he : T.edge ∘ j = P.label := funext hl
  exact (congrArg (List.map · P.outside) he).trans P.word

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureFillingAlgebra
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
variable {A : Type*} {R : Set (Word A)}
namespace SymmetricRelator
lemma filling {w : Word A} (h : SymmetricRelator R w) : Homotopy R w [] 1 := by
  rcases h with h | h
  · simpa using Homotopy.move (Move.face [] [] w h)
  · simpa using Homotopy.move (Move.reverseFace [] [] (FreeGroup.invRev w) h)
end SymmetricRelator
namespace Homotopy
lemma rotate_filling {w : Word A} {n : ℕ} (h : Homotopy R w [] n)
    (i : ℕ) (hi : i ≤ w.length) : Homotopy R (w.rotate i) [] n := by
  rw [List.rotate_eq_drop_append_take hi]
  apply Homotopy.rotate_null
  simpa only [List.take_append_drop] using h

/-- The paid step for peeling an actual adjacent relator: its first side is
paired to the first outside side. All other new boundary letters stay literal. -/
lemma peel {a b : A × Bool} {l r : Word A} {n : ℕ}
    (hp : b = invLetter a) (hr : Homotopy R (b::r) [] 1)
    (h : Homotopy R (r++l) [] n) : Homotopy R (a::l) [] (1+n) := by
  have h₁ : Homotopy R (a::l) (a::b::(r++l)) 1 := by
    simpa only [List.singleton_append,List.cons_append,List.nil_append] using
      (hr.contextual [a] l).symm
  have hf : FreeGroup.mk [a,b] = 1 := by
    rw [hp]
    change FreeGroup.mk ([a] ++ FreeGroup.invRev [a]) = 1
    rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,mul_inv_cancel]
  have h₂ : Homotopy R (a::b::(r++l)) (r++l) 0 := Homotopy.free (by
    change FreeGroup.mk ([a,b]++(r++l)) = _
    rw [← FreeGroup.mul_mk,hf,one_mul])
  simpa only [Nat.add_zero] using (h₁.trans h₂).trans h
end Homotopy
end HyperbolicObstruction.WordPictures
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

/-- Actual planar side pairings produce area-counted word homotopies. This
uses genus zero essentially (the one-face leaf), not an unproved diagram
realization axiom. Both finite incidence and face counts bound the cost. -/
theorem filling {w : Word A} (P : WordPicture R w) :
    ∃ n, Homotopy R w [] n ∧ n ≤ Fintype.card P.Dart / 2 ∧
      (n : ℤ) ≤ cycles P.pairing.face := by
  by_cases hc : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside
  · refine ⟨0,P.isolated_outside_filling hc,Nat.zero_le _,?_⟩
    rw [cycles_eq_card_classes]
    exact_mod_cast Nat.zero_le _
  push Not at hc
  obtain ⟨a,hao,hai⟩ := hc
  obtain ⟨ol,orr,ho⟩ := List.mem_iff_append.mp hao
  let Q := P.rotate ol.length
  have hqo : Q.outside = a::(orr++ol) := by
    change P.outside.rotate ol.length = _
    rw [ho,List.rotate_append_length_eq,List.cons_append]
  have hqi : Q.pairing.edge a ∉ Q.outside := by
    change P.pairing.edge a ∉ P.outside.rotate ol.length
    simpa only [List.mem_rotate] using hai
  have hne : ¬ Q.pairing.face.SameCycle a (Q.pairing.edge a) := by
    intro hh
    have haQ : a ∈ Q.outside := hqo.symm ▸ List.mem_cons_self
    exact hqi (Q.boundary.mem_of_sameCycle haQ hh)
  obtain ⟨xs,hs,hm,hrel⟩ := Q.interior (Q.pairing.edge a) hqi
  obtain ⟨il,irr,hi⟩ := List.mem_iff_append.mp hm
  have hin : IsBoundary Q.pairing.face (Q.pairing.edge a::(irr++il)) := by
    simpa only [List.cons_append] using (hi ▸ hs).rotate_append
  have hface : Homotopy R ((Q.pairing.edge a::(irr++il)).map Q.label) [] 1 := by
    have hh := hrel.filling
    rw [hi,List.map_append] at hh
    simpa only [List.map_append,List.map_cons,List.cons_append] using hh.rotate_null
  let S := Q.peelAt hqo hin hne
  obtain ⟨n,hn,he,hf⟩ := filling (w := _) S
  refine ⟨1+n,?_,?_,?_⟩
  · have hword : w.rotate ol.length = Q.label a :: (orr ++ ol).map Q.label :=
      Q.word.symm.trans (congrArg (List.map Q.label) hqo)
    have hh : Homotopy R (w.rotate ol.length) [] (1+n) := by
      rw [hword]
      have hn' : Homotopy R ((irr++il).map Q.label ++ (orr++ol).map Q.label) [] n := by
        exact (List.map_append (f := Q.label) (l₁ := irr ++ il) (l₂ := orr ++ ol)) ▸ hn
      exact Homotopy.peel (Q.paired a) hface hn'
    apply Homotopy.unrotate_null ol.length _ hh
    have hl : P.outside.length = w.length := by simpa using congrArg List.length P.word
    simp only [ho,List.length_append,List.length_cons] at hl
    omega
  · have hD := card_offPair (Q.pairing.edge_ne a).symm
    simp only [← Nat.card_eq_fintype_card] at hD he ⊢
    change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
      Nat.card P.Dart at hD
    change n ≤ Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} / 2 at he
    omega
  · have hF := Q.pairing.eraseEdge_faces_le a hne
    change cycles S.pairing.face + 1 ≤ cycles P.pairing.face at hF
    omega
termination_by Fintype.card P.Dart
decreasing_by
  have hD := card_offPair (Q.pairing.edge_ne a).symm
  simp only [← Nat.card_eq_fintype_card] at hD ⊢
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} < Nat.card P.Dart
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
    Nat.card P.Dart at hD
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WordPictureArea
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

lemma cycles_positive {D : Type*} [DecidableEq D] [Fintype D] (p : Perm D) (a : D) :
    1 ≤ cycles p := by
  rw [cycles_eq_card_classes]
  let : Nonempty (Quotient (SameCycle.setoid p)) := ⟨Quotient.mk _ a⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')

/-- The distinguished outside is not paid for: a nonempty literal boundary
has a filling costing at most the number of INTERIOR face cycles. -/
theorem filling_interior {w : Word A} (P : WordPicture R w) (ho : P.outside ≠ []) :
    ∃ n, Homotopy R w [] n ∧ n ≤ Fintype.card P.Dart / 2 ∧
      (n : ℤ) + 1 ≤ cycles P.pairing.face := by
  by_cases hc : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside
  · refine ⟨0,P.isolated_outside_filling hc,Nat.zero_le _,?_⟩
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ho
    exact cycles_positive P.pairing.face a
  push Not at hc
  obtain ⟨a,hao,hai⟩ := hc
  obtain ⟨ol,orr,ho⟩ := List.mem_iff_append.mp hao
  let Q := P.rotate ol.length
  have hqo : Q.outside = a::(orr++ol) := by
    change P.outside.rotate ol.length = _
    rw [ho,List.rotate_append_length_eq,List.cons_append]
  have hqi : Q.pairing.edge a ∉ Q.outside := by
    change P.pairing.edge a ∉ P.outside.rotate ol.length
    simpa only [List.mem_rotate] using hai
  have hne : ¬ Q.pairing.face.SameCycle a (Q.pairing.edge a) := by
    intro hh
    have haQ : a ∈ Q.outside := hqo.symm ▸ List.mem_cons_self
    exact hqi (Q.boundary.mem_of_sameCycle haQ hh)
  obtain ⟨xs,hs,hm,hrel⟩ := Q.interior (Q.pairing.edge a) hqi
  obtain ⟨il,irr,hi⟩ := List.mem_iff_append.mp hm
  have hin : IsBoundary Q.pairing.face (Q.pairing.edge a::(irr++il)) := by
    simpa only [List.cons_append] using (hi ▸ hs).rotate_append
  have hface : Homotopy R ((Q.pairing.edge a::(irr++il)).map Q.label) [] 1 := by
    have hh := hrel.filling
    rw [hi,List.map_append] at hh
    simpa only [List.map_append,List.map_cons,List.cons_append] using hh.rotate_null
  let S := Q.peelAt hqo hin hne
  have hrem : ∃ n, Homotopy R (((irr++il) ++ (show List Q.Dart from orr++ol)).map Q.label) [] n ∧
      n ≤ Fintype.card S.Dart / 2 ∧ (n : ℤ) + 2 ≤ cycles P.pairing.face := by
    by_cases hz : S.outside = []
    · have hempty : (irr++il) ++ (show List Q.Dart from orr++ol) = [] := by
        have he := congrArg (List.map Subtype.val) hz
        simpa only [S,WordPicture.peelAt,List.map_attachWith,List.map_nil,List.attach_map_subtype_val] using he
      refine ⟨0,?_,Nat.zero_le _,?_⟩
      · rw [hempty,List.map_nil]; exact Homotopy.refl []
      · have hp := cycles_positive (Q.pairing.face * swap (show Q.Dart from a) (Q.pairing.edge a)) a
        have hm := cycles_merge_right Q.pairing.face hne
        change 0 + 2 ≤ cycles Q.pairing.face
        calc
          (0 : ℤ) + 2 = 1 + 1 := rfl
          _ ≤ cycles (Q.pairing.face * swap (show Q.Dart from a) (Q.pairing.edge a)) + 1 := by simpa only [add_comm] using add_le_add_right hp 1
          _ = cycles Q.pairing.face := hm
    · obtain ⟨n,hn,he,hf⟩ := filling_interior (w := _) S hz
      refine ⟨n,hn,he,?_⟩
      have hF := Q.pairing.eraseEdge_faces_le a hne
      change cycles S.pairing.face + 1 ≤ cycles P.pairing.face at hF
      omega
  obtain ⟨n,hn,he,hf⟩ := hrem
  refine ⟨1+n,?_,?_,?_⟩
  · have hword : w.rotate ol.length = Q.label a :: (orr ++ ol).map Q.label :=
      Q.word.symm.trans (congrArg (List.map Q.label) hqo)
    have hh : Homotopy R (w.rotate ol.length) [] (1+n) := by
      rw [hword]
      have hn' : Homotopy R ((irr++il).map Q.label ++ (orr++ol).map Q.label) [] n := by
        exact (List.map_append (f := Q.label) (l₁ := irr ++ il) (l₂ := orr ++ ol)) ▸ hn
      exact Homotopy.peel (Q.paired a) hface hn'
    apply Homotopy.unrotate_null ol.length _ hh
    have hl : P.outside.length = w.length := by simpa using congrArg List.length P.word
    simp only [ho,List.length_append,List.length_cons] at hl
    omega
  · have hD := card_offPair (Q.pairing.edge_ne a).symm
    simp only [← Nat.card_eq_fintype_card] at hD he ⊢
    change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
      Nat.card P.Dart at hD
    change n ≤ Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} / 2 at he
    omega
  · omega
termination_by Fintype.card P.Dart
decreasing_by
  have hD := card_offPair (Q.pairing.edge_ne a).symm
  simp only [← Nat.card_eq_fintype_card] at hD ⊢
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} < Nat.card P.Dart
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
    Nat.card P.Dart at hD
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CellularFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.CellPicture
open HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {S A V B : Type*} [DecidableEq S] [AddCommMonoid B]
variable {T : CellTarget S (A × Bool) V B}
variable (P : CellPicture.{0} T) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}

/-- Reverse bridge from a literal genus-zero target-cell diagram to an
area-counted word picture. Every local premise is an actual attaching
polygon membership, not a filling or diagram-existence assumption. -/
def wordPicture (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hw : xs.map (T.edge ∘ P.index) = w)
    (hr : ∀ x, x ∉ xs → ∃ ys : List S, IsBoundary T.next ys ∧
      P.index x ∈ ys ∧ SymmetricRelator R (ys.map T.edge)) : WordPicture R w where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := T.edge ∘ P.index
  paired := fun x => by rw [Function.comp_apply,Function.comp_apply,← hinv]; exact P.respects.2 x
  outside := xs
  boundary := hx
  word := hw
  interior := by
    intro x hxo
    obtain ⟨ys,ht,hy,hR⟩ := hr x hxo
    obtain ⟨zs,hz,hzm,hmap⟩ := P.mapped.pullback_boundary x ht hy
    refine ⟨zs,hz,hzm,?_⟩
    have he : zs.map (T.edge ∘ P.index) = ys.map T.edge := by rw [← hmap,List.map_map]
    rw [he]
    exact hR

include hinv in
/-- Quantitative extraction of a mapped genus-zero disk. Costs count real
relator moves, including inverse orientations, in the original word alphabet. -/
theorem word_filling (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hw : xs.map (T.edge ∘ P.index) = w)
    (hr : ∀ x, x ∉ xs → ∃ ys : List S, IsBoundary T.next ys ∧
      P.index x ∈ ys ∧ SymmetricRelator R (ys.map T.edge)) :
    ∃ k, Homotopy R w [] k ∧ k ≤ Fintype.card P.Dart / 2 ∧
      (k : ℤ) ≤ cycles P.pairing.face :=
  (P.wordPicture hinv xs hx hw hr).filling

end HyperbolicObstruction.PictureSwitch.CellPicture
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C A V : Type*} [Fintype C] (B : PolygonTarget.Boundary C (A × Bool) V)
variable (hinv : B.rev = invLetter)

omit [Fintype C] in
include hinv in
/-- Both literal orientations of every included polygon are available as
one relator face; indexed positions are retained even for repeated labels. -/
lemma relator_boundary {R : Set (Word A)} (c : C) (hc : B.attachingWord c ∈ R)
    (b : Bool) (i : Fin (B.size c)) :
    ∃ ys : List B.Side, IsBoundary B.next ys ∧ (⟨c,b,i⟩ : B.Side) ∈ ys ∧
      SymmetricRelator R (ys.map B.sideLabel) := by
  cases b with
  | true =>
    refine ⟨B.positiveSides c,B.positiveSides_boundary c,?_,Or.inl ?_⟩
    · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · rwa [B.positiveSides_label]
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
    · have he : ((B.positiveSides c).reverse.map B.opposite).map B.sideLabel =
          FreeGroup.invRev ((B.positiveSides c).map B.sideLabel) := by
        simp only [List.map_map,List.map_reverse,FreeGroup.invRev,Function.comp_def,
          B.edge_opposite,hinv,invLetter]
      rw [he,B.positiveSides_label]
      exact symmetricRelator_inv (Or.inl hc)

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → A × Bool)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))
variable {M : Type*} [AddCommGroup M] (weight : C → M) (apex : V → Bool)
  (radial : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false)
variable (P : CellPicture.{0} (B.outsideTarget ell hell word closed weight apex radial))

omit [Fintype C] in
include hinv in
/-- A genuine mapped polygon disk gives a counted derivation over EXACTLY
its original attaching words. The distinguished outside is excluded from
the relator list, so this is not the tautological exterior-relator argument. -/
theorem picture_filling (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hw : xs.map ((B.outsideTarget ell hell word closed weight apex radial).edge ∘ P.index) =
      List.ofFn word)
    (ht : ∀ x, B.outsideTag ell hell word closed (P.index x) =
      if x ∈ xs then some true else none) :
    ∃ k, Homotopy (Set.range B.attachingWord) (List.ofFn word) [] k ∧
      k ≤ Fintype.card P.Dart / 2 ∧ (k : ℤ) ≤ cycles P.pairing.face := by
  apply P.word_filling hinv xs hx hw
  intro x hxo
  have htag := ht x
  rw [ite_eq_right hxo] at htag
  rcases hi : P.index x with ⟨a,b,i⟩
  rw [hi] at htag
  cases a with
  | inl c =>
    have hr := (B.withOutside ell hell word closed).relator_boundary hinv
      (.inl c) (R := Set.range B.attachingWord) ⟨c,rfl⟩ b i
    convert hr using 1
    funext ys
    congr 2
  | inr a =>
    change some b = none at htag
    cases htag

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeDecorationGroup
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

include hc in
lemma stepLetter_value {a b : MasterGraph.Vertex} (s : MasterGraph.Step a b)
    (l : Field → Alphabet n) :
    c (letterDart n w (stepLetter n l s)) = s.value l (c ∘ letterDart n w) := by
  have hr : ∀ a, c (letterDart n w (inverseLetter n a)) = (c (letterDart n w a))⁻¹ :=
    fun a => hc (letterDart n w a)
  cases h : s.forward <;> simp only [stepLetter,MasterGraph.Step.value,h,
    Bool.false_eq_true,ite_false,ite_true,hr,Function.comp_apply]

include hc hcell in
lemma square_relator_value (l : Field → Alphabet n) (τ : TwoPath)
    (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
    MasterGraph.squareWord l (c ∘ letterDart n w) τ = 1 := by
  let s : Square n w := ⟨τ,⟨fun f => l f.val,present⟩⟩
  let l' := extendRow n (.inr (.inr τ)) s.2.val
  have hf := hcell (.inr (.inr (.inl s)))
  change c (letterDart n w (stepLetter n l' (MasterGraph.first τ))) *
    (c (letterDart n w (stepLetter n l' (MasterGraph.second τ))) *
      (c (letterDart n w (l' (.inr (τ,0)))) *
        (c (letterDart n w (l' (.inr (τ,1)))) * 1))) = 1 at hf
  rw [stepLetter_value n w c hc,stepLetter_value n w c hc,mul_one] at hf
  have hl : ∀ f ∈ squareSupport τ, l' f = l f := by
    intro f hf
    simp only [l',extendRow,show f ∈ rowSupport (.inr (.inr τ)) from hf,dite_eq_left,s]
  have h1 := hl (MasterGraph.first τ).field (by simp [MasterGraph.first_field,squareSupport])
  have h2 := hl (MasterGraph.second τ).field (by simp [MasterGraph.second_field,squareSupport])
  have h3 := hl (.inr (τ,0)) (by simp [squareSupport])
  have h4 := hl (.inr (τ,1)) (by simp [squareSupport])
  simp only [MasterGraph.Step.value,Function.comp_apply,h1,h2,h3,h4] at hf
  simpa only [MasterGraph.squareWord,MasterGraph.Step.value,Function.comp_apply,mul_assoc] using hf

include hcell in
lemma six_relator_value (x : Fin 6 → Alphabet n) (present : d x = true) :
    (List.ofFn ((c ∘ letterDart n w) ∘ x)).prod = 1 := by
  exact hcell (.inr (.inr (.inr ⟨x,present⟩)))

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeFanCorner
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch PictureSwitch.PolygonTarget
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def leftDart (f : FanTriangle n w) : Dart n w := (.inr ⟨f.1,fanLeft n w f⟩,true)
def rightDart (f : FanTriangle n w) : Dart n w := (.inr ⟨f.1,fanRight n w f⟩,true)

def dartPart (l : Dart n w) : Bool :=
  match l.1 with
  | .inl _ => false
  | .inr v => linePart v.2.val

lemma left_part (f : FanTriangle n w) : dartPart n w (leftDart n w f) = false := rfl
lemma right_part (f : FanTriangle n w) : dartPart n w (rightDart n w f) = true := rfl

lemma endpoints_injective {f g : FanTriangle n w}
    (hl : leftDart n w f = leftDart n w g) (hr : rightDart n w f = rightDart n w g) : f = g := by
  rcases f with ⟨b,e⟩; rcases g with ⟨c,k⟩
  have hb : b = c := Sum.inr.inj (congrArg (start n w) hl)
  subst c
  have hleft : fanLeft n w ⟨b,e⟩ = fanLeft n w ⟨b,k⟩ :=
    (radialLabel_bijective n w b).1 (Subtype.ext hl)
  have hright : fanRight n w ⟨b,e⟩ = fanRight n w ⟨b,k⟩ :=
    (radialLabel_bijective n w b).1 (Subtype.ext hr)
  have he : e = k := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Sum.inl.inj (congrArg Subtype.val hleft)
    · exact Sum.inr.inj (congrArg Subtype.val hright)
  cases he
  rfl

def corner (f : FanTriangle n w) (o : Bool) : (boundary n w d).Side :=
  ⟨.inl f,o,if o then (0 : Fin 3) else (2 : Fin 3)⟩

def cornerOut (f : FanTriangle n w) (o : Bool) : Dart n w :=
  if o then leftDart n w f else rightDart n w f

def cornerIn (f : FanTriangle n w) (o : Bool) : Dart n w :=
  if o then rightDart n w f else leftDart n w f

lemma corner_label (f : FanTriangle n w) (o : Bool) :
    (boundary n w d).sideLabel (corner n w d f o) = cornerOut n w f o := by
  cases o <;> rfl

lemma corner_previous_label (f : FanTriangle n w) (o : Bool) :
    rev n w ((boundary n w d).sideLabel ((boundary n w d).next⁻¹ (corner n w d f o))) =
      cornerIn n w f o := by
  cases o <;> rfl

lemma corner_start (f : FanTriangle n w) (o : Bool) :
    start n w ((boundary n w d).sideLabel (corner n w d f o)) = .inr f.1 := by
  cases o <;> rfl

/-- These are precisely the two orientations of the apex corner of an
actual indexed fan triangle. No quotient by generator labels is made. -/
lemma apex_side_corner (f : FanTriangle n w) (o : Bool) (i : Fin 3)
    (ha : isApex n w (start n w ((boundary n w d).sideLabel ⟨.inl f,o,i⟩)) = true) :
    (⟨.inl f,o,i⟩ : (boundary n w d).Side) = corner n w d f o := by
  cases o <;> fin_cases i
  · cases ha
  · simp [Boundary.sideLabel,boundary,side,fanSide,rev_letter,start_letter,isApex] at ha
  · rfl
  · rfl
  · simp [Boundary.sideLabel,boundary,side,fanSide,start_letter,isApex] at ha
  · cases ha

lemma corner_bipartite (f : FanTriangle n w) (o : Bool) :
    dartPart n w (cornerOut n w f o) ≠ dartPart n w (cornerIn n w f o) := by
  cases o
  · change true ≠ false
    decide
  · change false ≠ true
    decide

/-- A reversed pair of apex corner ports determines the SAME fan triangle
with opposite orientation. This is the actual simple bipartite fan graph
fact that rules out a triangle-only two-step link in a reduced picture. -/
lemma reverse_corner_unique {f g : FanTriangle n w} {o p : Bool}
    (hout : cornerOut n w f o = cornerIn n w g p)
    (hin : cornerIn n w f o = cornerOut n w g p) : g = f ∧ p = !o := by
  cases o <;> cases p
  · have he := congrArg (dartPart n w) hout
    cases he
  · exact ⟨(endpoints_injective n w hin hout).symm,rfl⟩
  · exact ⟨(endpoints_injective n w hout hin).symm,rfl⟩
  · have he := congrArg (dartPart n w) hout
    cases he

lemma reverse_corner_index (f : FanTriangle n w) (o : Bool) :
    (boundary n w d).next⁻¹ (corner n w d f (!o)) =
      (boundary n w d).opposite (corner n w d f o) := by
  cases o <;> rfl

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeFanGroup
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate
variable {H : Type*} [_root_.Group H]

lemma Path.eval_potential (U : Vertex → H) (l : Field → H)
    {a b : Vertex} (p : Path a b)
    (h : ∀ f ∈ p.fields, U (source f) * l f = U (target f)) :
    U a * p.eval l id = U b := by
  induction p with
  | nil => simp [Path.eval]
  | @cons a b c s p ih =>
    have hs := h s.field List.mem_cons_self
    have ht : U a * s.value l id = U b := by
      cases hh : s.forward
      · obtain ⟨ha,hb⟩ := s.endpoints_neg hh
        rw [ha,hb] at hs
        simpa only [Step.value,hh,Bool.false_eq_true,ite_false,id_eq] using
          (eq_mul_inv_iff_mul_eq.mpr hs).symm
      · obtain ⟨ha,hb⟩ := s.endpoints_pos hh
        rw [ha,hb] at hs
        simpa only [Step.value,hh,ite_true,id_eq] using hs
    rw [Path.eval,← mul_assoc,ht]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf))

lemma Path.eval_comp {n : ℕ} (l : Field → LetterPresentation.Alphabet n)
    (r : LetterPresentation.Alphabet n → H) {a b : Vertex} (p : Path a b) :
    p.eval (r ∘ l) id = p.eval l r := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [Path.eval,Step.value,Function.comp_apply,id_eq,ih]

end MasterGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

def radialValue (b : Fan n w) (v : FanVertex b.val.1) : H := c (.inr ⟨b,v⟩,true)

include hc hcell in
lemma fanTriangle_relation (f : FanTriangle n w) :
    radialValue n w c f.1 (fanLeft n w f) * c (letterDart n w (fanLetter n w f)) =
      radialValue n w c f.1 (fanRight n w f) := by
  have he := hcell (.inl f)
  change c (.inr ⟨f.1,fanLeft n w f⟩,true) *
    (c (letterDart n w (fanLetter n w f)) *
      (c (.inr ⟨f.1,fanRight n w f⟩,false) * 1)) = 1 at he
  have hr := hc (.inr ⟨f.1,fanRight n w f⟩,true)
  change c (.inr ⟨f.1,fanRight n w f⟩,false) = _ at hr
  rw [hr,mul_one,← mul_assoc] at he
  exact mul_inv_eq_one.mp he

def fanPotential (b : Fan n w) : MasterGraph.Vertex → H
  | .inl v => if hv : IsFanVertex b.val.1 v then radialValue n w c b ⟨v,hv⟩ else 1
  | .inr _ => 1

include hc hcell in
lemma fanPotential_edge (b : Fan n w) (e : IncidenceTemplate.Edge) (he : e ∈ fan b.val.1) :
    fanPotential n w c b (MasterGraph.source (.inl e)) *
      c (letterDart n w (b.val.2 ⟨.inl e,by simpa [rowSupport] using he⟩)) =
    fanPotential n w c b (MasterGraph.target (.inl e)) := by
  have hf := fanTriangle_relation n w d c hc hcell ⟨b,⟨e,he⟩⟩
  simpa only [fanPotential,MasterGraph.source,MasterGraph.target,
    dite_eq_left (edge_fan_vertices e b.val.1 he).1,
    dite_eq_left (edge_fan_vertices e b.val.1 he).2,
    fanLetter,fanLeft,fanRight] using hf

include hc hcell in
lemma fan_relator_value (l : Field → Alphabet n) (i : Fin 7)
    (present : w (TableModel.row rowSupport l (.inl i)) = true)
    (v : MasterGraph.Vertex) (p : MasterGraph.Path v v)
    (fields : p.fields.toFinset ⊆ rowSupport (.inl i)) :
    p.eval l (c ∘ letterDart n w) = 1 := by
  let b : Fan n w := ⟨⟨i,fun f => l f.val⟩,present⟩
  have hp : fanPotential n w c b v * p.eval ((c ∘ letterDart n w) ∘ l) id =
      fanPotential n w c b v := by
    apply p.eval_potential
    intro f hf
    have hh : f ∈ (fan i).map Function.Embedding.inl := fields (List.mem_toFinset.mpr hf)
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hh
    exact fanPotential_edge n w d c hc hcell b e he
  rw [MasterGraph.Path.eval_comp] at hp
  exact mul_left_cancel (hp.trans (mul_one _).symm)

end ConeSkeleton
end HyperbolicObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeWalkTarget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Actual non-top cells; these faces must not be split during macro surgery. -/
abbrev FrozenCell := FanTriangle n w ⊕ (Square n w ⊕ Six n d)

def frozenCell : FrozenCell n w d → Cell n w d
  | .inl f => .inl f
  | .inr e => .inr (.inr e)

def frozenBoundary : PolygonTarget.Boundary (FrozenCell n w d) (Dart n w) (Vertex n w) where
  size c := size n w d (frozenCell n w d c)
  positive cell := size_positive n w d (frozenCell n w d cell)
  label c := side n w d (frozenCell n w d c)
  start := start n w
  rev := rev n w
  inv := rev_rev n w
  closed cell := side_closed n w d (frozenCell n w d cell)

abbrev WalkStep := (Top n w × MacroGraph.graph.Dart) ⊕ (frozenBoundary n w d).Side
abbrev WalkKind := Top n w ⊕ FrozenCell n w d
abbrev WalkVertex := (Top n w × MacroGraph.Vertex) ⊕ Vertex n w

def walkKind : WalkStep n w d → WalkKind n w d
  | .inl s => .inl s.1
  | .inr s => .inr s.1

def walkFree : WalkKind n w d → Bool
  | .inl _ => true
  | .inr _ => false

def walkFront : WalkStep n w d → WalkVertex n w
  | .inl s => .inl (s.1,s.2.fst)
  | .inr s => .inr (start n w ((frozenBoundary n w d).sideLabel s))

def walkBack : WalkStep n w d → WalkVertex n w
  | .inl s => .inl (s.1,s.2.snd)
  | .inr s => .inr (start n w (rev n w ((frozenBoundary n w d).sideLabel s)))

def walkVertex : WalkVertex n w → Vertex n w
  | .inl s => macroVertex n w s.1 s.2
  | .inr v => v

def walkLabel : WalkStep n w d → Dart n w
  | .inl s => macroStep n w s.1 s.2.adj
  | .inr s => (frozenBoundary n w d).sideLabel s

def walkOpposite : WalkStep n w d → WalkStep n w d
  | .inl s => .inl (s.1,s.2.symm)
  | .inr s => .inr ((frozenBoundary n w d).opposite s)

lemma walkOpposite_kind (s : WalkStep n w d) :
    walkKind n w d (walkOpposite n w d s) = walkKind n w d s := by
  cases s <;> rfl

lemma walkOpposite_label (s : WalkStep n w d) :
    walkLabel n w d (walkOpposite n w d s) = rev n w (walkLabel n w d s) := by
  rcases s with s | s
  · exact macroStep_reverse n w s.1 s.2.adj
  · exact (frozenBoundary n w d).edge_opposite s

lemma walkOpposite_front (s : WalkStep n w d) :
    walkFront n w d (walkOpposite n w d s) = walkBack n w d s := by
  rcases s with s | s
  · rfl
  · change Sum.inr (start n w ((frozenBoundary n w d).sideLabel
        ((frozenBoundary n w d).opposite s))) = _
    rw [(frozenBoundary n w d).edge_opposite]; rfl

lemma walkOpposite_back (s : WalkStep n w d) :
    walkBack n w d (walkOpposite n w d s) = walkFront n w d s := by
  rcases s with s | s
  · rfl
  · change Sum.inr (start n w (rev n w ((frozenBoundary n w d).sideLabel
        ((frozenBoundary n w d).opposite s)))) = _
    rw [(frozenBoundary n w d).edge_opposite]
    change Sum.inr (start n w (rev n w (rev n w _))) = _
    rw [rev_rev]; rfl

lemma walk_loopless (s : WalkStep n w d) (hs : walkFree n w d (walkKind n w d s) = true) :
    walkFront n w d s ≠ walkBack n w d s := by
  rcases s with s | s
  · intro he
    exact s.2.fst_ne_snd (congrArg Prod.snd (Sum.inl.inj he))
  · cases hs

lemma walk_simple (s t : WalkStep n w d) (hs : walkFree n w d (walkKind n w d s) = true)
    (hk : walkKind n w d s = walkKind n w d t)
    (hf : walkFront n w d s = walkFront n w d t)
    (hb : walkBack n w d s = walkBack n w d t) : s = t := by
  rcases s with s | s
  · rcases t with t | t
    · have hf' : s.2.fst = t.2.fst :=
        congrArg (fun q : Top n w × MacroGraph.Vertex => q.2) (Sum.inl.inj hf)
      have hb' : s.2.snd = t.2.snd :=
        congrArg (fun q : Top n w × MacroGraph.Vertex => q.2) (Sum.inl.inj hb)
      exact congrArg Sum.inl (Prod.ext (Sum.inl.inj hk)
        (SimpleGraph.Dart.ext s.2 t.2 (Prod.ext hf' hb')))
    · cases hk
  · cases hs

variable {A : Type*} [AddCommGroup A]

/-- A frozen oriented face contributes its cellular coefficient once, at its
zero-th POSITION, not once per side. Top steps contribute their individually
indexed oriented elementary cone triangles. -/
def walkWeight (c : Top n w → MacroGraph.graph.Dart → A) (f : FrozenCell n w d → A) :
    WalkStep n w d → A
  | .inl s => c s.1 s.2
  | .inr s => if s.2.2.val = 0 then (frozenBoundary n w d).weight f s else 0

lemma walkWeight_opposite (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) (s : WalkStep n w d) :
    walkWeight n w d c f s + walkWeight n w d c f (walkOpposite n w d s) = 0 := by
  rcases s with s | ⟨s,b,i⟩
  · change c s.1 s.2 + c s.1 s.2.symm = 0
    rw [hc,add_neg_cancel]
  · by_cases hi : i.val = 0 <;> cases b <;> simp [walkWeight,walkOpposite,PolygonTarget.Boundary.opposite,
      PolygonTarget.Boundary.weight,hi]

/-- Literal target for the actual top occurrences and their subdivided macro
edges. No simple-cycle or normal-picture assertion is included in this data.
In particular two DISTINCT top polygons using a common indexed cone side are
recognized as cancellable. -/
def walkTarget (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) :
    WalkCellTarget (WalkStep n w d) (WalkKind n w d) (WalkVertex n w)
      (Dart n w) (Vertex n w) A where
  kind := walkKind n w d
  free := walkFree n w d
  front := walkFront n w d
  back := walkBack n w d
  vertex := walkVertex n w
  label := walkLabel n w d
  start := start n w
  rev := rev n w
  rev_rev := rev_rev n w
  front_label := by
    rintro (s | s)
    · exact macroStep_start n w s.1 s.2.adj
    · rfl
  back_label := by
    rintro (s | s)
    · exact macroStep_end n w s.1 s.2.adj
    · rfl
  opposite := walkOpposite n w d
  opposite_kind := walkOpposite_kind n w d
  opposite_front := walkOpposite_front n w d
  opposite_back := walkOpposite_back n w d
  opposite_label := walkOpposite_label n w d
  loopless := walk_loopless n w d
  simple := walk_simple n w d
  weight := walkWeight n w d c f
  opposite_weight := fun s _ => walkWeight_opposite n w d c hc f s

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeFrozenTarget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

private def freeReverse : Perm (Top n w × MacroGraph.graph.Dart) where
  toFun s := (s.1,s.2.symm)
  invFun s := (s.1,s.2.symm)
  left_inv := by intro s; rcases s with ⟨a,e⟩; rfl
  right_inv := by intro s; rcases s with ⟨a,e⟩; rfl

variable {A : Type*} [AddCommGroup A]

def walkFrozenTarget (c : Top n w → MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A) :
    FrozenTarget (walkTarget n w d c hc f) where
  next := Equiv.sumCongr 1 (frozenBoundary n w d).next
  reverse := Equiv.sumCongr (freeReverse n w) (frozenBoundary n w d).opposite
  reverse_eq := by rintro (s | s) <;> rfl
  reverse_sq := by
    apply Equiv.ext
    rintro (⟨a,e⟩ | ⟨a,b,i⟩)
    · rfl
    · cases b <;> rfl
  reverse_next := by
    rintro (s | s)
    · rfl
    · exact congrArg Sum.inr ((frozenBoundary n w d).reverse_next s)
  opposite_cycle := by
    let F : WalkStep n w d → Option (Top n w × MacroGraph.graph.Dart) :=
      fun s => match s with | .inl a => some a | .inr _ => none
    let G : WalkStep n w d → Option Bool :=
      fun s => match s with | .inl _ => none | .inr a => some a.2.1
    have hF : ∀ s, F ((Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next) s) = F s := by
      rintro (s | s) <;> rfl
    have hG : ∀ s, G ((Equiv.sumCongr (1 : Perm (Top n w × MacroGraph.graph.Dart)) (frozenBoundary n w d).next) s) = G s := by
      rintro (s | s) <;> rfl
    rintro (⟨a,e⟩ | ⟨a,b,i⟩) h
    · have hh := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Option (Top n w × MacroGraph.graph.Dart)))) hF h)
      have he : e = e.symm := congrArg Prod.snd (Option.some.inj hh)
      exact e.fst_ne_snd (congrArg (fun e : MacroGraph.graph.Dart => e.fst) he)
    · have hh := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Option Bool))) hG h)
      cases b <;> cases hh
  opposite_weight := by
    rintro (s | s)
    · exact walkWeight_opposite n w d c hc f (.inl s)
    · exact walkWeight_opposite n w d c hc f (.inr s)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end
