-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0200
import OAI.Fused.B0218
import OAI.Fused.B0217
import OAI.Fused.B0064
import OAI.Fused.B0008

-- SOURCE OAI.Geometry.HyperbolicGroups.ActualWeights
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

lemma top_count_le_slot (a : Top n w) (i : Fin 7) :
    Fintype.card (KindFace n w d c hc f P select (.inl a)) ≤
      (indexedFanData n w d c hc f P select (slot n w a i) hs hm hred hrad).weight := by
  by_cases he : Nonempty (KindFace n w d c hc f P select (.inl a))
  · let F := Classical.choice he
    let ao : SelectedOccurrence n w d c hc f P select := ⟨a,F.val,F.property⟩
    let b := slot n w a i
    let D := indexedFanData n w d c hc f P select b hs hm hred hrad
    let g : KindFace n w d c hc f P select (.inl a) →
        {H : SelectedTop n w d c hc f P select b // D.occurrence H = ao} := fun H =>
      ⟨⟨H.val,H.property.1,a,H.property.2,i,rfl⟩,by
        apply Subtype.ext
        exact Sum.inl.inj ((selectedOccurrence_kind n w d c hc f P select b _).symm.trans H.property.2)⟩
    have hcount : Fintype.card (KindFace n w d c hc f P select (.inl a)) ≤ D.multiplicity ao := by
      apply Fintype.card_le_of_injective g
      intro H K h
      exact Subtype.ext (congrArg (fun z => z.val.val) h)
    exact hcount.trans ((Finset.le_sup (f := D.multiplicity) (Finset.mem_univ ao)).trans (le_max_right _ _))
  · have hi : IsEmpty (KindFace n w d c hc f P select (.inl a)) := not_nonempty_iff.mp he
    have hzero : Fintype.card (KindFace n w d c hc f P select (.inl a)) = 0 := Fintype.card_eq_zero_iff.mpr hi
    rw [hzero]
    exact Nat.zero_le _

lemma indexed_weight_congr {b b' : Fan n w} (h : b = b') :
    (indexedFanData n w d c hc f P select b hs hm hred hrad).weight =
    (indexedFanData n w d c hc f P select b' hs hm hred hrad).weight := by
  cases h
  rfl

/-- Weights are the literal selected-face multiplicities and maximum of actual
apex count / same-top slot multiplicity. No contact capacity is a field. -/
def actualWeights : (occurrenceShape n w).Weights (v := Fintype.card (Six n d)) where
  top := fun a => Fintype.card (KindFace n w d c hc f P select (.inl ((enumTop n w).symm a)))
  fan := fun b => (indexedFanData n w d c hc f P select ((enumFan n w).symm b) hs hm hred hrad).weight
  square := fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl ((enumSquare n w).symm q)))))
  six := fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr ((enumSix n d).symm q)))))
  slot := by
    intro a i
    change _ ≤ (indexedFanData n w d c hc f P select
      ((enumFan n w).symm ((enumFan n w) (slot n w ((enumTop n w).symm a) i))) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact top_count_le_slot n w d c hc f P select hs hm hred hrad _ i

lemma actual_position_capacity (hb : P.NoBigon) (p : RawPosition n w d) :
    Fintype.card (RawPositionSide n w d c hc f P select p) ≤
      (actualWeights n w d c hc f P select hs hm hred hrad).position (rawToPosition n w d p) := by
  rcases p with a | (g | (⟨q,i⟩ | ⟨q,i⟩))
  · have hh := raw_multiplicity_le_faces n w d c hc f P select hs hb hm (.inl a)
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_fan_multiplicity_le n w d c hc f P select hm hred hrad g
    change _ ≤ (indexedFanData n w d c hc f P select
      ((enumFan n w).symm ((enumFan n w) g.1)) hs hm hred hrad).weight
    rw [indexed_weight_congr n w d c hc f P select hs hm hred hrad ((enumFan n w).symm_apply_apply _)]
    exact hh.trans (le_max_left _ _)
  · have hh := raw_multiplicity_le_faces n w d c hc f P select hs hb hm (.inr (.inr (.inl (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh
  · have hh := raw_multiplicity_le_faces n w d c hc f P select hs hb hm (.inr (.inr (.inr (q,i))))
    simp only [← Nat.card_eq_fintype_card] at hh
    simpa only [actualWeights,Occurrences.Shape.Weights.position,rawToPosition,Equiv.symm_apply_apply,
      rawRepresentative,walkKind,FanLink.IndexedFanData.weight, ← Nat.card_eq_fintype_card] using hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualContact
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

def selectedDart (x : P.Dart) : Prop := select (P.faceClass x) = true
def rawDart (x : P.Dart) : Prop := isLetter n w (walkLabel n w d (P.index x)) = true
lemma rawDart_pair (x : P.Dart) : rawDart n w d c hc f P (P.pairing.edge x) ↔ rawDart n w d c hc f P x := by
  unfold rawDart
  have h : walkLabel n w d (P.index (P.pairing.edge x)) = rev n w (walkLabel n w d (P.index x)) := P.paired x
  rw [h]
  rfl

abbrev ActualContact := P.pairing.Contact (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
abbrev ActualRawSide := PictureMap.SelectedSide (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
abbrev ActualRawBoundary := P.pairing.BoundarySide (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
def contactLeft (e : ActualContact n w d c hc f P select) := rawToPosition n w d (rawPosition n w d (P.index e.val))
def contactRight (e : ActualContact n w d c hc f P select) := rawToPosition n w d (rawPosition n w d (P.index (P.pairing.edge e.val)))

lemma actual_contact_ne (hred : P.FullyReduced) (e : ActualContact n w d c hc f P select) :
    contactLeft n w d c hc f P select e ≠ contactRight n w d c hc f P select e := by
  intro h
  exact contact_different n w d c hc f P hred e.val e.property.1 ((rawToPosition_injective n w d) h)

lemma actual_contact_value (e : ActualContact n w d c hc f P select) :
    (occurrenceValues n w d (contactLeft n w d c hc f P select e)).1 =
      (occurrenceValues n w d (contactRight n w d c hc f P select e)).1 := by
  have hl := raw_label_value n w d (P.index e.val) e.property.1
  have hr := raw_label_value n w d (P.index (P.pairing.edge e.val))
    ((rawDart_pair n w d c hc f P e.val).mpr e.property.1)
  have he := congrArg Prod.fst (P.paired e.val)
  have hh : Sum.inl ((occurrenceValues n w d (contactRight n w d c hc f P select e)).1) =
      (Sum.inl ((occurrenceValues n w d (contactLeft n w d c hc f P select e)).1) : ConeSkeleton.Edge n w) := by
    exact hr.symm.trans (he.trans hl)
  exact (Sum.inl.inj hh).symm

variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_contact_capacity (hb : P.NoBigon) (p : (occurrenceShape n w).Pos (Fintype.card (Six n d))) :
    (Finset.univ.filter (fun e : ActualContact n w d c hc f P select =>
      contactLeft n w d c hc f P select e = p ∨ contactRight n w d c hc f P select e = p)).card ≤
      (actualWeights n w d c hc f P select hs hm hred hrad).position p := by
  obtain ⟨r,rfl⟩ := rawToPosition_surjective n w d p
  have heq (e : ActualContact n w d c hc f P select) :
      (contactLeft n w d c hc f P select e = rawToPosition n w d r ∨
      contactRight n w d c hc f P select e = rawToPosition n w d r) ↔
      (rawPosition n w d (P.index e.val) = r ∨ rawPosition n w d (P.index (P.pairing.edge e.val)) = r) := by
    simp only [contactLeft,contactRight,(rawToPosition_injective n w d).eq_iff]
  simp_rw [heq]
  rw [← Fintype.card_subtype]
  have hh := P.pairing.contact_capacity (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
    (rawDart_pair n w d c hc f P) (fun x => rawPosition n w d (P.index x)) r
  have hcard : Fintype.card (PictureMap.PositionSide (selectedDart n w d c hc f P select)
      (rawDart n w d c hc f P) (fun x => rawPosition n w d (P.index x)) r) =
      Fintype.card (RawPositionSide n w d c hc f P select r) := by
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨x.val.val,x.val.property.2,x.val.property.1,x.property⟩
            invFun := fun x => ⟨⟨x.val,x.property.2.1,x.property.1⟩,x.property.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hcard] at hh
  simpa only [← Nat.card_eq_fintype_card] using
    hh.trans (actual_position_capacity n w d c hc f P select hs hm hred hrad hb r)

/-- The contact-counting estimate for the literal normalized mixed picture.
Only the stochastic rank event and layer-size bounds remain here; no side
capacity, radial accounting, or label-incidence premise is assumed. -/
theorem actual_contact_bound {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (ht : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).TopAt j) ≤ M)
    (hf : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).SquareAt j) ≤ M)
    (hv : ∀ j, Fintype.card ((actualWeights n w d c hc f P select hs hm hred hrad).SixAt j) ≤ M) :
    let W := actualWeights n w d c hc f P select hs hm hred hrad
    (Fintype.card (ActualContact n w d c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
      (2-δ) * (∑ q, (W.square q : ℝ)) + (3-δ) * (∑ q, (W.six q : ℝ)) := by
  let W := actualWeights n w d c hc f P select hs hm hred hrad
  let K := Finset.univ.sup W.top + Finset.univ.sup W.fan + Finset.univ.sup W.square + Finset.univ.sup W.six
  have htK (a) : W.top a ≤ K := by
    have h := Finset.le_sup (f := W.top) (Finset.mem_univ a)
    dsimp [K]; omega
  have hfK (b) : W.fan b ≤ K := by
    have h := Finset.le_sup (f := W.fan) (Finset.mem_univ b)
    dsimp [K]; omega
  have hqK (q) : W.square q ≤ K := by
    have h := Finset.le_sup (f := W.square) (Finset.mem_univ q)
    dsimp [K]; omega
  have hvK (q) : W.six q ≤ K := by
    have h := Finset.le_sup (f := W.six) (Finset.mem_univ q)
    dsimp [K]; omega
  exact W.contact_bound_local hgood ht hf hq hv (occurrenceValues n w d)
    (occurrence_row_injective n w d) (occurrence_present n w d) htK hfK hqK hvK
    (contactLeft n w d c hc f P select) (contactRight n w d c hc f P select)
    (actual_contact_ne n w d c hc f P select hred) (actual_contact_value n w d c hc f P select)
    (by
      intro p
      convert actual_contact_capacity n w d c hc f P select hs hm hred hrad hb p using 1
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

lemma actual_boundary_contacts_eq :
    Fintype.card (ActualRawBoundary n w d c hc f P select) +
      2 * Fintype.card (ActualContact n w d c hc f P select) =
    Fintype.card (ActualRawSide n w d c hc f P select) :=
  P.pairing.boundary_contacts_eq (selectedDart n w d c hc f P select) (rawDart n w d c hc f P)
    (rawDart_pair n w d c hc f P)

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualFaceCounts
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

lemma count_faces_in {K : Type*} [Fintype K] (g : K → WalkKind n w d) (hg : Function.Injective g) :
    (∑ k, Fintype.card (KindFace n w d c hc f P select (g k))) =
      Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = g k} := by
  rw [← Fintype.card_sigma]
  let v : (Σ k, KindFace n w d c hc f P select (g k)) →
      {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = g k} :=
    fun p => ⟨p.2.val,p.2.property.1,p.1,p.2.property.2⟩
  apply Fintype.card_congr (Equiv.ofBijective v ?_)
  constructor
  · rintro ⟨k,F⟩ ⟨l,G⟩ h
    have hFG : F.val = G.val := congrArg Subtype.val h
    have hkl : k = l := hg (F.property.2.symm.trans ((congrArg P.faceKind hFG).trans G.property.2))
    subst l
    have hh : F = G := Subtype.ext hFG
    subst G
    rfl
  · rintro ⟨F,hF,k,hk⟩
    exact ⟨⟨k,F,hF,hk⟩,rfl⟩

abbrev SelectedFace := {F : P.Face // select F = true}
noncomputable instance : Fintype (SelectedFace n w d c hc f P select) := Fintype.ofFinite _

def actualTopCount : ℕ := Fintype.card (SelectedTopFace n w d c hc f P select)
def actualTriangleCount : ℕ := Fintype.card (SelectedTriangleFace n w d c hc f P select)
def actualSquareCount : ℕ := ∑ q : Square n w, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl q))))
def actualSixCount : ℕ := ∑ q : Six n d, Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr q))))
def actualArea : ℕ := Fintype.card (SelectedFace n w d c hc f P select)

lemma sum_top_count : (∑ a : Top n w, Fintype.card (KindFace n w d c hc f P select (.inl a))) =
    actualTopCount n w d c hc f P select := by
  simpa only [actualTopCount,← Nat.card_eq_fintype_card] using
    count_faces_in n w d c hc f P select Sum.inl Sum.inl_injective
lemma sum_triangle_count : (∑ g : FanTriangle n w, Fintype.card (KindFace n w d c hc f P select (.inr (.inl g)))) =
    actualTriangleCount n w d c hc f P select := by
  simpa only [actualTriangleCount,Function.comp_apply,← Nat.card_eq_fintype_card] using
    count_faces_in n w d c hc f P select (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)

lemma actual_area_eq : actualArea n w d c hc f P select = actualTopCount n w d c hc f P select +
    actualTriangleCount n w d c hc f P select + actualSquareCount n w d c hc f P select +
    actualSixCount n w d c hc f P select := by
  have hh := count_faces_in n w d c hc f P select id Function.injective_id
  have he : Fintype.card {F : P.Face // select F = true ∧ ∃ k, P.faceKind F = id k} =
      actualArea n w d c hc f P select := by
    apply Fintype.card_congr
    exact { toFun := fun F => ⟨F.val,F.property.1⟩
            invFun := fun F => ⟨F.val,F.property,P.faceKind F.val,rfl⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [he] at hh
  simp only [id_eq,Fintype.sum_sum_type] at hh
  rw [sum_top_count n w d c hc f P select,sum_triangle_count n w d c hc f P select] at hh
  unfold actualSquareCount actualSixCount
  omega

variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

lemma actual_weights_top : (∑ a, (actualWeights n w d c hc f P select hs hm hred hrad).top a) =
    actualTopCount n w d c hc f P select := by
  change (∑ a, Fintype.card (KindFace n w d c hc f P select (.inl ((enumTop n w).symm a)))) = _
  exact (Equiv.sum_comp (enumTop n w).symm (fun a => Fintype.card (KindFace n w d c hc f P select (.inl a)))).trans
    (sum_top_count n w d c hc f P select)
lemma actual_weights_square : (∑ q, (actualWeights n w d c hc f P select hs hm hred hrad).square q) =
    actualSquareCount n w d c hc f P select := by
  exact Equiv.sum_comp (enumSquare n w).symm (fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inl q)))))
lemma actual_weights_six : (∑ q, (actualWeights n w d c hc f P select hs hm hred hrad).six q) =
    actualSixCount n w d c hc f P select := by
  exact Equiv.sum_comp (enumSix n d).symm (fun q => Fintype.card (KindFace n w d c hc f P select (.inr (.inr (.inr q)))))
lemma actual_weights_fan : (∑ b, (actualWeights n w d c hc f P select hs hm hred hrad).fan b) =
    ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).weight := by
  exact Equiv.sum_comp (enumFan n w).symm (fun b => (indexedFanData n w d c hc f P select b hs hm hred hrad).weight)

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end
