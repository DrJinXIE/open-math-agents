-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0231b
import OAI.Geometry.HyperbolicGroups.RelativeApexAggregate
import OAI.Geometry.HyperbolicGroups.RelativeLayers
import OAI.Geometry.HyperbolicGroups.RelativeRawAccount
import OAI.Fused.B0008
import OAI.Fused.B0141
import OAI.Fused.B0217
import OAI.Fused.B0154
import OAI.Fused.B0213

-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeFragment
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate.Occurrences.Shape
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
variable (hsel : InteriorSelection n w d ell hell word c hc f P select)
variable (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

def actualFanWeight := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).weight
def actualPayments := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).payments
def actualPartialCount := ∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).partialCount
def actualBoundary := Fintype.card (ActualRawBoundary n w d ell hell word c hc f P select) +
  Fintype.card (RadialBoundarySide n w d ell hell word c hc f P select)

include hsel in
lemma actual_contacts_le {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) :
    (Fintype.card (ActualContact n w d ell hell word c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * actualTopCount n w d ell hell word c hc f P select +
      (2-α) * actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad +
      (2-δ) * actualSquareCount n w d ell hell word c hc f P select +
      (3-δ) * actualSixCount n w d ell hell word c hc f P select := by
  have hl := actual_layer_bounds n w d ell hell word c hc f P select hs hm hred hrad hsel hb hM
  have hh := actual_contact_bound n w d ell hell word c hc f P select hsel hs hm hred hrad hgood hb
    (fun j => (hl j).1) (fun j => (hl j).2.1) (fun j => (hl j).2.2.1) (fun j => (hl j).2.2.2)
  dsimp only at hh
  have ht : (∑ a, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).top a : ℝ)) =
      actualTopCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_top n w d ell hell word c hc f P select hs hm hred hrad
  have hf : (∑ b, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).fan b : ℝ)) =
      actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad := by
    exact_mod_cast actual_weights_fan n w d ell hell word c hc f P select hs hm hred hrad
  have hq : (∑ q, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).square q : ℝ)) =
      actualSquareCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_square n w d ell hell word c hc f P select hs hm hred hrad
  have hv : (∑ q, ((actualWeights n w d ell hell word c hc f P select hs hm hred hrad).six q : ℝ)) =
      actualSixCount n w d ell hell word c hc f P select := by
    exact_mod_cast actual_weights_six n w d ell hell word c hc f P select hs hm hred hrad
  rwa [ht,hf,hq,hv] at hh

include hs hm hred hrad hsel in
/-- The full fragment estimate for the literal normalized mixed
picture, for any selected interior faces, with boundary contacts to the protected exterior counted. All counts, weights, normal fan links,
indexed coincidences and size bounds are produced, not assumed. -/
theorem actual_fragment_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d ell hell word c hc f P select ≤ M) :
    defectConstant α β δ * actualArea n w d ell hell word c hc f P select ≤
      actualBoundary n w d ell hell word c hc f P select := by
  have hI := actual_contacts_le n w d ell hell word c hc f P select hsel hs hm hred hrad hgood hb hM
  have hA := actual_nominal_apex n w d ell hell word c hc f P select hs hm hred hrad hb
  have hQ := actual_triangles_le n w d ell hell word c hc f P select hs hm hred hrad
  have hJ := actual_partial_le n w d ell hell word c hc f P select hs hm hred hrad
  have hR := actual_raw_lower n w d ell hell word c hc f P select hs hm hred hrad hb
  have hC := actual_boundary_contacts_eq n w d ell hell word c hc f P select
  rw [← hC] at hR
  have hT := selectedTriangles_eq n w d ell hell word c hc f P select hs hm hred hrad hb
  have hu : @Finset.univ (Fan n w) (Subtype.fintype _) =
      @Finset.univ (Fan n w) inferInstance := by ext x; simp
  try simp only [hu] at hA hQ hJ hT
  have hA' : 3*(actualTopCount n w d ell hell word c hc f P select : ℝ) +
      2*((actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad : ℝ)-7*actualTopCount n w d ell hell word c hc f P select) ≤
      ((actualTriangleCount n w d ell hell word c hc f P select : ℝ)+actualPayments n w d ell hell word c hc f P select hs hm hred hrad)/2 +
      2*actualPartialCount n w d ell hell word c hc f P select hs hm hred hrad := by
    have ht' : (∑ b : Fan n w, ((indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles : ℝ)) =
        actualTriangleCount n w d ell hell word c hc f P select := by
      have ht0 : (∑ b : Fan n w, (indexedFanData n w d ell hell word c hc f P select b hs hm hred hrad).triangles) =
          actualTriangleCount n w d ell hell word c hc f P select := by
        simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using hT.symm
      exact_mod_cast ht0
    simpa only [actualTopCount,actualFanWeight,actualPayments,actualPartialCount,Nat.cast_sum,ht',← Nat.card_eq_fintype_card] using hA
  have hQ' : actualTriangleCount n w d ell hell word c hc f P select ≤
      5 * actualFanWeight n w d ell hell word c hc f P select hs hm hred hrad := by
    change Fintype.card (SelectedTriangleFace n w d ell hell word c hc f P select) ≤ _
    rw [hT]
    simpa only [actualFanWeight] using hQ
  change 2 * actualPartialCount n w d ell hell word c hc f P select hs hm hred hrad ≤ _ at hJ
  rw [actual_area_eq n w d ell hell word c hc f P select hsel]
  exact fragment_numeric_bound ha _ _ _ _ _ _ _ _ _ _ hI hA' hQ' hJ hR

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativePartitionEstimate
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace HyperbolicObstruction.ConeSkeleton.RelDisk

section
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

lemma actual_boundary_card (select : P.Face → Bool) :
    actualBoundary n w d ell hell word c hc f P select =
      Fintype.card {x : P.Dart // select (P.faceClass x) = true ∧
        select (P.faceClass (P.pairing.edge x)) ≠ true} := by
  rw [actualBoundary,← Fintype.card_sum]
  let g : ActualRawBoundary n w d ell hell word c hc f P select ⊕ RadialBoundarySide n w d ell hell word c hc f P select →
      {x : P.Dart // select (P.faceClass x) = true ∧ select (P.faceClass (P.pairing.edge x)) ≠ true} :=
    Sum.elim (fun x => ⟨x.val,x.property.2⟩) (fun x => ⟨x.val,x.property.2⟩)
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext he)
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hx
      dsimp only [walkRadial] at hy
      rw [he,hy] at hx
      cases hx
    · have hx := x.property.1
      have hy := y.property.1
      change x.val = y.val at he
      dsimp only [rawDart] at hy
      dsimp only [walkRadial] at hx
      rw [he,hy] at hx
      cases hx
    · exact congrArg Sum.inr (Subtype.ext he)
  · rintro ⟨x,hx,he⟩
    cases hr : isLetter n w ((target n w d ell hell word c hc f).label (P.index x)) with
    | false => exact ⟨.inr ⟨x,hr,hx,he⟩,rfl⟩
    | true => exact ⟨.inl ⟨x,hr,hx,he⟩,rfl⟩

end

open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))

/-- Literal interior cells: the exterior cell kind is not selected. -/
def Interior (F : P.Face) : Prop := ∃ k, P.faceKind F = .inl k
abbrev InteriorFace := {F : P.Face // Interior n w d ell hell word c hc f P F}
instance : Fintype (InteriorFace n w d ell hell word c hc f P) := Fintype.ofFinite _

lemma interior_iff (x : P.Dart) : Interior n w d ell hell word c hc f P (P.faceClass x) ↔
    ¬ (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
      (letterWordClosed n w ell word) (P.index x) := by
  change (∃ k, (target n w d ell hell word c hc f).kind (P.index x) = .inl k) ↔ _
  cases hi : P.index x with
  | inl s =>
    change (∃ k, (Sum.inl (walkKind n w d s) : WalkKind n w d ⊕ Unit) = .inl k) ↔ ¬ False
    exact ⟨fun _ => not_false,fun _ => ⟨_,rfl⟩⟩
  | inr s =>
    change (∃ k, (Sum.inr () : WalkKind n w d ⊕ Unit) = .inl k) ↔ ¬ True
    simp only [Sum.inr_ne_inl,exists_false,not_true]

variable {I : Type*} (part : P.Face → I)
def partSelect (i : I) (F : P.Face) : Bool :=
  decide (Interior n w d ell hell word c hc f P F ∧ part F = i)

lemma part_interior (i : I) : InteriorSelection n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) := by
  intro F hF
  exact (of_decide_eq_true hF).1

lemma part_area (i : I) : actualArea n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) =
    Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} := by
  apply Fintype.card_congr
  exact {
    toFun := fun F => ⟨⟨F.val,(of_decide_eq_true F.property).1⟩,(of_decide_eq_true F.property).2⟩
    invFun := fun F => ⟨F.val.val,decide_eq_true ⟨F.val.property,F.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma part_boundary (i : I) : actualBoundary n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i) =
    Fintype.card (RelativePartBoundary P.pairing
      (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass) i) := by
  rw [actual_boundary_card]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro x
  simp only [partSelect,ne_eq,decide_eq_true_eq,Function.comp_apply]
  tauto

variable [Fintype I]

lemma sum_part_area : (∑ i, actualArea n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)) =
    Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
  simp only [part_area]
  exact sum_part_sizes (fun F : InteriorFace n w d ell hell word c hc f P => part F.val)

lemma sum_part_boundary : (∑ i, actualBoundary n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)) =
    Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) +
      2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  simp only [part_boundary]
  exact sum_relative_part_boundary P.pairing _ _

/-- The genuine relative summation identity applied to all small fragments.
This does NOT assume that a low-cut partition exists. -/
theorem actual_partition_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P) ≤
      (Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) : ℝ) +
      2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  have hi (i : I) := actual_fragment_bound n w d ell hell word c hc f P
    (partSelect n w d ell hell word c hc f P part i)
    (part_interior n w d ell hell word c hc f P part i) hs hm hred hrad ha hgood hb
    (by rw [part_area]; exact hM i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_part_area,sum_part_boundary] at h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeInteriorCount
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((target n w d ell hell word c hc f).label ∘ P.index) =
    List.ofFn (letterDart n w ∘ word))
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) (P.index x) ↔ x ∈ xs)

include hw in
lemma exterior_length : xs.length = ell := by
  simpa only [List.length_map,List.length_ofFn] using congrArg List.length hw

include ht in
lemma interior_mem (x : P.Dart) : Interior n w d ell hell word c hc f P (P.faceClass x) ↔ x ∉ xs := by
  rw [interior_iff,ht]

include hx hw ht in
lemma exterior_face_unique : ∃! F : P.Face, ¬ Interior n w d ell hell word c hc f P F := by
  have hl := exterior_length n w d ell hell word c hc f P xs hw
  have hn : xs ≠ [] := by intro he; simp [he] at hl; omega
  obtain ⟨x,hxm⟩ := List.exists_mem_of_ne_nil xs hn
  refine ⟨P.faceClass x,?_,?_⟩
  · change ¬ Interior n w d ell hell word c hc f P (P.faceClass x)
    exact fun hi => (interior_mem n w d ell hell word c hc f P xs ht x).mp hi hxm
  · intro F hF
    have hF' : ¬ Interior n w d ell hell word c hc f P (P.faceClass F.out) := by
      rwa [P.faceClass_out]
    rw [interior_mem n w d ell hell word c hc f P xs ht] at hF'
    have hFm := Classical.not_not.mp hF'
    rw [← P.faceClass_out F,P.faceClass_eq]
    exact hx.sameCycle hFm hxm

include hx hw ht in
/-- Exactly one face is exterior, even with free outside-to-outside folds. -/
lemma interior_card : (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) =
    cycles P.pairing.face - 1 := by
  obtain ⟨F,hF,huniq⟩ := exterior_face_unique n w d ell hell word c hc f P xs hx hw ht
  have he : Fintype.card {G : P.Face // ¬ Interior n w d ell hell word c hc f P G} = 1 := by
    have : Unique {G : P.Face // ¬ Interior n w d ell hell word c hc f P G} := {
      default := ⟨F,hF⟩
      uniq := fun G => Subtype.ext (huniq G.val G.property) }
    exact Fintype.card_unique
  have hsum := Fintype.card_subtype_compl (Interior n w d ell hell word c hc f P)
  rw [he] at hsum
  rw [cycles_eq_card_classes]
  change (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) = (Nat.card P.Face : ℤ) - 1
  rw [Nat.card_eq_fintype_card]
  have hle := Fintype.card_subtype_le (Interior n w d ell hell word c hc f P)
  simp only [← Nat.card_eq_fintype_card] at hsum hle
  have hh : Fintype.card (InteriorFace n w d ell hell word c hc f P) + 1 = Fintype.card P.Face := by
    simp only [← Nat.card_eq_fintype_card]
    change Nat.card {G : P.Face // Interior n w d ell hell word c hc f P G} + 1 = Nat.card P.Face
    omega
  have hh' : (Fintype.card (InteriorFace n w d ell hell word c hc f P) : ℤ) + 1 = Fintype.card P.Face := by exact_mod_cast hh
  omega

include hw ht in
lemma outside_contacts_le :
    Fintype.card (OutsideContact P.pairing (Interior n w d ell hell word c hc f P ∘ P.faceClass)) ≤ ell := by
  exact (outside_contacts_le_length P.pairing _ xs (interior_mem n w d ell hell word c hc f P xs ht)).trans_eq
    (exterior_length n w d ell hell word c hc f P xs hw)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeSmallPartition
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The random-data-independent cutoff for literal small interior fragments.
The genus-zero planar partition producer is proved, not a hypothesis. -/
theorem uniform_small_interior_partition (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧
    ∀ (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool) (ell : ℕ) (hell : 0 < ell)
      (word : Fin ell → Alphabet n)
      (c : Top n w → MacroGraph.graph.Dart → ℤ)
      (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → ℤ)
      (P : WalkPicture.{0} (target n w d ell hell word c hc f)),
      P.Simple → P.NoBigon → P.FrozenMapped (frozen n w d ell hell word c hc f) →
      ∃ (I : Type) (_ : Fintype I) (part : P.Face → I),
        (∀ i, Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ K) ∧
        (Fintype.card (RelativeCutContact P.pairing
          (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) : ℝ) ≤
          eta * Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_face_partition.{0} 15 eta heta
  refine ⟨K,hK,?_⟩
  intro n w d ell hell word c hc f P hs hb hm
  let U : Finset P.Face := Finset.univ.filter (Interior n w d ell hell word c hc f P)
  have hUm (F : P.Face) : F ∈ U ↔ Interior n w d ell hell word c hc f P F := by simp [U]
  have hd (F : P.Face) (hF : F ∈ U) :
      Nat.card {x : P.Dart // P.faceClass x = F} ≤ 15 := by
    have hi : ¬ (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) (P.index F.out) := by
      apply (interior_iff n w d ell hell word c hc f P F.out).mp
      rw [P.faceClass_out]
      exact (hUm F).mp hF
    have he : {x : P.Dart // P.faceClass x = F} ≃
        {x : P.Dart // P.pairing.face.SameCycle F.out x} :=
      Equiv.subtypeEquivRight (fun x => by
        rw [← P.faceClass_eq]
        exact ⟨fun h => (P.faceClass_out F).trans h.symm,
          fun h => h.symm.trans (P.faceClass_out F)⟩)
    rw [Nat.card_congr he,Nat.card_eq_fintype_card]
    exact exterior_interior_degree n w d ell hell (letterDart n w ∘ word)
      (letterWordClosed n w ell word) c hc f P hs hb hm F.out hi
  obtain ⟨I,inst,part,hsize,hcut⟩ := hh P.Dart P.pairing P.genusZero U hd
  let := inst
  have hcard : U.card = Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hUm)
  refine ⟨I,inst,part,?_,?_⟩
  · intro i
    have e : {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≃
        {F // F ∈ U.filter (fun x => part x = i)} := {
      toFun := fun F => ⟨F.val.val,Finset.mem_filter.mpr ⟨(hUm _).mpr F.val.property,F.property⟩⟩
      invFun := fun F => ⟨⟨F.val,(hUm _).mp (Finset.mem_filter.mp F.property).1⟩,
        (Finset.mem_filter.mp F.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_coe]
    exact hsize i
  · rw [hcard] at hcut
    simp only [← Nat.card_eq_fintype_card] at hcut ⊢
    simpa only [hUm,Function.comp_apply,WalkPicture.faceClass,RelativeCutContact] using hcut

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RelativeGlobalStep
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton.RelDisk
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm WordPictures
open scoped BigOperators
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → Alphabet n)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{0} (target n w d ell hell word c hc f))
variable (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
  (hw : xs.map ((target n w d ell hell word c hc f).label ∘ P.index) =
    List.ofFn (letterDart n w ∘ word))
  (ht : ∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) (P.index x) ↔ x ∈ xs)
variable {I : Type*} [Fintype I] (part : P.Face → I)

include hw ht in
/-- The protected exterior contributes at most the literal outside word length.
The cut term is the number of unordered genuine interior contacts, not darts. -/
theorem partition_face_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P) ≤
      (ell : ℝ) + 2 * Fintype.card (RelativeCutContact P.pairing
        (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass)) := by
  have hp := actual_partition_bound n w d ell hell word c hc f P part ha hgood hs hm hred hrad hb hM
  have he : (Fintype.card (OutsideContact P.pairing
      (Interior n w d ell hell word c hc f P ∘ P.faceClass)) : ℝ) ≤ ell := by
    exact_mod_cast outside_contacts_le n w d ell hell word c hc f P xs hw ht
  linarith

include hx hw ht in
/-- Actual relator filling with its exact fragment-cut cost. This is valid for
every small partition, without assuming that a low-cut separator exists. -/
theorem partition_filling_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hk : 0 ≤ defectConstant α β δ)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (frozen n w d ell hell word c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ M) :
    ∃ a, Homotopy (SimpleWordRelator n w d) (List.ofFn word) [] a ∧
      defectConstant α β δ * a ≤ 30 * ((ell : ℝ) +
        2 * Fintype.card (RelativeCutContact P.pairing
          (Interior n w d ell hell word c hc f P ∘ P.faceClass) (part ∘ P.faceClass))) := by
  obtain ⟨a,hfill,ha'⟩ := normal_disk_area n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f P hm hs hb xs hx hw ht
  have he : (List.ofFn (letterDart n w ∘ word)).flatMap (collapse n w) = List.ofFn word := by
    rw [← List.map_ofFn]
    exact collapse_letter_word n w (List.ofFn word)
  rw [he] at hfill
  refine ⟨a,hfill,?_⟩
  rw [← interior_card n w d ell hell word c hc f P xs hx hw ht] at ha'
  have haR : (a : ℝ) ≤ 30 * Fintype.card (InteriorFace n w d ell hell word c hc f P) := by
    exact_mod_cast ha'
  have hp := partition_face_bound n w d ell hell word c hc f P xs hw ht part ha hgood hs hm hred hrad hb hM
  calc
    defectConstant α β δ * a ≤ defectConstant α β δ *
      (30 * Fintype.card (InteriorFace n w d ell hell word c hc f P)) := mul_le_mul_of_nonneg_left haR hk
    _ = 30 * (defectConstant α β δ * Fintype.card (InteriorFace n w d ell hell word c hc f P)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

end HyperbolicObstruction.ConeSkeleton.RelDisk
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.OriginalLinearFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- Deterministic linear filling theorem, with a uniform cutoff for
all random tables and all original-letter null words, including the empty word. -/
theorem original_letter_linear_filling {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (ell : ℕ) (word : Fin ell → Alphabet n),
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk (List.ofFn word)) = 1 →
      ∃ a, Homotopy (SimpleWordRelator n w d) (List.ofFn word) [] a ∧
        defectConstant α β δ * a ≤ 60 * (ell : ℝ) := by
  have hk := defectConstant_pos ha hb hd
  obtain ⟨K,hK,hpart⟩ := RelDisk.uniform_small_interior_partition
    (defectConstant α β δ / 4) (div_pos hk (by norm_num))
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood ell word hnull
  rcases Nat.eq_zero_or_pos ell with he | hell
  · subst ell
    refine ⟨0,?_,by simp⟩
    simpa only [List.ofFn_zero] using (WordPictures.Homotopy.refl (R := SimpleWordRelator n w d) [])
  let c : Top n w → MacroGraph.graph.Dart → ℤ := fun _ _ => 0
  have hc : ∀ a e, c a e.symm = -c a e := by intros; simp [c]
  let f : FrozenCell n w d → ℤ := fun _ => 0
  obtain ⟨P,xs,hm,hs,hbig,hred,hrad,hboundary,hword,htag,_hor⟩ :=
    null_letter_word_normal_picture n w d ell word hell c hc f hnull
  obtain ⟨I,inst,part,hsize,hcut⟩ := hpart n w d ell hell word c hc f P hs hbig hm
  let := inst
  have hM (i : I) : 8 * Fintype.card
      {F : RelDisk.InteriorFace n w d ell hell word c hc f P // part F.val = i} ≤ 8*K :=
    Nat.mul_le_mul_left 8 (hsize i)
  have hface := RelDisk.partition_face_bound n w d ell hell word c hc f P xs hword htag
    part ha.le hgood hs hm hred hrad hbig hM
  obtain ⟨a,hfill,ha'⟩ := RelDisk.partition_filling_bound n w d ell hell word c hc f P
    xs hboundary hword htag part ha.le hk.le hgood hs hm hred hrad hbig hM
  refine ⟨a,hfill,?_⟩
  nlinarith

/-- The same theorem in list-word form, with an explicit positive
linear constant depending only on the fixed parameters. -/
theorem original_letter_linear_filling_list {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 < C ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ word : List (Alphabet n),
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk word) = 1 →
      ∃ a, Homotopy (SimpleWordRelator n w d) word [] a ∧ (a : ℝ) ≤ C * word.length := by
  obtain ⟨M,hM,hh⟩ := original_letter_linear_filling ha hb hd
  have hk := defectConstant_pos ha hb hd
  refine ⟨M,60 / defectConstant α β δ,hM,div_pos (by norm_num) hk,?_⟩
  intro n w d hgood word hnull
  have he : List.ofFn word.get = word := List.ofFn_get word
  obtain ⟨a,hfill,ha'⟩ := hh n w d hgood word.length word.get (by rwa [he])
  refine ⟨a,he ▸ hfill,?_⟩
  calc
    (a : ℝ) ≤ (60 * word.length) / defectConstant α β δ :=
      (le_div_iff₀ hk).mpr (by nlinarith)
    _ = _ := by ring

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.DiagramSampling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- One cutoff simultaneously enforces the original-letter linear filling and
unbounded closed-picture chain vanishing. It is selected before each alphabet
and realization. -/
def diagramCutoff (m : ℕ) : ℕ :=
  max (original_letter_linear_filling_list (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose
    (uniform_closed_picture_chain_zero.{0,0} (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose

def diagramSelectedStage (m : ℕ) : SamplingStage m (samplingParameter m) :=
  rankSelectedStage diagramCutoff m

/-- Every selected realization has an actual finite-letter linear Dehn bound,
not a radius-limited or surrogate-picture estimate. -/
theorem diagramSelectedStage_linear (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ word : List (LetterPresentation.Alphabet (diagramSelectedStage m).size),
      PresentedGroup.mk (Relator (diagramSelectedStage m).size (diagramSelectedStage m).master
        (diagramSelectedStage m).six) (FreeGroup.mk word) = 1 →
      ∃ a, WordPictures.Homotopy (SimpleWordRelator (diagramSelectedStage m).size
        (diagramSelectedStage m).master (diagramSelectedStage m).six) word [] a ∧
        (a : ℝ) ≤ C * word.length := by
  let h := original_letter_linear_filling_list (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  obtain ⟨C,_hM,hC,hh⟩ := h.choose_spec
  refine ⟨C,hC,?_⟩
  apply hh (diagramSelectedStage m).size (diagramSelectedStage m).master (diagramSelectedStage m).six
  exact (rankSelectedStage_good diagramCutoff m).mono (le_max_left _ _)

/-- The SAME selected arrays have vanishing chain for every closed mapped
picture and every abelian coefficient group. No bound on picture size remains.
This does NOT assert their topological asphericity. -/
theorem diagramSelectedStage_chain_zero (m : ℕ)
    (A : Type) [AddCommGroup A]
    (c : Top (diagramSelectedStage m).size (diagramSelectedStage m).master →
      MacroGraph.graph.Dart → A)
    (hc : ∀ a e, c a e.symm = -c a e)
    (f : FrozenCell (diagramSelectedStage m).size (diagramSelectedStage m).master
      (diagramSelectedStage m).six → A)
    (P : WalkPicture.{0} (walkTarget (diagramSelectedStage m).size (diagramSelectedStage m).master
      (diagramSelectedStage m).six c hc f))
    (hm : P.FrozenMapped (walkFrozenTarget (diagramSelectedStage m).size
      (diagramSelectedStage m).master (diagramSelectedStage m).six c hc f)) : P.chain = 0 := by
  let h := uniform_closed_picture_chain_zero.{0,0} (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  exact h.choose_spec.2 (diagramSelectedStage m).size (diagramSelectedStage m).master
    (diagramSelectedStage m).six
    ((rankSelectedStage_good diagramCutoff m).mono (le_max_right _ _)) A c hc f P hm

/-- The selected sequence retains ALL the probabilistic conditional sampling
laws used in the obstruction argument; no new sampling hypothesis is required. -/
theorem diagramSamplingSequence : SamplingSequence Field Admissible
    (SamplingStage.Alphabet diagramSelectedStage) (SamplingStage.Matches diagramSelectedStage)
    (SamplingStage.label diagramSelectedStage) :=
  SamplingStage.samplingSequence diagramSelectedStage

end HyperbolicObstruction.IncidenceTemplate
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LiftedDiagramSampling
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
open Occurrences.Shape
attribute [local instance] Classical.propDecidable

/-- A single diagonal cutoff for filling and the full LIFTED chain statement.
Nothing about a future picture, action, word, or deck group is sampled later. -/
def finalDiagramCutoff (m : ℕ) : ℕ :=
  max (diagramCutoff m)
    (uniform_actual_lifted_chain_zero.{0,0,0} (samplingParameter_pos m)
      (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
      (samplingParameter_pos m)).choose

def finalDiagramStage (m : ℕ) : SamplingStage m (samplingParameter m) :=
  rankSelectedStage finalDiagramCutoff m

lemma finalDiagramStage_good (m : ℕ) :
    Occurrences.GoodUpTo (finalDiagramCutoff m) (samplingParameter m) (8*samplingParameter m)
      (samplingParameter m) (Sum.elim (finalDiagramStage m).master (finalDiagramStage m).six) :=
  rankSelectedStage_good finalDiagramCutoff m

/-- Finite-letter linear filling for the same final selected arrays. -/
theorem finalDiagramStage_linear (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ word : List (LetterPresentation.Alphabet (finalDiagramStage m).size),
      PresentedGroup.mk (Relator (finalDiagramStage m).size (finalDiagramStage m).master
        (finalDiagramStage m).six) (FreeGroup.mk word) = 1 →
      ∃ a, WordPictures.Homotopy (SimpleWordRelator (finalDiagramStage m).size
        (finalDiagramStage m).master (finalDiagramStage m).six) word [] a ∧
        (a : ℝ) ≤ C * word.length := by
  let h := original_letter_linear_filling_list (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  obtain ⟨C,_hM,hC,hh⟩ := h.choose_spec
  refine ⟨C,hC,?_⟩
  apply hh (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six
  exact (finalDiagramStage_good m).mono ((le_max_left _ _).trans (le_max_left _ _))

/-- All lifted cellular coefficients vanish for every mapped spherical picture
for the final selected arrays. Unlike projected chain sums, coefficients for
different deck translates of one cell may be chosen independently. -/
theorem finalDiagramStage_lifted_chain_zero (m : ℕ)
    (G : Type) [Group G] (A : Type) [AddCommGroup A]
    (voltage : Dart (finalDiagramStage m).size (finalDiagramStage m).master → G)
    (hv : ∀ e, voltage (rev (finalDiagramStage m).size (finalDiagramStage m).master e) = (voltage e)⁻¹)
    (hcell : ∀ a : Cell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six,
      (List.ofFn (fun i => voltage (side (finalDiagramStage m).size (finalDiagramStage m).master
        (finalDiagramStage m).six a i))).prod = 1)
    (c : G → Top (finalDiagramStage m).size (finalDiagramStage m).master → MacroGraph.graph.Dart → A)
    (hc : ∀ g a e, c g a e.symm = -c g a e)
    (f : G → FrozenCell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six → A)
    (P : WalkPicture.{0} (liftedWalkTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six voltage hv hcell c hc f))
    (hm : P.FrozenMapped (liftedFrozenTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six voltage hv hcell c hc f)) : P.chain = 0 := by
  let h := uniform_actual_lifted_chain_zero.{0,0,0} (samplingParameter_pos m)
    (by linarith [samplingParameter_pos m] : 7*samplingParameter m < 8*samplingParameter m)
    (samplingParameter_pos m)
  exact h.choose_spec.2 (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six
    ((finalDiagramStage_good m).mono (le_max_right _ _)) G A voltage hv hcell c hc f P hm

theorem finalDiagramSamplingSequence : SamplingSequence Field Admissible
    (SamplingStage.Alphabet finalDiagramStage) (SamplingStage.Matches finalDiagramStage)
    (SamplingStage.label finalDiagramStage) :=
  SamplingStage.samplingSequence finalDiagramStage

/-- If every selected letter group is infinite, then all sufficiently late
groups admit no geometric CAT(0) action. -/
theorem finalDiagramStage_eventually_noAction
    [∀ m, Infinite (SamplingStage.LetterGroup finalDiagramStage m)] :
    ∀ᶠ m in Filter.atTop, NoGeometricCATZeroAction (SamplingStage.LetterGroup finalDiagramStage m) :=
  SamplingStage.eventually_noAction finalDiagramStage

end HyperbolicObstruction.IncidenceTemplate
end
end

section

end
end

end OAI
end
