-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Geometry.HyperbolicGroups.WalkApexAggregate
import OAI.Geometry.HyperbolicGroups.ActualLayers
import OAI.Geometry.HyperbolicGroups.ActualRawAccount
import OAI.Fused.B0200
import OAI.Fused.B0008
import OAI.Fused.B0203
import OAI.Fused.B0141
import OAI.Fused.B0154
import OAI.Fused.B0213

-- SOURCE OAI.Geometry.HyperbolicGroups.ActualFragment
section
namespace OAI

noncomputable section

open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
open IncidenceTemplate.Occurrences.Shape

lemma fragment_numeric_bound {α β δ : ℝ} (ha : 0 ≤ α)
    (T Q E V W S J I Br Bd : ℕ)
    (hI : (I : ℝ) ≤ ((3-β)-7*(2-α))*T + (2-α)*W + (2-δ)*E + (3-δ)*V)
    (hA : 3*(T : ℝ) + 2*((W : ℝ)-7*T) ≤ ((Q : ℝ)+S)/2 + 2*J)
    (hQ : Q ≤ 5*W) (hJ : 2*J ≤ Bd)
    (hR : S+Q+4*E+6*V ≤ Br+2*I) :
    defectConstant α β δ * (T+Q+E+V : ℕ) ≤ (Br+Bd : ℕ) := by
  have h1 : defectConstant α β δ ≤ β-7*α := min_le_left _ _
  have h2 : defectConstant α β δ ≤ α/5 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : defectConstant α β δ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hQ' : (Q : ℝ) ≤ 5*W := by exact_mod_cast hQ
  have hQa : α/5*(Q : ℝ) ≤ α*W := by nlinarith
  have ht1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) T)
  have ht2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) Q)
  have ht3 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ (E:ℝ)+V by positivity)
  have hJ' : 2*(J : ℝ) ≤ Bd := by exact_mod_cast hJ
  have hR' : (S : ℝ)+Q+4*E+6*V ≤ (Br : ℝ)+2*I := by exact_mod_cast hR
  have hBr : (0 : ℝ) ≤ Br := Nat.cast_nonneg _
  push_cast
  nlinarith

namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f)) (select : P.Face → Bool)
variable (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
  (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w))

def actualFanWeight := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).weight
def actualPayments := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).payments
def actualPartialCount := ∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).partialCount
def actualBoundary := Fintype.card (ActualRawBoundary n w d c hc f P select) +
  Fintype.card (RadialBoundarySide n w d c hc f P select)

lemma actual_contacts_le {M : ℕ} {α β δ : ℝ}
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d c hc f P select ≤ M) :
    (Fintype.card (ActualContact n w d c hc f P select) : ℝ) ≤
      ((3-β)-7*(2-α)) * actualTopCount n w d c hc f P select +
      (2-α) * actualFanWeight n w d c hc f P select hs hm hred hrad +
      (2-δ) * actualSquareCount n w d c hc f P select +
      (3-δ) * actualSixCount n w d c hc f P select := by
  have hl := actual_layer_bounds n w d c hc f P select hs hm hred hrad hb hM
  have hh := actual_contact_bound n w d c hc f P select hs hm hred hrad hgood hb
    (fun j => (hl j).1) (fun j => (hl j).2.1) (fun j => (hl j).2.2.1) (fun j => (hl j).2.2.2)
  dsimp only at hh
  have ht : (∑ a, ((actualWeights n w d c hc f P select hs hm hred hrad).top a : ℝ)) =
      actualTopCount n w d c hc f P select := by
    exact_mod_cast actual_weights_top n w d c hc f P select hs hm hred hrad
  have hf : (∑ b, ((actualWeights n w d c hc f P select hs hm hred hrad).fan b : ℝ)) =
      actualFanWeight n w d c hc f P select hs hm hred hrad := by
    exact_mod_cast actual_weights_fan n w d c hc f P select hs hm hred hrad
  have hq : (∑ q, ((actualWeights n w d c hc f P select hs hm hred hrad).square q : ℝ)) =
      actualSquareCount n w d c hc f P select := by
    exact_mod_cast actual_weights_square n w d c hc f P select hs hm hred hrad
  have hv : (∑ q, ((actualWeights n w d c hc f P select hs hm hred hrad).six q : ℝ)) =
      actualSixCount n w d c hc f P select := by
    exact_mod_cast actual_weights_six n w d c hc f P select hs hm hred hrad
  rwa [ht,hf,hq,hv] at hh

include hs hm hred hrad in
/-- The full fragment estimate for the literal normalized mixed
picture, for ANY selected faces. All counts, weights, normal fan links,
indexed coincidences and size bounds are produced, not assumed. -/
theorem actual_fragment_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d)) (hb : P.NoBigon)
    (hM : 8 * actualArea n w d c hc f P select ≤ M) :
    defectConstant α β δ * actualArea n w d c hc f P select ≤
      actualBoundary n w d c hc f P select := by
  have hI := actual_contacts_le n w d c hc f P select hs hm hred hrad hgood hb hM
  have hA := actual_nominal_apex n w d c hc f P select hs hm hred hrad hb
  have hQ := actual_triangles_le n w d c hc f P select hs hm hred hrad
  have hJ := actual_partial_le n w d c hc f P select hs hm hred hrad
  have hR := actual_raw_lower n w d c hc f P select hs hm hred hrad hb
  have hC := actual_boundary_contacts_eq n w d c hc f P select
  rw [← hC] at hR
  have hT := selectedTriangles_eq n w d c hc f P select hs hm hred hrad hb
  have hu : @Finset.univ (Fan n w) (Subtype.fintype _) =
      @Finset.univ (Fan n w) inferInstance := by ext x; simp
  try simp only [hu] at hA hQ hJ hT
  have hA' : 3*(actualTopCount n w d c hc f P select : ℝ) +
      2*((actualFanWeight n w d c hc f P select hs hm hred hrad : ℝ)-7*actualTopCount n w d c hc f P select) ≤
      ((actualTriangleCount n w d c hc f P select : ℝ)+actualPayments n w d c hc f P select hs hm hred hrad)/2 +
      2*actualPartialCount n w d c hc f P select hs hm hred hrad := by
    have ht' : (∑ b : Fan n w, ((indexedFanData n w d c hc f P select b hs hm hred hrad).triangles : ℝ)) =
        actualTriangleCount n w d c hc f P select := by
      have ht0 : (∑ b : Fan n w, (indexedFanData n w d c hc f P select b hs hm hred hrad).triangles) =
          actualTriangleCount n w d c hc f P select := by
        simpa only [actualTriangleCount,← Nat.card_eq_fintype_card] using hT.symm
      exact_mod_cast ht0
    simpa only [actualTopCount,actualFanWeight,actualPayments,actualPartialCount,Nat.cast_sum,ht',← Nat.card_eq_fintype_card] using hA
  have hQ' : actualTriangleCount n w d c hc f P select ≤
      5 * actualFanWeight n w d c hc f P select hs hm hred hrad := by
    change Fintype.card (SelectedTriangleFace n w d c hc f P select) ≤ _
    rw [hT]
    simpa only [actualFanWeight] using hQ
  change 2 * actualPartialCount n w d c hc f P select hs hm hred hrad ≤ _ at hJ
  rw [actual_area_eq n w d c hc f P select]
  exact fragment_numeric_bound ha _ _ _ _ _ _ _ _ _ _ hI hA' hQ' hJ hR

end ConeSkeleton
end HyperbolicObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualPartition
section
namespace OAI

noncomputable section

open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma actual_boundary_card (select : P.Face → Bool) :
    actualBoundary n w d c hc f P select =
      Fintype.card {x : P.Dart // select (P.faceClass x) = true ∧
        select (P.faceClass (P.pairing.edge x)) ≠ true} := by
  rw [actualBoundary,← Fintype.card_sum]
  let g : ActualRawBoundary n w d c hc f P select ⊕ RadialBoundarySide n w d c hc f P select →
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
    cases hr : isLetter n w (walkLabel n w d (P.index x)) with
    | false => exact ⟨.inr ⟨x,hr,hx,he⟩,rfl⟩
    | true => exact ⟨.inl ⟨x,hr,hx,he⟩,rfl⟩

variable {I : Type*} [Fintype I] (part : P.Face → I)

def partSelect (i : I) (F : P.Face) : Bool := decide (part F = i)

omit [Fintype I] in
lemma part_area (i : I) : actualArea n w d c hc f P (partSelect n w d c hc f P part i) =
    Fintype.card {F : P.Face // part F = i} := by
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro F
  simp only [partSelect,decide_eq_true_eq]

omit [Fintype I] in
lemma part_boundary (i : I) : actualBoundary n w d c hc f P (partSelect n w d c hc f P part i) =
    Fintype.card (PartBoundary P.pairing (part ∘ P.faceClass) i) := by
  rw [actual_boundary_card]
  apply Fintype.card_congr (Equiv.subtypeEquivRight _)
  intro x
  simp [partSelect,Function.comp_apply]

lemma sum_part_area : (∑ i, actualArea n w d c hc f P (partSelect n w d c hc f P part i)) =
    Fintype.card P.Face := by
  simp only [part_area]
  exact sum_part_sizes part

lemma sum_part_boundary : (∑ i, actualBoundary n w d c hc f P (partSelect n w d c hc f P part i)) =
    2 * Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) := by
  simp only [part_boundary]
  exact (PictureSwitch.sum_part_boundary P.pairing (part ∘ P.faceClass)).trans
    (cut_sides_twice P.pairing (part ∘ P.faceClass))

/-- Summing fragment bounds over a partition of faces bounds the total defect
by twice the number of cut contacts. -/
theorem actual_partition_bound {M : ℕ} {α β δ : ℝ} (ha : 0 ≤ α)
    (hgood : Occurrences.GoodUpTo M α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hM : ∀ i, 8 * Fintype.card {F : P.Face // part F = i} ≤ M) :
    defectConstant α β δ * Fintype.card P.Face ≤
      2 * (Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) : ℝ) := by
  have hi (i : I) := actual_fragment_bound n w d c hc f P (partSelect n w d c hc f P part i)
    hs hm hred hrad ha hgood hb (by rw [part_area]; exact hM i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_part_area,sum_part_boundary] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualDegree
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
variable (P : WalkPicture.{u} (walkTarget n w d c hc f))

lemma same_frozen_face {x y : P.Dart} {k : FrozenCell n w d} {o : Bool}
    {i : Fin ((frozenBoundary n w d).size k)} (hx : P.index x = .inr ⟨k,o,i⟩)
    (hxy : P.pairing.face.SameCycle x y) :
    ∃ o' i', P.index y = .inr ⟨k,o',i'⟩ := by
  have hk := walkKind_cycle n w d c hc f P hxy
  rw [hx] at hk
  cases hy : P.index y with
  | inl s => rw [hy] at hk; cases hk
  | inr s =>
    rcases s with ⟨k',o',i'⟩
    rw [hy] at hk
    have he : k = k' := Sum.inr.inj hk
    subst k'
    exact ⟨o',i',rfl⟩

lemma frozen_face_degree_le (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (x : P.Dart) (k : FrozenCell n w d) (o : Bool) (i : Fin ((frozenBoundary n w d).size k))
    (hx : P.index x = .inr ⟨k,o,i⟩) :
    Fintype.card {y : P.Dart // P.pairing.face.SameCycle x y} ≤ 12 := by
  let F := {y : P.Dart // P.pairing.face.SameCycle x y}
  have hF (y : F) : ∃ p : Bool × Fin ((frozenBoundary n w d).size k), P.index y.val = .inr ⟨k,p.1,p.2⟩ := by
    obtain ⟨o',i',he⟩ := same_frozen_face n w d c hc f P hx y.property
    exact ⟨⟨o',i'⟩,he⟩
  let g : F → Bool × Fin ((frozenBoundary n w d).size k) := fun y => (hF y).choose
  have hg (y : F) : P.index y.val = .inr ⟨k,(g y).1,(g y).2⟩ := (hF y).choose_spec
  have hinj : Function.Injective g := by
    intro y z he
    apply Subtype.ext
    apply P.normalized_index_inj hs _ hm (y.property.symm.trans z.property)
    rw [hg,hg,he]
  have hcard := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  have hk : (frozenBoundary n w d).size k ≤ 6 := by rcases k with k | (k | k) <;> norm_num [frozenBoundary,frozenCell,size]
  exact hcard.trans (by omega)

/-- The uniform degree bound for the literal dual multigraph.
Degree counts side copies, so parallel edges and loops are not discarded. -/
theorem actual_face_degree_le (hs : P.Simple) (hb : P.NoBigon)
    (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f)) (F : P.Face) :
    Fintype.card {y : P.Dart // P.faceClass y = F} ≤ 15 := by
  have he : Fintype.card {y : P.Dart // P.faceClass y = F} =
      Fintype.card {y : P.Dart // P.pairing.face.SameCycle F.out y} := by
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro y
    rw [← P.faceClass_eq,P.faceClass_out,eq_comm]
  rw [he]
  cases hx : P.index F.out with
  | inl s =>
    let B := mappedMacroPolygon n w d c hc f P hs hb F.out s.1 s.2 hx
    exact B.perimeter_le
  | inr s =>
    rcases s with ⟨k,o,i⟩
    exact (frozen_face_degree_le n w d c hc f P hs hm F.out k o i hx).trans (by decide)

/-- With a small sparse partition, the closed normal picture is empty. -/
theorem normal_empty_of_sparse_partition {I : Type*} [Fintype I] (part : P.Face → I)
    {K : ℕ} {α β δ η : ℝ} (ha : 0 < α) (hbeta : 7*α < β) (hd : 0 < δ)
    (heta : 2*η < defectConstant α β δ)
    (hgood : Occurrences.GoodUpTo (8*K) α β δ (Sum.elim w d))
    (hs : P.Simple) (hm : P.FrozenMapped (walkFrozenTarget n w d c hc f))
    (hred : P.FullyReduced) (hrad : P.RadialInjective (isApex n w)) (hb : P.NoBigon)
    (hsize : ∀ i, Fintype.card {F : P.Face // part F = i} ≤ K)
    (hcut : (Fintype.card (CutContact P.pairing (part ∘ P.faceClass)) : ℝ) ≤ η*Fintype.card P.Face) :
    IsEmpty P.Dart := by
  have halpha : 0 ≤ α := by
    have hdefect := defectConstant_pos ha hbeta hd
    have hbound : defectConstant α β δ ≤ α / 5 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hdefect, hbound]
  have h := actual_partition_bound n w d c hc f P part halpha hgood hs hm hred hrad hb
    (fun i => Nat.mul_le_mul_left 8 (hsize i))
  simp only [← Nat.card_eq_fintype_card] at h hcut
  have hz : (Nat.card P.Face : ℝ) = 0 := by
    have hnonneg := Nat.cast_nonneg (α := ℝ) (Nat.card P.Face)
    nlinarith
  have hf : Fintype.card P.Face = 0 := by rw [← Nat.card_eq_fintype_card]; exact_mod_cast hz
  have : IsEmpty P.Face := Fintype.card_eq_zero_iff.mp hf
  exact ⟨fun x => isEmptyElim (P.faceClass x)⟩

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GlobalClosedPicture
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
open Occurrences.Shape
attribute [local instance] Classical.propDecidable
universe u v

/-- Unbounded normal spherical-picture vanishing. The size cutoff is in the
rank EVENT, not in the picture: the theorem applies to every finite normal
picture for that realization, without any assumed separator interface. -/
theorem uniform_normal_picture_empty {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo (8*K) α β δ (Sum.elim w d) →
      ∀ (A : Type v) [AddCommGroup A]
        (c : Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
        (P : WalkPicture.{u} (walkTarget n w d c hc f)),
        P.Simple → P.FrozenMapped (walkFrozenTarget n w d c hc f) →
        P.FullyReduced → P.RadialInjective (isApex n w) → P.NoBigon → IsEmpty P.Dart := by
  have hk := defectConstant_pos ha hb hd
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_face_partition.{u} 15
    (defectConstant α β δ / 4) (div_pos hk (by norm_num))
  refine ⟨K,hK,?_⟩
  intro n w d hgood A _ c hc f P hs hm hred hrad hbig
  let U : Finset P.Face := Finset.univ
  have hdegree (F : P.Face) (_ : F ∈ U) :
      Nat.card {x : P.Dart // P.faceClass x = F} ≤ 15 := by
    rw [Nat.card_eq_fintype_card]
    exact actual_face_degree_le n w d c hc f P hs hbig hm F
  obtain ⟨I,inst,part,hsize,hcut⟩ := hh P.Dart P.pairing P.genusZero U hdegree
  let := inst
  apply normal_empty_of_sparse_partition n w d c hc f P part ha hb hd
    (η := defectConstant α β δ / 4) (by linarith) hgood hs hm hred hrad hbig
  · intro i
    simpa only [U,← Fintype.card_subtype] using hsize i
  · simp only [← Nat.card_eq_fintype_card] at hcut ⊢
    simpa only [U,Finset.mem_univ,Finset.card_univ,RelativeCutContact,CutContact,
      true_and,WalkPicture.faceClass,Function.comp_apply,← Nat.card_eq_fintype_card] using hcut

/-- Every literal genus-zero closed picture carries zero chain, after the
proved finite normal-form surgeries. This is not yet the topological theorem
that a nonzero Hurewicz cycle admits such a picture. -/
theorem uniform_closed_picture_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (A : Type v) [AddCommGroup A]
        (c : Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)
        (P : WalkPicture.{u} (walkTarget n w d c hc f)),
        P.FrozenMapped (walkFrozenTarget n w d c hc f) → P.chain = 0 := by
  obtain ⟨K,hK,hh⟩ := uniform_normal_picture_empty.{u,v} ha hb hd
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood A _ c hc f P hm
  obtain ⟨Q,_,hmQ,hsQ,hbQ,hrQ,hradQ,hchain,_⟩ := normalizedPicture n w d c hc f P hm
  have : IsEmpty Q.Dart := hh n w d hgood A c hc f Q hsQ hmQ hrQ hradQ hbQ
  rw [← hchain]
  simp only [WalkPicture.chain,Finset.univ_eq_empty,Finset.sum_empty]

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LiftedClosedPicture
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v z

/-- Zero coefficients specify the base indexing target only: the cover
has arbitrary independent weights for each lifted step. -/
def indexingTarget (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
    (d : (Fin 6 → Alphabet n) → Bool) :=
  walkTarget n w d (fun _ _ => (0 : ℤ)) (by simp) (fun _ => 0)

def indexingFrozenTarget (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
    (d : (Fin 6 → Alphabet n) → Bool) :=
  walkFrozenTarget n w d (fun _ _ => (0 : ℤ)) (by simp) (fun _ => 0)

/-- Normal-form vanishing holds in every regular voltage cover, with each
signed lifted cell retained separately. This is stronger than vanishing of
the projected base-cell chain. -/
theorem uniform_lifted_picture_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (B : Type z) [AddCommMonoid B]
        (H : WalkCellCover (indexingTarget n w d) G) (weight : G → WalkStep n w d → B)
        (hw : ∀ g s, weight g s + weight g (walkOpposite n w d s) = 0)
        (P : WalkPicture.{u} (H.target weight (fun g s _ => hw g s))),
        P.FrozenMapped (H.frozenTarget weight (fun g s _ => hw g s)
          (indexingFrozenTarget n w d) hw) → P.chain = 0 := by
  obtain ⟨K,hK,hh⟩ := uniform_normal_picture_empty.{u,0} ha hb hd
  refine ⟨8*K,Nat.mul_pos (by decide) hK,?_⟩
  intro n w d hgood G _ B _ H weight hw P hm
  let T := H.target weight (fun g s _ => hw g s)
  let F := H.frozenTarget weight (fun g s _ => hw g s) (indexingFrozenTarget n w d) hw
  obtain ⟨Q,_,hmQ,hsQ,hbQ,hrQ,hradQ,hchain⟩ :=
    P.normalize_full F hm (isApex n w ∘ Prod.snd) (by
      intro s hs
      exact radial n w (walkLabel n w d s.2) hs)
  let R := H.forget weight (fun g s _ => hw g s) Q
  have hR : IsEmpty R.Dart := hh n w d hgood ℤ (fun _ _ => 0) (by simp) (fun _ => 0) R
    (H.forget_simple _ _ Q hsQ)
    (H.forget_frozenMapped _ _ Q (indexingFrozenTarget n w d) hw hmQ)
    (H.forget_fullyReduced _ _ Q hrQ)
    (H.forget_radialInjective _ _ Q (isApex n w) hradQ)
    (H.forget_noBigon _ _ Q hbQ)
  have : IsEmpty Q.Dart := hR
  rw [← hchain]
  simp only [WalkPicture.chain,Finset.univ_eq_empty,Finset.sum_empty]

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeCover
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
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

/-- Cell lift coordinate at a frozen side, measured from its indexed first
vertex. Reversing orientation changes the initial point but not the cell lift. -/
def frozenOffset (s : (frozenBoundary n w d).Side) : G :=
  let p := (((List.ofFn ((frozenBoundary n w d).label s.1)).take s.2.2.val).map v).prod
  if s.2.1 then p else p * v ((frozenBoundary n w d).label s.1 s.2.2)

include hv in
lemma frozenOffset_opposite (s : (frozenBoundary n w d).Side) :
    frozenOffset n w d v ((frozenBoundary n w d).opposite s) =
      frozenOffset n w d v s * v ((frozenBoundary n w d).sideLabel s) := by
  rcases s with ⟨a,b,i⟩
  cases b with
  | false =>
    change _ = (_ * v ((frozenBoundary n w d).label a i)) * v (rev n w ((frozenBoundary n w d).label a i))
    rw [hv,mul_inv_cancel_right]
    rfl
  | true => rfl

def coverOffset : WalkStep n w d → G
  | .inl s => macroPotential n w v s.1 s.2.fst
  | .inr s => frozenOffset n w d v s

include hv hcell in
lemma coverOffset_opposite (s : WalkStep n w d) :
    coverOffset n w d v (walkOpposite n w d s) =
      coverOffset n w d v s * v (walkLabel n w d s) := by
  rcases s with ⟨a,e⟩ | s
  · exact (macroPotential_edge n w d v hv hcell a e.adj).symm
  · exact frozenOffset_opposite n w d v hv s

/-- The actual regular covering target, constructed from ordinary group edge
values satisfying the ORIGINAL cell equations. No lifted-chain conclusion is
assumed. In particular it applies to quotient group values, not only to the
bouquet auxiliary group. -/
def actualCellCover : WalkCellCover (indexingTarget n w d) G where
  voltage := v
  voltage_rev := hv
  offset := coverOffset n w d v
  offset_opposite := coverOffset_opposite n w d v hv hcell
  free_back := by
    rintro (⟨a,e⟩ | s) (⟨b,f⟩ | t) hs hk he
    · change Sum.inl (a,e.snd) = (Sum.inl (b,f.snd) : WalkVertex n w) at he
      have hh := Sum.inl.inj he
      exact congrArg (fun p : Top n w × MacroGraph.Vertex => macroPotential n w v p.1 p.2) hh
    · cases hk
    · cases hs
    · cases hs

/-- Canonical cover data for this presentation, with actual prefix-product
coordinates and the proved cone potentials. -/
def polygonGroupCover : WalkCellCover (indexingTarget n w d) (PolygonGroup n w d) :=
  actualCellCover n w d (polygonValue n w d) (polygonValue_rev n w d) (polygonValue_cell n w d)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualLiftedChain
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v z
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type v} [Group G] (voltage : Dart n w → G)
  (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
variable {A : Type z} [AddCommGroup A]
  (c : G → Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ g a e, c g a e.symm = -c g a e) (f : G → FrozenCell n w d → A)

def liftedWalkTarget :=
  (actualCellCover n w d voltage hv hcell).target
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s _ => walkWeight_opposite n w d (c g) (hc g) (f g) s)

def liftedFrozenTarget : FrozenTarget (liftedWalkTarget n w d voltage hv hcell c hc f) :=
  (actualCellCover n w d voltage hv hcell).frozenTarget
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s _ => walkWeight_opposite n w d (c g) (hc g) (f g) s)
    (indexingFrozenTarget n w d)
    (fun g s => walkWeight_opposite n w d (c g) (hc g) (f g) s)

/-- Source closed-picture conclusion with independent signed coefficients for
EACH lift of every elementary cone triangle and frozen cell, and actual
prefix-product and cone-route coordinates. The cutoff is selected before
the realization, deck group, voltage and coefficients. -/
theorem uniform_actual_lifted_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (A : Type z) [AddCommGroup A]
        (voltage : Dart n w → G) (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
        (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
        (c : G → Top n w → MacroGraph.graph.Dart → A)
        (hc : ∀ g a e, c g a e.symm = -c g a e) (f : G → FrozenCell n w d → A)
        (P : WalkPicture.{u} (liftedWalkTarget n w d voltage hv hcell c hc f)),
        P.FrozenMapped (liftedFrozenTarget n w d voltage hv hcell c hc f) → P.chain = 0 := by
  obtain ⟨M,hM,hh⟩ := uniform_lifted_picture_chain_zero.{u,v,z} ha hb hd
  refine ⟨M,hM,?_⟩
  intro n w d hgood G _ A _ voltage hv hcell c hc f P hm
  exact hh n w d hgood G A (actualCellCover n w d voltage hv hcell)
    (fun g => walkWeight n w d (c g) (f g))
    (fun g s => walkWeight_opposite n w d (c g) (hc g) (f g) s) P hm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CoverBoundary
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

/-- Prefix coordinates really close at the last side. This uses the entire
cell relation, including the wraparound endpoint, not a weakened path equation. -/
lemma group_prefix_rotate {G : Type*} [Group G] {m : ℕ} (p : Fin m → G)
    (hp : (List.ofFn p).prod = 1) (i : Fin m) :
    ((List.ofFn p).take ((finRotate m i).val)).prod =
      ((List.ofFn p).take i.val).prod * p i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hs := List.prod_take_succ (List.ofFn p) i.val (by simpa only [List.length_ofFn] using i.isLt)
    have he : (List.ofFn p)[i.val] = p i := List.getElem_ofFn (by simpa only [List.length_ofFn] using i.isLt)
    rw [he] at hs
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_apply,Fin.val_add_one,ite_eq_left rfl]
      have hlen : (Fin.last m).val + 1 = (List.ofFn p).length := by simp only [Fin.val_last,List.length_ofFn]
      rw [hlen,List.take_length,hp] at hs
      simpa only [List.take_zero,List.prod_nil] using hs
    · rw [finRotate_apply,Fin.val_add_one,ite_eq_right hi]
      exact hs

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)
include hv hcell in
lemma frozenOffset_next (s : (frozenBoundary n w d).Side) :
    frozenOffset n w d v ((frozenBoundary n w d).next s) =
      frozenOffset n w d v s * v ((frozenBoundary n w d).sideLabel s) := by
  have hprefix (a : FrozenCell n w d) (i : Fin ((frozenBoundary n w d).size a)) :
      (((List.ofFn ((frozenBoundary n w d).label a)).take ((finRotate _ i).val)).map v).prod =
        (((List.ofFn ((frozenBoundary n w d).label a)).take i.val).map v).prod *
          v ((frozenBoundary n w d).label a i) := by
    simp only [List.map_take,List.map_ofFn]
    exact group_prefix_rotate (fun i => v ((frozenBoundary n w d).label a i))
      (hcell (frozenCell n w d a)) i
  rcases s with ⟨a,b,i⟩
  cases b with
  | false =>
    change _ = (_ * v ((frozenBoundary n w d).label a i)) * v (rev n w ((frozenBoundary n w d).label a i))
    rw [hv,mul_inv_cancel_right]
    change (((List.ofFn ((frozenBoundary n w d).label a)).take (((finRotate _)⁻¹ i).val)).map v).prod *
      v ((frozenBoundary n w d).label a ((finRotate _)⁻¹ i)) = _
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using (hprefix a ((finRotate _)⁻¹ i)).symm
  | true => exact hprefix a i

/-- Every indexed frozen face has its genuine closed lifted boundary, so the
cover's closed-walk condition does not discard any actual lifted cell. -/
lemma actualCellCover_frozen_closed (g : G) (s : (frozenBoundary n w d).Side) :
    let H := actualCellCover n w d v hv hcell
    let T := H.target (fun _ _ => (0 : ℤ)) (by simp)
    T.front (g,Sum.inr ((frozenBoundary n w d).next s)) =
      T.back (g,Sum.inr s) := by
  apply Prod.ext
  · change g * frozenOffset n w d v ((frozenBoundary n w d).next s) =
      g * frozenOffset n w d v ((frozenBoundary n w d).opposite s)
    rw [frozenOffset_next n w d v hv hcell,frozenOffset_opposite n w d v hv]
  · exact congrArg Sum.inr ((frozenBoundary n w d).next_start s)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end
