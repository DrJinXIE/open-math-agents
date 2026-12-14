-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0213
import OAI.Fused.B0203
import OAI.Fused.B0200

-- SOURCE OAI.Geometry.HyperbolicGroups.LetterNormalPicture
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable (ell : ℕ) (word : Fin ell → Alphabet n)

theorem letterWordClosed : ∀ i,
    start n w ((letterDart n w ∘ word) (finRotate ell i)) =
    start n w (rev n w ((letterDart n w ∘ word) i)) := by
  intro i
  exact (start_letter n w _).trans (start_letter n w (inverseLetter n _)).symm

variable (hell : 0 < ell)
variable {A : Type*} [AddCommGroup A]
variable (c : Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ a e, c a e.symm = -c a e) (f : FrozenCell n w d → A)

/-- Diagram existence and normalization for the original letter
presentation, not merely for a surrogate cone presentation. All literal
outside positions survive. Every mixed interior face maps to an actual
included source row, and no injectivity of random letter labels is assumed. -/
theorem null_letter_word_normal_picture
    (h : PresentedGroup.mk (Relator n w d) (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : WalkPicture.{0} (exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f)) (xs : List Q.Dart),
      Q.FrozenMapped (exteriorWalkFrozen n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective (isApex n w) ∧
      IsBoundary Q.pairing.face xs ∧
      xs.map ((exteriorWalkTarget n w d ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) c hc f).label ∘ Q.index) =
        List.ofFn (letterDart n w ∘ word) ∧
      (∀ x, (walkTarget n w d c hc f).isExterior ell hell (letterDart n w ∘ word)
        (letterWordClosed n w ell word) (Q.index x) ↔ x ∈ xs) ∧
      (∀ x s, Q.index x = .inr s → s.2.1 = true) := by
  apply nullWord_normal_picture n w d ell hell (letterDart n w ∘ word)
    (letterWordClosed n w ell word) c hc f
  have hh := nullWord_to_polygon n w d (List.ofFn word) h
  simpa only [List.map_ofFn] using hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualPosition
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def squareField (τ : TwoPath) (i : Fin 4) : rowSupport (.inr (.inr τ)) :=
  ⟨![Sum.inl τ.val.1,Sum.inl τ.val.2,Sum.inr (τ,0),Sum.inr (τ,1)] i,by
    fin_cases i <;> simp [rowSupport,squareSupport]⟩

lemma squareField_injective (τ : TwoPath) : Function.Injective (squareField τ) := by
  intro i j h
  have hh := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> simp [squareField,twoPath_ne τ,Ne.symm (twoPath_ne τ)] at hh ⊢

lemma squareField_surjective (τ : TwoPath) : Function.Surjective (squareField τ) := by
  rintro ⟨v,hv⟩
  have hh : v = Sum.inl τ.val.1 ∨ v = Sum.inl τ.val.2 ∨
      v = Sum.inr (τ,0) ∨ v = Sum.inr (τ,1) := by simpa [rowSupport,squareSupport] using hv
  rcases hh with hh | hh | hh | hh
  · exact ⟨0,Subtype.ext hh.symm⟩
  · exact ⟨1,Subtype.ext hh.symm⟩
  · exact ⟨2,Subtype.ext hh.symm⟩
  · exact ⟨3,Subtype.ext hh.symm⟩

/-- Reindexing uses the original edge/decoration field, never its label value. -/
def rawToPosition : RawPosition n w d → (occurrenceShape n w).Pos (Fintype.card (Six n d))
  | .inl a => .inl (enumTop n w a)
  | .inr (.inl ⟨b,e⟩) => .inr (.inl ⟨enumFan n w b,⟨.inl e.val,by
      simpa only [occurrenceShape,Equiv.symm_apply_apply,rowSupport,Finset.mem_map,
        Function.Embedding.inl_apply,Sum.inl.injEq,exists_eq_right] using e.property⟩⟩)
  | .inr (.inr (.inl (s,i))) => .inr (.inr (.inl ⟨enumSquare n w s,⟨(squareField s.1 i).val,by
      simpa only [occurrenceShape,Equiv.symm_apply_apply,rowSupport] using (squareField s.1 i).property⟩⟩))
  | .inr (.inr (.inr (s,i))) => .inr (.inr (.inr (enumSix n d s,i)))

lemma rawToPosition_injective : Function.Injective (rawToPosition n w d) := by
  intro x y h
  rcases x with a | (⟨b,e⟩ | (⟨q,i⟩ | ⟨v,i⟩)) <;>
    rcases y with a' | (⟨b',e'⟩ | (⟨q',i'⟩ | ⟨v',i'⟩)) <;>
    simp only [rawToPosition,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (enumTop n w).injective h
  · have hb : b = b' := (enumFan n w).injective (congrArg Sigma.fst h)
    subst b'
    have hf := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have he : e = e' := Subtype.ext (Sum.inl.inj (congrArg Subtype.val hf))
    subst e'
    rfl
  · have hq : q = q' := (enumSquare n w).injective (congrArg Sigma.fst h)
    subst q'
    have hf := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hv := congrArg Subtype.val hf
    have hi : i = i' := squareField_injective q.1 (Subtype.ext hv)
    exact Prod.ext rfl hi
  · obtain ⟨hv,hi⟩ := Prod.mk.inj h
    exact Prod.ext ((enumSix n d).injective hv) hi

lemma rawToPosition_surjective : Function.Surjective (rawToPosition n w d) := by
  intro p
  rcases p with a | (⟨b,⟨f,hf⟩⟩ | (⟨q,f⟩ | ⟨v,i⟩))
  · exact ⟨.inl ((enumTop n w).symm a),by simp only [rawToPosition,Equiv.apply_symm_apply]⟩
  · rcases f with e | r
    · have he : e ∈ fan (((enumFan n w).symm b).val.1) := by
        simpa only [occurrenceShape,rowSupport,Finset.mem_map,Function.Embedding.inl_apply,
          Sum.inl.injEq,exists_eq_right] using hf
      refine ⟨.inr (.inl ⟨(enumFan n w).symm b,⟨e,he⟩⟩),?_⟩
      simp only [rawToPosition,Sum.inr.injEq,Sum.inl.injEq]
      refine Sigma.ext ((enumFan n w).apply_symm_apply b) ?_
      exact (Subtype.heq_iff_coe_eq (by intro v; simp only [Equiv.apply_symm_apply])).mpr rfl
    · simp [rowSupport] at hf
  · have hf : f.val ∈ rowSupport (.inr (.inr (((enumSquare n w).symm q).1))) := f.property
    obtain ⟨i,hi⟩ := squareField_surjective (((enumSquare n w).symm q).1) ⟨f.val,hf⟩
    refine ⟨.inr (.inr (.inl ((enumSquare n w).symm q,i))),?_⟩
    simp only [rawToPosition,Sum.inr.injEq,Sum.inl.injEq]
    refine Sigma.ext ((enumSquare n w).apply_symm_apply q) ?_
    exact (Subtype.heq_iff_coe_eq (by intro v; simp only [Equiv.apply_symm_apply])).mpr
      (congrArg Subtype.val hi)
  · exact ⟨.inr (.inr (.inr ((enumSix n d).symm v,i))),by simp only [rawToPosition,Equiv.apply_symm_apply]⟩

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualLabel
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma squareSide_field (q : Square n w) (i : Fin 4) :
    (squareSide n w q i).1 = .inl ((q.2.val (squareField q.1 i)).1) := by
  fin_cases i <;>
    simp only [squareSide,letterDart,stepLetter,apply_ite,inverseLetter]
  all_goals simp [extendRow,squareField,rowSupport,squareSupport,MasterGraph.first,MasterGraph.second]
  all_goals split_ifs <;> rfl

lemma square_value_congr {q q' : Square n w} (h : q = q') (v : Field)
    (h1 : v ∈ rowSupport (.inr (.inr q.1))) (h2 : v ∈ rowSupport (.inr (.inr q'.1))) :
    q.2.val ⟨v,h1⟩ = q'.2.val ⟨v,h2⟩ := by
  cases h
  rfl

lemma representative_value (p : RawPosition n w d) :
    (walkLabel n w d (rawRepresentative n w d p)).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d p)).1) := by
  rcases p with a | (⟨b,e⟩ | (⟨q,i⟩ | ⟨q,i⟩))
  · change Sum.inl (a.val loose).1 = _
    simp only [rawToPosition,occurrenceValues,Equiv.symm_apply_apply]
  · change Sum.inl ((fanLetter n w ⟨b,e⟩).1) = _
    simp only [rawToPosition,occurrenceValues]
    apply congrArg Sum.inl
    apply congrArg Prod.fst
    exact fan_value_congr n w (Equiv.symm_apply_apply (enumFan n w) b).symm e.val _ _
  · change (squareSide n w q i).1 = _
    rw [squareSide_field]
    simp only [rawToPosition,occurrenceValues]
    apply congrArg Sum.inl
    apply congrArg Prod.fst
    exact square_value_congr n w ((enumSquare n w).symm_apply_apply q).symm _ _ _
  · change Sum.inl (q.val i).1 = _
    simp only [rawToPosition,occurrenceValues,Equiv.symm_apply_apply]

/-- Contact labels are compared only after forgetting orientation. Equal
unsigned labels are not used to identify distinct indexed positions. -/
lemma raw_label_value (s : WalkStep n w d) (hr : isLetter n w (walkLabel n w d s) = true) :
    (walkLabel n w d s).1 =
      .inl ((occurrenceValues n w d (rawToPosition n w d (rawPosition n w d s))).1) := by
  rcases raw_step_cases n w d s hr with h | h
  · conv_lhs => rw [h]
    exact representative_value n w d _
  · conv_lhs => rw [h,walkOpposite_label]
    exact representative_value n w d _

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end
