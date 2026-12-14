-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0200
import OAI.Fused.B0191
import OAI.Fused.B0183
import OAI.Fused.B0011
import OAI.Fused.B0163
import OAI.Fused.B0184

-- SOURCE OAI.Geometry.HyperbolicGroups.ConeTopGroup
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

def topPotential (a : Top n w) : MasterGraph.Vertex → H
  | .inl (.inl r) => macroPotential n w c a (MacroGraph.point (pointOfRepresentative r)) *
      radialValue n w c (slot n w a (pointOfRepresentative r)) ⟨.inl r,rfl⟩
  | .inl (.inr l) => macroPotential n w c a (MacroGraph.line l)
  | .inr _ => 1

include hc hcell in
lemma topPotential_edge (a : Top n w) (e : IncidenceTemplate.Edge) :
    topPotential n w c a (MasterGraph.source (.inl e)) * c (letterDart n w (a.val e)) =
    topPotential n w c a (MasterGraph.target (.inl e)) := by
  by_cases he : isLoose e
  · have he' : e = loose := Subtype.ext he
    subst e
    have hp := macroPotential_edge n w d c hc hcell a
      (show MacroGraph.Adjacent (MacroGraph.point 3) MacroGraph.exceptional from rfl)
    have hl := macroPotential_edge n w d c hc hcell a
      (show MacroGraph.Adjacent MacroGraph.exceptional (MacroGraph.line 4) from rfl)
    change (macroPotential n w c a (MacroGraph.point 3) *
      c (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,true)) * c (letterDart n w (a.val loose)) = _
    change macroPotential n w c a (MacroGraph.point 3) *
      c (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,true) = _ at hp
    rw [hp]
    exact hl
  · let i := pointOfRepresentative e.val.1
    have hf : e ∈ fan i := by simp [fan,i,he]
    have htri := fanTriangle_relation n w d c hc hcell ⟨slot n w a i,⟨e,hf⟩⟩
    have hadj : MacroGraph.Adjacent (MacroGraph.point i) (MacroGraph.line e.val.2) :=
      (edge_fan_vertices e i hf).2
    have hrad := macroPotential_edge n w d c hc hcell a hadj
    change (macroPotential n w c a (MacroGraph.point i) *
      radialValue n w c (slot n w a i) ⟨.inl e.val.1,rfl⟩) *
      c (letterDart n w (a.val e)) = macroPotential n w c a (MacroGraph.line e.val.2)
    rw [mul_assoc]
    change radialValue n w c (slot n w a i) ⟨.inl e.val.1,rfl⟩ *
      c (letterDart n w (a.val e)) =
      radialValue n w c (slot n w a i) ⟨.inr e.val.2,hadj⟩ at htri
    rw [htri]
    exact hrad

lemma row_extendCore_fan (l : Field → Alphabet n) (i : Fin 7) :
    TableModel.row rowSupport (extendCore n (fun e => l (.inl e))) (.inl i) =
    TableModel.row rowSupport l (.inl i) := by
  unfold TableModel.row
  apply congrArg (Sigma.mk _)
  funext f
  rcases f with ⟨e | s,h⟩
  · rfl
  · simp [rowSupport] at h

lemma row_extendCore_top (l : Field → Alphabet n) :
    TableModel.row rowSupport (extendCore n (fun e => l (.inl e))) (.inr (.inl ())) =
    TableModel.row rowSupport l (.inr (.inl ())) := by
  unfold TableModel.row
  apply congrArg (Sigma.mk _)
  funext f
  rcases f with ⟨e | s,h⟩
  · rfl
  · simp [rowSupport] at h

include hc hcell in
lemma top_relator_value (l : Field → Alphabet n)
    (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
    (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
    (v : MasterGraph.Vertex) (p : MasterGraph.Path v v) (core : p.IsCore) :
    p.eval l (c ∘ letterDart n w) = 1 := by
  let a : Top n w := ⟨fun e => l (.inl e),by
    constructor
    · simpa only [row_extendCore_top] using present
    · intro i; simpa only [row_extendCore_fan] using fans i⟩
  have hp : topPotential n w c a v * p.eval ((c ∘ letterDart n w) ∘ l) id =
      topPotential n w c a v := by
    apply p.eval_potential
    intro f hf
    obtain ⟨e,rfl⟩ := core f hf
    exact topPotential_edge n w d c hc hcell a e
  rw [MasterGraph.Path.eval_comp] at hp
  exact mul_left_cancel (hp.trans (mul_one _).symm)

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConePresentationGroup
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual indexed polygon words. Radial edges are not silently equated
or turned into extra letter relators. This bouquet presentation has extra
free factors relative to the graph fundamental group, but the original
letter relations still hold in it, which is all the disk producer needs. -/
abbrev PolygonGroup := PresentedGroup (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)

def polygonValue (e : Dart n w) : PolygonGroup n w d := PresentedGroup.mk _ (FreeGroup.mk [e])

lemma polygonValue_rev (e : Dart n w) :
    polygonValue n w d (rev n w e) = (polygonValue n w d e)⁻¹ := by
  unfold polygonValue
  rw [← map_inv]
  congr 1

lemma polygonValue_word (z : List (Dart n w)) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk z) = (z.map (polygonValue n w d)).prod := by
  induction z with
  | nil => exact map_one _
  | cons a z ih =>
    change PresentedGroup.mk _ (FreeGroup.mk ([a]++z)) = _
    rw [← FreeGroup.mul_mk,map_mul,ih]
    rfl

lemma polygonValue_cell (a : Cell n w d) :
    (List.ofFn (fun i => polygonValue n w d (side n w d a i))).prod = 1 := by
  have he := PresentedGroup.one_of_mem (show FreeGroup.mk (List.ofFn (side n w d a)) ∈
      FreeGroup.mk '' Set.range (boundary n w d).attachingWord from
    ⟨(boundary n w d).attachingWord a,⟨a,rfl⟩,rfl⟩)
  rw [polygonValue_word,List.map_ofFn] at he
  exact he

def freeComparison : FreeGroup (Fin (n+1)) →* PolygonGroup n w d :=
  (PresentedGroup.mk _).comp (FreeGroup.map (Sum.inl : Fin (n+1) → Edge n w))

lemma freeComparison_letter (a : Alphabet n) :
    freeComparison n w d (freeLetter n a) = polygonValue n w d (letterDart n w a) := by
  rw [freeLetter_mk]
  simp only [freeComparison,MonoidHom.comp_apply,FreeGroup.map.mk,List.map_cons,List.map_nil]
  rfl

lemma freeComparison_word (z : List (Alphabet n)) :
    freeComparison n w d (FreeGroup.mk z) =
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (z.map (letterDart n w))) := by
  simp only [freeComparison,MonoidHom.comp_apply,FreeGroup.map.mk]
  rfl

/-- Both arbitrary closed-walk relator families, including the exceptional
loose edge, and both decoration families are consequences of the literal
fan triangles and simple macro polygons. -/
lemma freeComparison_relator (r : FreeGroup (Fin (n+1))) (hr : Relator n w d r) :
    freeComparison n w d r = 1 := by
  have hc := polygonValue_rev n w d
  have hcell := polygonValue_cell n w d
  cases hr with
  | fan l i present v p fields =>
    rw [MasterGraph.Path.eval_map]
    simp only [freeComparison_letter]
    exact fan_relator_value n w d (polygonValue n w d) hc hcell l i present v p fields
  | top l present fans v p core =>
    rw [MasterGraph.Path.eval_map]
    simp only [freeComparison_letter]
    exact top_relator_value n w d (polygonValue n w d) hc hcell l present fans v p core
  | square l τ present =>
    rw [MasterGraph.squareWord_map]
    simp only [freeComparison_letter]
    exact square_relator_value n w d (polygonValue n w d) hc hcell l τ present
  | six x present =>
    rw [map_list_prod,List.map_ofFn]
    simp only [Function.comp_def,freeComparison_letter]
    exact six_relator_value n w d (polygonValue n w d) hcell x present

lemma relator_normalClosure_le :
    Subgroup.normalClosure (Relator n w d) ≤ (freeComparison n w d).ker := by
  apply Subgroup.normalClosure_le_normal
  intro r hr
  exact freeComparison_relator n w d r hr

/-- No round trip or presentation-equivalence assumption: every original
null letter word is an actual cone-polygon nullword. -/
theorem nullWord_to_polygon (z : List (Alphabet n))
    (hz : PresentedGroup.mk (Relator n w d) (FreeGroup.mk z) = 1) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (z.map (letterDart n w))) = 1 := by
  have hh := relator_normalClosure_le n w d (PresentedGroup.mk_eq_one_iff.mp hz)
  change freeComparison n w d (FreeGroup.mk z) = 1 at hh
  rwa [freeComparison_word] at hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeCellCollapse
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma square_collapsedBoundary (s : Square n w) :
    collapsedBoundary n w d (.inr (.inr (.inl s))) =
      literalSquare n (extendRow n (.inr (.inr s.1)) s.2.val) s.1 := by
  rfl

lemma six_collapsedBoundary (s : Six n d) :
    collapsedBoundary n w d (.inr (.inr (.inr s))) = List.ofFn s.val := by
  rfl

/-- Uniform factor 30 for every actual bounded normal-form cell. The
fan paths, macro walk, exceptional loose edge and both decoration families
have all been expanded literally into the finite simple-cycle presentation. -/
theorem cell_collapse_filling (a : Cell n w d) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d a) [] k := by
  rcases a with f | (a | (s | s))
  · obtain ⟨k,hk,hh⟩ := fan_collapse_filling n w d f
    exact ⟨k,by omega,hh⟩
  · exact top_collapse_filling n w d a
  · rw [square_collapsedBoundary]
    have hp : w (TableModel.row rowSupport (extendRow n (.inr (.inr s.1)) s.2.val)
        (.inr (.inr s.1))) = true := by
      simpa only [row_extend] using s.2.property
    refine ⟨1,by decide,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.square _ s.1 hp))
  · rw [six_collapsedBoundary]
    refine ⟨1,by decide,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.six s.val s.property))

lemma collapse_letter_word (z : List (Alphabet n)) :
    (z.map (letterDart n w)).flatMap (collapse n w) = z := by
  induction z with
  | nil => rfl
  | cons a z ih => simp only [List.map_cons,List.flatMap_cons,collapse_letter,List.singleton_append,ih]

/-- Quantitative replacement of a literal polygon word derivation. This is
an algebraic substitution theorem, not an assumed bound on disk production. -/
theorem polygon_filling_to_simple {z : List (Alphabet n)} {k : ℕ}
    (h : WordPictures.Homotopy (Set.range (boundary n w d).attachingWord)
      (z.map (letterDart n w)) [] k) :
    ∃ a ≤ 30*k, WordPictures.Homotopy (SimpleWordRelator n w d) z [] a := by
  have hs : ∀ r ∈ Set.range (boundary n w d).attachingWord,
      ∃ a ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d) (r.flatMap (collapse n w)) [] a := by
    rintro r ⟨c,rfl⟩
    exact cell_collapse_filling n w d c
  obtain ⟨a,ha,hh⟩ := h.substitute (collapse n w) (fun e => collapse_rev n w e) hs
  exact ⟨a,ha,by simpa only [collapse_letter_word,List.flatMap_nil] using hh⟩

/-- The cone-polygon comparison creates no new relations among original
letters. Combined with the opposite implication, it is an exact null-word
equivalence in the original marked presentation, not a surjection claim. -/
theorem nullWord_polygon_iff (z : List (Alphabet n)) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (boundary n w d).attachingWord)
      (FreeGroup.mk (z.map (letterDart n w))) = 1 ↔
    PresentedGroup.mk (Relator n w d) (FreeGroup.mk z) = 1 := by
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := WordPictures.existence (z.map (letterDart n w)) hz
    obtain ⟨a,ha,hh⟩ := polygon_filling_to_simple n w d hk
    have he := WordPictures.sound hh
    apply PresentedGroup.mk_eq_one_iff.mpr
    have hm := PresentedGroup.mk_eq_one_iff.mp he
    rw [simple_presentation_normalClosure] at hm
    exact hm
  · exact nullWord_to_polygon n w d z

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RankSampling
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace Occurrences

theorem eventually_exists_tables {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M : ℕ) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1))) := by
  have hs : Tendsto (fun N => ∑ j, (T j).rate N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => (T j).rate_tendsto)
  have hr := (rankRate_tendsto M α β δ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd' := ((SixTable.badPairs_rate_tendsto hd1 hτ0).add hr).const_mul ε
  have hh : Tendsto (fun N : ℕ => (∑ j, (T j).rate N) +
      ε*(60*(N:ℝ)^2*Real.exp (-τ^2*(N:ℝ)^(1-δ)/4) + rankRate M α β δ N)) atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero,Function.comp_def] using hs.add hd'
  have he := (hh.comp alphabet_size_tendsto).eventually (gt_mem_nhds hε0)
  let K : ℕ := Finset.univ.sup (fun j => (T j).threshold)
  have hK := alphabet_size_tendsto.eventually (eventually_ge_atTop K)
  filter_upwards [he,hK] with n hn hN
  exact exists_tables_of_estimate T M n ha hb hd hsmall
    (fun j => (Finset.le_sup (f := fun j => (T j).threshold) (Finset.mem_univ j)).trans hN)
    hε0 hε1 hτ0 hτ2 hn

/-- Arbitrary finite conditional sampling data and the literal bounded-rank
producer are simultaneous on arbitrarily large original signed alphabets. -/
theorem eventually_exists_tables_precision {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M : ℕ) {α β δ ξ τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hξ : 0 < ξ) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    ∀ᶠ n in atTop, ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w ξ := by
  let ε : ℝ := min (ξ/4) (1/4)
  have he0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have he4 : ε ≤ 1/4 := min_le_right _ _
  have he1 : ε < 1 := lt_of_le_of_lt he4 (by norm_num)
  have hq : ε/(1-ε) ≤ ξ/2 := by
    have hε : ε ≤ ξ/4 := min_le_left _ _
    have hh : ε/(1-ε) ≤ 2*ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1-ε)]
      nlinarith
    exact hh.trans (by linarith)
  have hd' : ∀ᶠ n in atTop, ∀ j : J,
      1 - ((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
        (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1) < ξ/2 := by
    rw [Filter.eventually_all]
    intro j
    exact ((FiniteLaw.distinct_error_tendsto ((T j).k+1)).comp alphabet_size_tendsto).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [eventually_exists_tables T M ha hb hd hd1 hsmall he0 he1 hτ0 hτ2,hd'] with n hn hdn
  obtain ⟨w,d,hw,hR,ht⟩ := hn
  refine ⟨w,d,hw,hR,fun j => (T j).satisfies_mono (ht j) ?_⟩
  linarith [hdn j]

end Occurrences

/-- A genuine stage with a bounded-rank certificate for the same arrays. The
size cutoff is arbitrary and fixed before the alphabet is selected. -/
structure RankSamplingStage (m M : ℕ) (φ : ℝ) extends SamplingStage m φ where
  rank_good : Occurrences.GoodUpTo M φ (8*φ) φ (Sum.elim master six)

lemma exists_rankSamplingStage (m M : ℕ) {φ : ℝ} (hφ : 0 < φ) (hφ1 : φ < 1)
    (hsmall : (m+1:ℝ)*(98*φ) ≤ 1/2) : Nonempty (RankSamplingStage m M φ) := by
  let T (j : ConditionalData × Fin (m+1)) := j.1.test j.2.val
  have hest : ∀ j, ((T j).k+1:ℝ)*(8*φ+90*φ) ≤ 1/2 := by
    intro j
    have hk : ((T j).k+1:ℝ) ≤ m+1 := by
      dsimp [T,ConditionalData.test]
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ j.2.isLt)
    have hh := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 98*φ)
    nlinarith
  have hh := Occurrences.eventually_exists_tables_precision T M hφ.le (by linarith : 7*φ ≤ 8*φ)
    hφ.le hφ1 hest (stageError_pos m) (stageError_pos m)
    ((stageError_le_third m).trans (by norm_num : (1:ℝ)/3 ≤ 2))
  obtain ⟨n,hn,hw⟩ := (hh.and (eventually_ge_atTop m)).exists
  obtain ⟨w,d,hd,hR,ht⟩ := hn
  have ht' (p : ConditionalData) (k : ℕ) (hk : k ≤ m) :
      (p.test k).Satisfies w (stageError m) := ht (p,⟨k,Nat.lt_succ_of_le hk⟩)
  have he : Nonempty Field := Fintype.card_pos_iff.mp (by rw [card_fields]; decide)
  let e : Field := Classical.choice he
  have hne := (ht' (singletonData e) 0 (Nat.zero_le _)).choose
  exact ⟨⟨⟨n,hw,w,d,hne,hd,ht'⟩,hR⟩⟩

/-- Diagonalizing in the desired diagram size imposes no additional sampling
hypothesis, and does not change the defining presentation. -/
def actualRankSamplingStage (M : ℕ → ℕ) (m : ℕ) : RankSamplingStage m (M m) (samplingParameter m) :=
  Classical.choice (exists_rankSamplingStage m (M m) (samplingParameter_pos m)
    (samplingParameter_lt_one m) (samplingParameter_small m))

def rankSelectedStage (M : ℕ → ℕ) (m : ℕ) : SamplingStage m (samplingParameter m) :=
  (actualRankSamplingStage M m).toSamplingStage

lemma rankSelectedStage_good (M : ℕ → ℕ) (m : ℕ) :
    Occurrences.GoodUpTo (M m) (samplingParameter m) (8*samplingParameter m) (samplingParameter m)
      (Sum.elim (rankSelectedStage M m).master (rankSelectedStage M m).six) :=
  (actualRankSamplingStage M m).rank_good

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SelectedPresentation
section
namespace OAI

section
section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace SamplingStage
variable {δ : ℕ → ℝ} (s : ∀ m, SamplingStage m (δ m))

abbrev LetterGroup (m : ℕ) := LetterPresentation.Group (s m).size (s m).master (s m).six

def letter (m : ℕ) : (Alphabet s) m → LetterGroup s m :=
  LetterPresentation.letter (s m).size (s m).master (s m).six

def inverse (m : ℕ) : (Alphabet s) m ≃ (Alphabet s) m :=
  LetterPresentation.inverseLetter (s m).size

lemma letter_inverse (m : ℕ) (i : (Alphabet s) m) :
    letter s m (inverse s m i) = (letter s m i)⁻¹ :=
  LetterPresentation.letter_inv _ _ _ _

lemma letter_generates (m : ℕ) : Subgroup.closure (Set.range (letter s m)) = ⊤ :=
  LetterPresentation.letter_generates _ _ _

def potential (m : ℕ) (a : (Matches s) m) : MasterGraph.Potential (label s m a) (letter s m) :=
  LetterPresentation.potential _ _ _ a

abbrev Rows (m : ℕ) (u : (Alphabet s) m) := SixTable.Rows (s m).six u
instance (m : ℕ) (u : (Alphabet s) m) : Nonempty (Rows s m u) :=
  SixTable.rows_nonempty ((stageError_le_third m).trans_lt (by norm_num)) (s m).six_good u

def rowLaw (m : ℕ) (u : (Alphabet s) m) : FiniteLaw (Rows s m u) := FiniteLaw.uniform

def row (m : ℕ) (u : (Alphabet s) m) (x : Rows s m u) : Fin 5 → (Alphabet s) m :=
  SixTable.row (s m).six u x

lemma row_relation (m : ℕ) (u : (Alphabet s) m) (x : Rows s m u) :
    (List.ofFn (letter s m ∘ row s m u x)).prod = (letter s m u)⁻¹ :=
  LetterPresentation.six_tail_relator _ _ _ _ _

lemma marginal (m : ℕ) (u : (Alphabet s) m) (j : Fin 5) (i : (Alphabet s) m) :
    (((rowLaw s m u).map (fun x => row s m u x j)).mass i) ≤ 2 / Fintype.card ((Alphabet s) m) :=
  SixTable.marginal_bound (stageError_le_third m) (s m).six_good u j i

/-- Concrete no-action conclusion for the literal random letter presentations,
provided the still-missing diagram argument proves those same groups infinite.
The sampling laws, relator potentials, row relations and marginals are proved,
not supplied by this hypothesis. -/
theorem eventually_noAction [∀ m, Infinite (LetterGroup s m)] :
    ∀ᶠ m in atTop, NoGeometricCATZeroAction (LetterGroup s m) :=
  MasterGraph.eventually_noAction (letter s) (inverse s) (letter_inverse s)
    (letter_generates s) (potential s) (samplingSequence s) (Rows s) (rowLaw s)
    (row s) (row_relation s) (marginal s)

end SamplingStage
end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end
