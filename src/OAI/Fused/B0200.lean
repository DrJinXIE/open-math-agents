-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0184
import OAI.Fused.B0011
import OAI.Fused.B0140
import OAI.Fused.B0165
import OAI.Fused.B0139
import OAI.Geometry.HyperbolicGroups.Occurrence
import OAI.Fused.B0027

-- SOURCE OAI.Geometry.HyperbolicGroups.SimpleLetterPresentation
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.LetterPresentation
open IncidenceTemplate CoreGeometry MasterGraph SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Exactly the source03 finite presentation: all simple cycles of each
included fan and compatible included top graph, plus the two decorations.
The underlying template graph is not quotiented by its random labels. -/
inductive SimpleWordRelator : List (Alphabet n) → Prop
  | fan (l : Field → Alphabet n) (i : Fin 7)
      (present : w (TableModel.row rowSupport l (.inl i)) = true)
      (v : CoreGeometry.Vertex) (p : (CoreWordGraph.graph (fan i)).Walk v v)
      (simple : p.IsCycle) :
      SimpleWordRelator (GraphWordFilling.word (CoreWordGraph.label (fan i) n l) p)
  | top (l : Field → Alphabet n)
      (present : w (TableModel.row rowSupport l (.inr (.inl ()))) = true)
      (fans : ∀ i : Fin 7, w (TableModel.row rowSupport l (.inl i)) = true)
      (v : CoreGeometry.Vertex) (p : (CoreWordGraph.graph Finset.univ).Walk v v)
      (simple : p.IsCycle) :
      SimpleWordRelator (GraphWordFilling.word (CoreWordGraph.label Finset.univ n l) p)
  | square (l : Field → Alphabet n) (τ : TwoPath)
      (present : w (TableModel.row rowSupport l (.inr (.inr τ))) = true) :
      SimpleWordRelator (literalSquare n l τ)
  | six (x : Fin 6 → Alphabet n) (present : d x = true) : SimpleWordRelator (List.ofFn x)

lemma simpleWordRelator_length {z : List (Alphabet n)} (hz : SimpleWordRelator n w d z) :
    z.length ≤ 18 := by
  cases hz with
  | fan l i present v p hp =>
      rw [GraphWordFilling.word_length]; exact CoreWordGraph.cycle_length _ p hp
  | top l present fans v p hp =>
      rw [GraphWordFilling.word_length]; exact CoreWordGraph.cycle_length _ p hp
  | square => simp [literalSquare]
  | six => simp

/-- Finiteness is proved from literal words, including coinciding labels and
repeated rows, not asserted as an extra presentation hypothesis. -/
theorem simpleWordRelator_finite : Set.Finite {z | SimpleWordRelator n w d z} := by
  let g : (Σ k : Fin 19, Fin k.val → Alphabet n) → List (Alphabet n) := fun x => List.ofFn x.2
  apply (Set.finite_range g).subset
  intro z hz
  refine ⟨⟨⟨z.length,by have hh := simpleWordRelator_length n w d hz; omega⟩,
    fun i => z[i]⟩,?_⟩
  exact List.ofFn_get z

lemma simpleWordRelator_original {z : List (Alphabet n)} (hz : SimpleWordRelator n w d z) :
    WordRelator n w d z := by
  cases hz with
  | fan l i present v p simple =>
    rw [← CoreWordGraph.toMaster_word]
    apply WordRelator.fan l i present (.inl v)
    intro f hf
    have hm := CoreWordGraph.toMaster_fields (fan i) p f (List.mem_toFinset.mp hf)
    obtain ⟨e,rfl,he⟩ := hm
    simpa [rowSupport] using he
  | top l present fans v p simple =>
    rw [← CoreWordGraph.toMaster_word]
    apply WordRelator.top l present fans (.inl v)
    intro f hf
    obtain ⟨e,rfl,he⟩ := CoreWordGraph.toMaster_fields Finset.univ p f hf
    exact ⟨e,rfl⟩
  | square l τ present => exact WordRelator.square l τ present
  | six x present => exact WordRelator.six x present

lemma fan_fields {v z : MasterGraph.Vertex} (i : Fin 7)
    (p : MasterGraph.Path v z) (hp : p.fields.toFinset ⊆ rowSupport (.inl i)) :
    CoreWordGraph.Fields (fan i) p := by
  intro f hf
  have hh := hp (List.mem_toFinset.mpr hf)
  rcases f with e | x
  · exact ⟨e,rfl,by simpa [rowSupport] using hh⟩
  · simp [rowSupport] at hh

lemma top_fields {v z : MasterGraph.Vertex} (p : MasterGraph.Path v z) (hp : p.IsCore) :
    CoreWordGraph.Fields Finset.univ p := by
  intro f hf
  obtain ⟨e,rfl⟩ := hp f hf
  exact ⟨e,rfl,Finset.mem_univ _⟩

/-- Every ORIGINAL relator has a quantitative derivation in the finite
simple-cycle presentation. The bound is its literal length (zero included). -/
theorem relator_simple_filling {z : List (Alphabet n)} (hz : WordRelator n w d z) :
    ∃ a ≤ z.length, WordPictures.Homotopy (SimpleWordRelator n w d) z [] a := by
  cases hz with
  | fan l i present v p fields =>
    have hp := fan_fields i p fields
    obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling (CoreWordGraph.label (fan i) n l)
      (CoreWordGraph.label_rev _ _ _) (SimpleWordRelator n w d)
      (fun v p h => SimpleWordRelator.fan l i present v p h) (CoreWordGraph.path _ p hp)
    rw [CoreWordGraph.path_word] at hh
    rw [CoreWordGraph.path_length] at ha
    exact ⟨a,by simpa only [pathWord_length] using ha,hh⟩
  | top l present fans v p core =>
    have hp := top_fields p core
    obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling (CoreWordGraph.label Finset.univ n l)
      (CoreWordGraph.label_rev _ _ _) (SimpleWordRelator n w d)
      (fun v p h => SimpleWordRelator.top l present fans v p h) (CoreWordGraph.path _ p hp)
    rw [CoreWordGraph.path_word] at hh
    rw [CoreWordGraph.path_length] at ha
    exact ⟨a,by simpa only [pathWord_length] using ha,hh⟩
  | square l τ present =>
    refine ⟨1,by simp [literalSquare],?_⟩
    simpa only [List.nil_append,List.append_nil] using
      (WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.square l τ present)))
  | six x present =>
    refine ⟨1,by simp,?_⟩
    simpa only [List.nil_append,List.append_nil] using
      (WordPictures.Homotopy.move (WordPictures.Move.face [] [] _
        (SimpleWordRelator.six x present)))

/-- Exact normal-closure equality, giving the same original marked group,
not merely a surjection from a conveniently chosen finite presentation. -/
theorem simple_presentation_normalClosure :
    Subgroup.normalClosure (FreeGroup.mk '' SimpleWordRelator n w d) =
    Subgroup.normalClosure (Relator n w d) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_mono
    rintro _ ⟨z,hz,rfl⟩
    rw [← wordRelator_image]
    exact ⟨z,simpleWordRelator_original n w d hz,rfl⟩
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    rw [← wordRelator_image] at hg
    obtain ⟨z,hz,rfl⟩ := hg
    obtain ⟨a,ha,hh⟩ := relator_simple_filling n w d hz
    apply PresentedGroup.mk_eq_one_iff.mp
    have he := WordPictures.sound hh
    exact he

end HyperbolicObstruction.LetterPresentation
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeLetterCollapse
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def radialWord (f : Fan n w) (v : FanVertex f.val.1) : List (Alphabet n) :=
  GraphWordFilling.word (CoreWordGraph.label (fan f.val.1) n (extendRow n (.inl f.val.1) f.val.2))
    (CoreWordGraph.fanRoute f.val.1 v)

/-- Literal radial-path collapse of the actual cone one-skeleton. It fixes
all letter edges, and does not identify two indexed radial positions. -/
def collapse : Dart n w → List (Alphabet n)
  | (.inl a,b) => [(a,b)]
  | (.inr ⟨f,v⟩,true) => radialWord n w f v
  | (.inr ⟨f,v⟩,false) => FreeGroup.invRev (radialWord n w f v)

lemma collapse_rev (e : Dart n w) : collapse n w (rev n w e) = FreeGroup.invRev (collapse n w e) := by
  rcases e with ⟨a|⟨f,v⟩,b⟩ <;> cases b <;>
    simp only [collapse,rev,Bool.not_false,Bool.not_true,FreeGroup.invRev_invRev] <;> rfl

lemma collapse_letter (a : Alphabet n) : collapse n w (letterDart n w a) = [a] := rfl

lemma collapse_length (e : Dart n w) : (collapse n w e).length ≤ 2 := by
  rcases e with ⟨a|⟨f,v⟩,b⟩ <;> cases b
  · simp [collapse]
  · simp [collapse]
  · simpa only [collapse,FreeGroup.invRev_length,radialWord,GraphWordFilling.word_length] using
      CoreWordGraph.fanRoute_length f.val.1 v
  · simpa only [collapse,radialWord,GraphWordFilling.word_length] using
      CoreWordGraph.fanRoute_length f.val.1 v

def collapsedBoundary (c : Cell n w d) : List (Alphabet n) :=
  (List.ofFn (side n w d c)).flatMap (collapse n w)

lemma fan_edge_adj (f : FanTriangle n w) :
    (CoreWordGraph.graph (fan f.1.val.1)).Adj (fanLeft n w f).val (fanRight n w f).val :=
  ⟨f.2.val,rfl,f.2.property⟩

lemma fan_edge_label (f : FanTriangle n w) :
    CoreWordGraph.label (fan f.1.val.1) n (extendRow n (.inl f.1.val.1) f.1.val.2)
      ⟨((fanLeft n w f).val,(fanRight n w f).val),fan_edge_adj n w f⟩ = fanLetter n w f := by
  change extendRow n (.inl f.1.val.1) f.1.val.2 (.inl f.2.val) = _
  simp [extendRow,fanLetter,show (.inl f.2.val : Field) ∈ rowSupport (.inl f.1.val.1) from
    by simp [rowSupport]]

def fanCollapsedWalk (f : FanTriangle n w) :
    (CoreWordGraph.graph (fan f.1.val.1)).Walk (.inl (CoreWordGraph.base f.1.val.1))
      (.inl (CoreWordGraph.base f.1.val.1)) :=
  (CoreWordGraph.fanRoute f.1.val.1 (fanLeft n w f)).append
    (.cons (fan_edge_adj n w f) (CoreWordGraph.fanRoute f.1.val.1 (fanRight n w f)).reverse)

lemma fanCollapsedWalk_length (f : FanTriangle n w) : (fanCollapsedWalk n w f).length ≤ 5 := by
  have hl := CoreWordGraph.fanRoute_length f.1.val.1 (fanLeft n w f)
  have hr := CoreWordGraph.fanRoute_length f.1.val.1 (fanRight n w f)
  simp only [fanCollapsedWalk,Walk.length_append,Walk.length_cons,Walk.length_reverse]
  omega

lemma fanCollapsedWalk_word (f : FanTriangle n w) :
    GraphWordFilling.word (CoreWordGraph.label (fan f.1.val.1) n (extendRow n (.inl f.1.val.1) f.1.val.2))
      (fanCollapsedWalk n w f) = collapsedBoundary n w d (.inl f) := by
  rw [fanCollapsedWalk,GraphWordFilling.word_append,GraphWordFilling.word_cons,
    GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),fan_edge_label]
  change _ = radialWord n w f.1 (fanLeft n w f) ++
    ([fanLetter n w f] ++ (FreeGroup.invRev (radialWord n w f.1 (fanRight n w f)) ++ []))
  simp only [List.append_nil, List.singleton_append, radialWord]

/-- The actual source fan-triangle substitution, including backtracking fan
paths, needs no more than five faces of the finite simple-cycle presentation. -/
theorem fan_collapse_filling (f : FanTriangle n w) :
    ∃ a ≤ 5, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d (.inl f)) [] a := by
  let l := extendRow n (.inl f.1.val.1) f.1.val.2
  have hp : w (TableModel.row rowSupport l (.inl f.1.val.1)) = true := by
    simpa only [l,row_extend] using f.1.property
  obtain ⟨a,ha,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label (fan f.1.val.1) n l) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d) (fun v p h => SimpleWordRelator.fan l f.1.val.1 hp v p h)
    (fanCollapsedWalk n w f)
  refine ⟨a,ha.trans (fanCollapsedWalk_length n w f),?_⟩
  dsimp only [l] at hh
  rw [fanCollapsedWalk_word n w d f] at hh
  exact hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroGroup
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction
namespace MacroGraph

lemma route_exists (v : Vertex) : Nonempty (graph.Walk (point 0) v) := by
  rcases v with ((i|l)|⟨⟩)
  · fin_cases i
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 2) (point 1) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 2) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 6) (point 3) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 2) (point 4) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 5) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 6) (point 6) from by simp only [graph]; decide) SimpleGraph.Walk.nil))⟩
  · fin_cases l
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 2) (line 0) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) SimpleGraph.Walk.nil)⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 2) from by simp only [graph]; decide) SimpleGraph.Walk.nil)⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 5) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 5) (line 3) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 2) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 2) (line 4) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 1) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 1) (point 5) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 5) (line 5) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩
    · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) SimpleGraph.Walk.nil)⟩
  · exact ⟨(SimpleGraph.Walk.cons (show graph.Adj (point 0) (line 6) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (line 6) (point 3) from by simp only [graph]; decide) (SimpleGraph.Walk.cons (show graph.Adj (point 3) (exceptional) from by simp only [graph]; decide) SimpleGraph.Walk.nil)))⟩

def route (v : Vertex) : graph.Walk (point 0) v := Classical.choice (route_exists v)

end MacroGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma macro_darts (a : Top n w) {u : MacroGraph.Vertex}
    (p : MacroGraph.graph.Walk u u) (hp : p.IsCycle) :
    p.darts.map (fun e => macroStep n w a e.adj) = List.ofFn (topSide n w (a,⟨u,⟨p,hp⟩⟩)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hil : i < p.length := by simpa using hi
    have hid : i < p.darts.length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map,List.getElem_ofFn,topSide]
    have he : p.darts[i]'hid = ⟨⟨p.getVert i,p.getVert (finRotate p.length ⟨i,hil⟩).val⟩,
        (MacroGraph.ofCycle p hp).adjacent ⟨i,hil⟩⟩ := by
      rw [SimpleGraph.Walk.darts_getElem_eq_getVert i hid]
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · rfl
      · change p.getVert (i+1) = p.getVert (finRotate p.length ⟨i,hil⟩).val
        have hn : 0 < p.length := lt_of_lt_of_le (by decide : 0 < 3) hp.three_le_length
        have : NeZero p.length := ⟨by omega⟩
        rw [finRotate_apply,Fin.val_add]
        have hone : ((1 : Fin p.length) : ℕ) = 1 := by
          change 1 % p.length = 1
          exact Nat.mod_eq_of_lt (by have := hp.three_le_length; omega)
        rw [hone]
        by_cases hh : i+1 < p.length
        · rw [Nat.mod_eq_of_lt hh]
        · have he : i+1 = p.length := by simp only [List.length_map,SimpleGraph.Walk.length_darts] at hi; omega
          rw [he,Nat.mod_self,SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero]
    exact congrArg (fun e : MacroGraph.graph.Dart => macroStep n w a e.adj) he

variable {H : Type*} [_root_.Group H] (c : Dart n w → H)
  (hc : ∀ e, c (rev n w e) = (c e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => c (side n w d a i))).prod = 1)

def macroValue (a : Top n w) : MacroGraph.graph.Dart → H := fun e => c (macroStep n w a e.adj)
include hc in
lemma macroValue_symm (a : Top n w) (e : MacroGraph.graph.Dart) :
    macroValue n w c a e.symm = (macroValue n w c a e)⁻¹ := by
  exact (congrArg c (macroStep_reverse n w a e.adj)).trans (hc _)

include hcell in
lemma macro_cycle (a : Top n w) (u : MacroGraph.Vertex)
    (p : MacroGraph.graph.Walk u u) (hp : p.IsCycle) :
    GraphGroupWalk.eval (macroValue n w c a) p = 1 := by
  have hf := hcell (.inr (.inl (a,⟨u,⟨p,hp⟩⟩)))
  change (List.ofFn (fun i => c (topSide n w (a,⟨u,⟨p,hp⟩⟩) i))).prod = 1 at hf
  have hm := congrArg (fun l : List (Dart n w) => (l.map c).prod) (macro_darts n w a p hp)
  have hh : ((List.ofFn (topSide n w (a,⟨u,⟨p,hp⟩⟩))).map c).prod = 1 := by
    simpa only [List.map_ofFn,Function.comp_def] using hf
  change (List.map (fun e : MacroGraph.graph.Dart => c (macroStep n w a e.adj)) p.darts).prod = 1
  simpa only [List.map_map,Function.comp_def] using hm.trans hh

def macroPotential (a : Top n w) (v : MacroGraph.Vertex) : H :=
  GraphGroupWalk.eval (macroValue n w c a) (MacroGraph.route v)

include hc hcell in
lemma macroPotential_edge (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    macroPotential n w c a u * c (macroStep n w a h) = macroPotential n w c a v := by
  exact GraphGroupWalk.route_edge (macroValue n w c a) (macroValue_symm n w c hc a)
    (macro_cycle n w d c hcell a) (MacroGraph.route u) (MacroGraph.route v) h

end ConeSkeleton
end HyperbolicObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeTopCollapse
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction
namespace CoreWordGraph
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph

lemma label_congr (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l k : Field → Alphabet n) (h : ∀ e ∈ S, l (.inl e) = k (.inl e)) (e : (graph S).Dart) :
    label S n l e = label S n k e := by
  unfold label stepLetter
  rw [MasterGraph.coreStep_field,h _ (core_edge_mem S e.adj)]

lemma word_congr (S : Finset IncidenceTemplate.Edge) (n : ℕ)
    (l k : Field → Alphabet n) (h : ∀ e ∈ S, l (.inl e) = k (.inl e))
    {a b : CoreGeometry.Vertex} (p : (graph S).Walk a b) :
    GraphWordFilling.word (label S n l) p = GraphWordFilling.word (label S n k) p := by
  unfold GraphWordFilling.word
  apply List.map_congr_left
  intro e he
  exact label_congr S n l k h e

end CoreWordGraph
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation SimpleGraph
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma slot_radial_word (a : Top n w) (i : Fin 7) (v : FanVertex i) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val))
      ((CoreWordGraph.fanRoute i v).map (CoreWordGraph.inclusion (fan i))) =
      radialWord n w (slot n w a i) v := by
  rw [CoreWordGraph.inclusion_word]
  apply CoreWordGraph.word_congr
  intro e he
  simp [extendRow,slot,show (.inl e : Field) ∈ rowSupport (.inl i) from by simpa [rowSupport] using he]

def macroBase : MacroGraph.Vertex → CoreGeometry.Vertex
  | .inl (.inl i) => .inl (CoreWordGraph.base i)
  | .inl (.inr l) => .inr l
  | .inr _ => .inl 3

/-- Send apex i to its fixed actual fan base and expand radial edges by
fixed fan paths. The exceptional two-step incidence uses the genuine loose
letter, not a fictitious eighth fan. -/
def macroRoute {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    (CoreWordGraph.graph Finset.univ).Walk (macroBase u) (macroBase v) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact (CoreWordGraph.fanRoute i ⟨.inr m,h⟩).map (CoreWordGraph.inclusion (fan i))
  · have hi : i = 3 := h
    subst i
    exact (CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map (CoreWordGraph.inclusion (fan 3))
  · exact ((CoreWordGraph.fanRoute j ⟨.inr l,h⟩).map (CoreWordGraph.inclusion (fan j))).reverse
  · exact h.elim
  · have hl : l = 4 := h
    subst l
    exact .cons (show (CoreWordGraph.graph Finset.univ).Adj (.inr 4) (.inl 3) from
      ⟨loose,rfl,Finset.mem_univ _⟩) .nil
  · have hj : j = 3 := h
    subst j
    exact ((CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map (CoreWordGraph.inclusion (fan 3))).reverse
  · have hm : m = 4 := h
    subst m
    exact .cons (show (CoreWordGraph.graph Finset.univ).Adj (.inl 3) (.inr 4) from
      ⟨loose,rfl,Finset.mem_univ _⟩) .nil
  · exact h.elim

lemma macroRoute_length {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    (macroRoute h).length ≤ 2 := by
  have mapped_length (i : Fin 7) (v : FanVertex i) :
      ((CoreWordGraph.fanRoute i v).map (CoreWordGraph.inclusion (fan i))).length ≤ 2 :=
    (Walk.length_map (CoreWordGraph.inclusion (fan i)) (CoreWordGraph.fanRoute i v)).trans_le
      (CoreWordGraph.fanRoute_length i v)
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact mapped_length i ⟨.inr m, h⟩
  · have hi : i = 3 := h; subst i
    exact mapped_length 3 ⟨.inl 3, by decide⟩
  · exact (Walk.length_reverse _).trans_le (mapped_length j ⟨.inr l, h⟩)
  · exact h.elim
  · have hl : l = 4 := h; subst l
    change (1 : ℕ) ≤ 2
    decide
  · have hj : j = 3 := h; subst j
    exact (Walk.length_reverse _).trans_le (mapped_length 3 ⟨.inl 3, by decide⟩)
  · have hm : m = 4 := h; subst m
    change (1 : ℕ) ≤ 2
    decide
  · exact h.elim

lemma macroRoute_word (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val)) (macroRoute h) =
      collapse n w (macroStep n w a h) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact slot_radial_word n w a i ⟨.inr m,h⟩
  · have hi : i = 3 := h; subst i
    exact slot_radial_word n w a 3 ⟨.inl 3,by decide⟩
  · change GraphWordFilling.word _ ((CoreWordGraph.fanRoute j ⟨.inr l,h⟩).map _).reverse = _
    rw [GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),slot_radial_word]
    rfl
  · exact h.elim
  · have hl : l = 4 := h; subst l
    change [inverseLetter n (a.val loose)] = _
    rfl
  · have hj : j = 3 := h; subst j
    change GraphWordFilling.word _ ((CoreWordGraph.fanRoute 3 ⟨.inl 3,by decide⟩).map _).reverse = _
    rw [GraphWordFilling.word_reverse _ (CoreWordGraph.label_rev _ _ _),slot_radial_word]
    rfl
  · have hm : m = 4 := h; subst m
    rfl
  · exact h.elim

def topCollapsedWalk (a : TopPolygon n w) :
    (CoreWordGraph.graph Finset.univ).Walk (macroBase a.2.1) (macroBase a.2.1) :=
  GraphWordFilling.expand macroBase (fun {_ _} h => macroRoute h) a.2.2.val

lemma topCollapsedWalk_length (a : TopPolygon n w) : (topCollapsedWalk n w a).length ≤ 30 := by
  have hl := GraphWordFilling.expand_length macroBase (fun {_ _} h => macroRoute h)
    2 (fun {_ _} h => macroRoute_length h) a.2.2.val
  have hp := MacroGraph.cycle_perimeter a.2.2.val a.2.2.property
  exact hl.trans (by omega)

lemma topCollapsedWalk_word (a : TopPolygon n w) :
    GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.1.val))
      (topCollapsedWalk n w a) = collapsedBoundary n w d (.inr (.inl a)) := by
  rw [topCollapsedWalk,GraphWordFilling.expand_word]
  change _ = (List.ofFn (topSide n w a)).flatMap (collapse n w)
  rw [← macro_darts n w a.1 a.2.2.val a.2.2.property,List.flatMap_map]
  apply List.flatMap_congr
  intro e he
  exact macroRoute_word n w a.1 e.adj

/-- Every actual simple top polygon collapses to a core closed walk of length
at most thirty, and hence to at most thirty exact finite-presentation faces. -/
theorem top_collapse_filling (a : TopPolygon n w) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      (collapsedBoundary n w d (.inr (.inl a))) [] k := by
  obtain ⟨k,hk,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label Finset.univ n (extendCore n a.1.val)) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d)
    (fun v p h => SimpleWordRelator.top (extendCore n a.1.val) a.1.property.1 a.1.property.2 v p h)
    (topCollapsedWalk n w a)
  exact ⟨k,hk.trans (topCollapsedWalk_length n w a),by rw [topCollapsedWalk_word n w d a] at hh; exact hh⟩

end ConeSkeleton
end HyperbolicObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroFaceFilling
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- The source's fifteen-side bound read directly from the actual cyclic
macro-face parametrization, without identifying random letters. -/
lemma macro_parametrization_card (p : Perm D) (j : D → MacroGraph.graph.Dart)
    (hc : ∀ x, (j (p x)).fst = (j x).snd)
    (hi : Function.Injective (fun x => (j x).fst))
    (hb : ∀ x, p (p x) ≠ x) : Fintype.card D ≤ 15 := by
  let b := (Fintype.equivFin D).symm
  let Q : MacroGraph.Polygon := {
    n := Fintype.card D
    vertex := fun i => (j (b i)).fst
    next := b.trans (p.trans b.symm)
    injective := hi.comp b.injective
    adjacent := by
      intro i
      change MacroGraph.Adjacent (j (b i)).fst (j (b (b.symm (p (b i))))).fst
      rw [b.apply_symm_apply,hc]
      exact (j (b i)).adj
    no_backtrack := by
      intro i he
      have hh := congrArg b he
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hh
      exact hb (b i) hh }
  exact Q.perimeter_le

/-- A literal bounded free macro face has a cost at most thirty in the exact
finite simple-cycle presentation, via genuine core-graph routes. -/
theorem macro_boundary_filling (a : Top n w) (p : Perm D) (j : D → MacroGraph.graph.Dart)
    (hc : ∀ x, (j (p x)).fst = (j x).snd)
    (hi : Function.Injective (fun x => (j x).fst))
    (hb : ∀ x, p (p x) ≠ x)
    (xs : List D) (hx : IsBoundary p xs) (hne : xs ≠ []) :
    ∃ k ≤ 30, WordPictures.Homotopy (SimpleWordRelator n w d)
      ((xs.map (fun x => macroStep n w a (j x).adj)).flatMap (collapse n w)) [] k := by
  obtain ⟨v,q,hq⟩ := hx.graph_closed_walk j (fun x _ => hc x) hne
  have hl : q.length ≤ 15 := by
    rw [← SimpleGraph.Walk.length_darts,hq,List.length_map]
    exact (List.Nodup.length_le_card hx.nodup).trans (macro_parametrization_card p j hc hi hb)
  let q' := GraphWordFilling.expand macroBase (fun {_ _} h => macroRoute h) q
  have hlen : q'.length ≤ 30 := by
    have h := GraphWordFilling.expand_length macroBase (fun {_ _} h => macroRoute h)
      2 (fun {_ _} h => macroRoute_length h) q
    exact h.trans (by omega)
  obtain ⟨k,hk,hh⟩ := GraphWordFilling.closed_filling
    (CoreWordGraph.label Finset.univ n (extendCore n a.val)) (CoreWordGraph.label_rev _ _ _)
    (SimpleWordRelator n w d)
    (fun v p h => SimpleWordRelator.top (extendCore n a.val) a.property.1 a.property.2 v p h) q'
  refine ⟨k,hk.trans hlen,?_⟩
  have hword : GraphWordFilling.word (CoreWordGraph.label Finset.univ n (extendCore n a.val)) q' =
      ((xs.map (fun x => macroStep n w a (j x).adj)).flatMap (collapse n w)) := by
    simp only [q',GraphWordFilling.expand_word,hq,List.flatMap_map]
    apply List.flatMap_congr
    intro x hx
    exact macroRoute_word n w a (j x).adj
  rwa [hword] at hh

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroRadialIndex
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

/-- Read only the indexed radial port, not its numerical letter assignment,
back into the subdivided macro template. -/
def radialTemplate : Dart n w → Option (MacroGraph.Vertex × MacroGraph.Vertex)
  | (.inl _,_) => none
  | (.inr ⟨b,v⟩,true) => some (MacroGraph.point b.val.1,
      match v.val with | .inl _ => .inr () | .inr l => .inl (.inr l))
  | (.inr _,false) => none

lemma macroStep_radialTemplate (a : Top n w) (e : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true) :
    radialTemplate n w (macroStep n w a e.adj) = some e.toProd := by
  rcases e with ⟨⟨u,v⟩,h⟩
  change MacroGraph.Adjacent u v at h
  change isApex n w (start n w (macroStep n w a h)) = true at ha
  change radialTemplate n w (macroStep n w a h) = some (u,v)
  rw [macroStep_start] at ha
  rcases u with ((i|l)|⟨⟩)
  · rcases v with ((j|m)|⟨⟩)
    · exact h.elim
    · rfl
    · have hi : i = 3 := h; subst i; rfl
  · cases ha
  · cases ha

lemma macroStep_radial_injective (a : Top n w) (e k : MacroGraph.graph.Dart)
    (ha : isApex n w (start n w (macroStep n w a e.adj)) = true)
    (h : macroStep n w a e.adj = macroStep n w a k.adj) : e = k := by
  have hb : isApex n w (start n w (macroStep n w a k.adj)) = true := by rw [← h]; exact ha
  have hh := congrArg (radialTemplate n w) h
  rw [macroStep_radialTemplate n w a e ha,macroStep_radialTemplate n w a k hb] at hh
  exact SimpleGraph.Dart.ext e k (Option.some.inj hh)

lemma macroVertex_at_apex (a : Top n w) (u : MacroGraph.Vertex) (b : Fan n w)
    (h : macroVertex n w a u = .inr b) : u = MacroGraph.point b.val.1 := by
  rcases u with ((i|l)|⟨⟩)
  · have hb : slot n w a i = b := Sum.inr.inj h
    have hi := congrArg (fun b : Fan n w => b.val.1) hb
    exact congrArg MacroGraph.point hi
  · cases h
  · cases h

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Shape
section
namespace OAI

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
namespace Occurrences

namespace Shape
variable {s u q v : ℕ} (T : Shape s u q)

/-- Literal field positions in source diagram:rank. -/
abbrev Pos (v : ℕ) := Fin s ⊕ ((Σ b : Fin u, rowSupport (.inl (T.1 b))) ⊕
  ((Σ e : Fin q, squareSupport (T.2.2 e)) ⊕ (Fin v × Fin 6)))

abbrev Trial (s u q v : ℕ) := Fin s ⊕ (Fin u ⊕ (Fin q ⊕ Fin v))

def coreCoord (a : Fin s) (e : Edge) : T.Pos v :=
  if he : isLoose e then .inl a else
    .inr (.inl ⟨(T.2.1 a (pointOfRepresentative e.val.1)).val,
      ⟨.inl e, by
        simp only [rowSupport,Finset.mem_map,Function.Embedding.inl_apply,
          Sum.inl.injEq]
        refine ⟨e,?_,rfl⟩
        simp only [fan,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨(T.2.1 a (pointOfRepresentative e.val.1)).property.symm,he⟩⟩⟩)

def topCoord (a : Fin s) (f : rowSupport (.inr (.inl ()))) : T.Pos v :=
  match f with
  | ⟨.inl e,_⟩ => T.coreCoord a e
  | ⟨.inr _,h⟩ => False.elim (by simp [rowSupport] at h)

/-- Every position refers to the original arrays. A top is its independent
mark, not a new independent copy of its correlated fan entries. -/
def row {A : Type*} (σ : T.Pos v → A) : Trial s u q v → Entry A
  | .inl a => .inl ⟨.inr (.inl ()),fun f => σ (T.topCoord a f)⟩
  | .inr (.inl b) => .inl ⟨.inl (T.1 b),fun f => σ (.inr (.inl ⟨b,f⟩))⟩
  | .inr (.inr (.inl e)) => .inl ⟨.inr (.inr (T.2.2 e)),fun f => σ (.inr (.inr (.inl ⟨e,f⟩)))⟩
  | .inr (.inr (.inr e)) => .inr (fun i => σ (.inr (.inr (.inr (e,i)))))

def cost (α β δ : ℝ) : Trial s u q v → ℝ
  | .inl _ => -actualRowCost α β δ (.inr (.inl ()))
  | .inr (.inl b) => -actualRowCost α β δ (.inl (T.1 b))
  | .inr (.inr (.inl e)) => -actualRowCost α β δ (.inr (.inr (T.2.2 e)))
  | .inr (.inr (.inr _)) => -3-δ

lemma probability_row {A : Type*} [Fintype A] (α β δ : ℝ) (σ : T.Pos v → A)
    (r : Trial s u q v) : probability α β δ A (T.row σ r) =
      (Fintype.card A:ℝ)^(T.cost α β δ r) := by
  rcases r with a | (b | (e | e)) <;> rfl

lemma square_card (τ : TwoPath) : (squareSupport τ).card = 4 := by
  simp [squareSupport,twoPath_ne τ]

lemma cardinal_positions : Fintype.card (T.Pos v) = s + (∑ b, (fan (T.1 b)).card) + 4*q + 6*v := by
  rw [← Nat.card_eq_fintype_card]
  simp only [Pos, Nat.card_sum, Nat.card_sigma, Nat.card_prod, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, rowSupport, Finset.card_map,
    square_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Cancellation of the field count with the exact negative Bernoulli costs.
This is the source rank budget, with p=3-beta and f=2-alpha. -/
lemma rank_budget (α β δ : ℝ) : (Fintype.card (T.Pos v):ℝ) + ∑ r : Trial s u q v, T.cost α β δ r =
    ((3-β)-7*(2-α))*s + (2-α)*u + (2-δ)*q + (3-δ)*v := by
  rw [cardinal_positions]
  simp only [cost,Fintype.sum_sum_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,actualRowCost,rowCost,rowSurcharge]
  push_cast
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The source good-rank condition for this literal collection shape. -/
def Good {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) : Prop :=
  ∀ σ : T.Pos v → SymmetricAlphabet n,
    Function.Injective (T.row σ) → BernoulliCandidates.Present T.row w σ →
      (Coincidence.unsignedRank σ : ℝ) ≤
        ((3-β)-7*(2-α))*s + (2-α)*u + (2-δ)*q + (3-δ)*v

instance {n : ℕ} (α β δ : ℝ) : DecidablePred (T.Good (v := v) (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

lemma not_good_iff {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :
    ¬T.Good (v := v) α β δ w ↔ Coincidence.RankBad (T.row (v := v)) (∑ r : Trial s u q v, T.cost α β δ r) w := by
  classical
  simp only [Good,Coincidence.RankBad,T.rank_budget,not_forall,not_le]
  aesop

/-- Source diagram:rank for a fixed shape, uniformly over all literal signed
assignments and all distinct actual trials. -/
theorem bad_bound {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬T.Good (v := v) α β δ w) ≤
      Coincidence.rankRate (Fintype.card (T.Pos v)) (∑ r : Trial s u q v, T.cost α β δ r)
        (Fintype.card (SymmetricAlphabet n)) := by
  classical
  simp_rw [T.not_good_iff]
  exact Coincidence.rank_bad_bound T.row _ _ (T.cost α β δ) (T.probability_row α β δ)

end Shape
end Occurrences
end IncidenceTemplate
end HyperbolicObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ActualOccurrenceShape
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

noncomputable instance : Fintype (Top n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Fan n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Square n w) := Fintype.ofFinite _
noncomputable instance : Fintype (Six n d) := Fintype.ofFinite _

abbrev enumTop := Fintype.equivFin (Top n w)
abbrev enumFan := Fintype.equivFin (Fan n w)
abbrev enumSquare := Fintype.equivFin (Square n w)
abbrev enumSix := Fintype.equivFin (Six n d)

/-- One index for every actual included trial, with all seven fan slots and
no duplication of a top by its boundary cycle or by decoration coordinates. -/
def occurrenceShape : Occurrences.Shape (Fintype.card (Top n w))
    (Fintype.card (Fan n w)) (Fintype.card (Square n w)) :=
  ⟨fun b => ((enumFan n w).symm b).val.1,
    (fun a i => ⟨enumFan n w (slot n w ((enumTop n w).symm a) i), by
      simp only [Equiv.symm_apply_apply]; rfl⟩),
    fun e => ((enumSquare n w).symm e).1⟩

/-- The literal signed values at original field positions. -/
def occurrenceValues : (occurrenceShape n w).Pos (Fintype.card (Six n d)) → Alphabet n
  | .inl a => ((enumTop n w).symm a).val loose
  | .inr (.inl ⟨b,f⟩) => ((enumFan n w).symm b).val.2 f
  | .inr (.inr (.inl ⟨e,f⟩)) => ((enumSquare n w).symm e).2.val f
  | .inr (.inr (.inr (e,i))) => ((enumSix n d).symm e).val i

lemma loose_unique (e : IncidenceTemplate.Edge) (he : isLoose e) : e = loose := by
  exact Subtype.ext he

lemma fan_value_congr {b b' : Fan n w} (hb : b = b') (e : IncidenceTemplate.Edge)
    (he : Sum.inl e ∈ rowSupport (.inl b.val.1))
    (he' : Sum.inl e ∈ rowSupport (.inl b'.val.1)) :
    b.val.2 ⟨.inl e,he⟩ = b'.val.2 ⟨.inl e,he'⟩ := by
  cases hb
  rfl

lemma occurrence_core_value (a : Fin (Fintype.card (Top n w))) (e : IncidenceTemplate.Edge) :
    occurrenceValues n w d ((occurrenceShape n w).coreCoord a e) = ((enumTop n w).symm a).val e := by
  unfold Occurrences.Shape.coreCoord
  split_ifs with he
  · change ((enumTop n w).symm a).val loose = _
    rw [loose_unique e he]
  · apply fan_value_congr n w ((enumFan n w).symm_apply_apply
      (slot n w ((enumTop n w).symm a) (pointOfRepresentative e.val.1))) e
    simp [rowSupport, slot, fan]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl, he⟩

abbrev OccurrenceTrial := Occurrences.Shape.Trial (Fintype.card (Top n w))
  (Fintype.card (Fan n w)) (Fintype.card (Square n w)) (Fintype.card (Six n d))

def occurrenceTrial : OccurrenceTrial n w d → Occurrences.Entry (Alphabet n)
  | .inl a => .inl (TableModel.row rowSupport (extendCore n ((enumTop n w).symm a).val) (.inr (.inl ())))
  | .inr (.inl b) => .inl ⟨.inl ((enumFan n w).symm b).val.1, ((enumFan n w).symm b).val.2⟩
  | .inr (.inr (.inl e)) => .inl ⟨.inr (.inr ((enumSquare n w).symm e).1), ((enumSquare n w).symm e).2.val⟩
  | .inr (.inr (.inr e)) => .inr ((enumSix n d).symm e).val

lemma occurrence_row (r : OccurrenceTrial n w d) :
    (occurrenceShape n w).row (occurrenceValues n w d) r = occurrenceTrial n w d r := by
  rcases r with a | (b | (e | e))
  · apply congrArg Sum.inl
    change (⟨.inr (.inl ()),_⟩ : TableModel.Entry rowSupport) = ⟨.inr (.inl ()),_⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    funext f
    rcases f with ⟨f,hf⟩
    rcases f with e | g
    · exact occurrence_core_value n w d a e
    · simp [rowSupport] at hf
  · rfl
  · rfl
  · rfl

lemma occurrenceTrial_injective : Function.Injective (occurrenceTrial n w d) := by
  intro x y h
  rcases x with a | (b | (e | f)) <;> rcases y with a' | (b' | (e' | f'))
  · apply congrArg Sum.inl
    apply (enumTop n w).symm.injective
    apply Subtype.ext
    exact top_row_injective n (Sum.inl.inj h)
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases h
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · apply congrArg (Sum.inr ∘ Sum.inl)
    apply (enumFan n w).symm.injective
    apply Subtype.ext
    have hh := Sum.inl.inj h
    change (⟨.inl _,_⟩ : TableModel.Entry rowSupport) = ⟨.inl _,_⟩ at hh
    have hb := Sum.inl.inj (congrArg Sigma.fst hh)
    apply Sigma.ext hb
    exact (Sigma.mk.inj_iff.mp hh).2
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases h
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · cases (congrArg Sigma.fst (Sum.inl.inj h))
  · apply congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
    apply (enumSquare n w).symm.injective
    have hinj : Function.Injective (fun x : Square n w =>
        (⟨.inr (.inr x.1),x.2.val⟩ : TableModel.Entry rowSupport)) := by
      rintro ⟨e,⟨v,hv⟩⟩ ⟨e',⟨v',hv'⟩⟩ hh
      have he : e = e' := Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst hh))
      subst e'
      have hvv : v = v' := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
      subst v'
      rfl
    exact hinj (Sum.inl.inj h)
  · cases h
  · cases h
  · cases h
  · cases h
  · apply congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr)
    apply (enumSix n d).symm.injective
    exact Subtype.ext (Sum.inr.inj h)

lemma occurrence_row_injective : Function.Injective ((occurrenceShape n w).row (occurrenceValues n w d)) := by
  intro x y h
  rw [occurrence_row,occurrence_row] at h
  exact occurrenceTrial_injective n w d h

lemma occurrence_present : BernoulliCandidates.Present (occurrenceShape n w).row
    (Sum.elim w d) (occurrenceValues n w d) := by
  intro r
  rw [occurrence_row]
  rcases r with a | (b | (e | e))
  · exact ((enumTop n w).symm a).property.1
  · exact ((enumFan n w).symm b).property
  · exact ((enumSquare n w).symm e).2.property
  · exact ((enumSix n d).symm e).property

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RankCollection
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences

instance shapeFintype (s u q : ℕ) : Fintype (Shape s u q) := by
  classical
  unfold Shape
  letI (t : Fin u → Fin 7) : Fintype ((Fin s → (i : Fin 7) → {b : Fin u // t b = i}) ×
      (Fin q → TwoPath)) := inferInstance
  infer_instance

/-- Each count is bounded separately. Thus every collection of at most M
occurrences is included, with all its retained fan slots. This harmless stronger
finite family needs no union over diagram copies or equality guesses. -/
abbrev BoundedShape (M : ℕ) := Σ s : Fin (M+1), Σ u : Fin (M+1),
  Σ q : Fin (M+1), Σ _ : Fin (M+1), Shape s u q

instance (M : ℕ) : Fintype (BoundedShape M) := by
  classical
  unfold BoundedShape
  infer_instance

namespace BoundedShape
variable {M : ℕ} (b : BoundedShape M)
abbrev tops := b.1.val
abbrev fans := b.2.1.val
abbrev squares := b.2.2.1.val
abbrev sixes := b.2.2.2.1.val
abbrev shape : Shape b.tops b.fans b.squares := b.2.2.2.2

def Good {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :=
  b.shape.Good (v := b.sixes) α β δ w
instance {n : ℕ} (α β δ : ℝ) : DecidablePred (b.Good (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

def rate (α β δ N : ℝ) : ℝ :=
  Coincidence.rankRate (Fintype.card (b.shape.Pos b.sixes))
    (∑ r : Shape.Trial b.tops b.fans b.squares b.sixes, b.shape.cost α β δ r) N

lemma rate_nonneg (α β δ : ℝ) {N : ℝ} (hN : 0 ≤ N) : 0 ≤ b.rate α β δ N :=
  Coincidence.rankRate_nonneg _ _ hN

lemma rate_tendsto (α β δ : ℝ) : Tendsto (b.rate α β δ) atTop (𝓝 0) :=
  Coincidence.rankRate_tendsto _ _

lemma bad_bound {n : ℕ} {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬b.Good α β δ w) ≤
      b.rate α β δ (Fintype.card (SymmetricAlphabet n)) :=
  b.shape.bad_bound ha hb hd
end BoundedShape

/-- The exact source diagram:rank conclusion at any fixed finite size. -/
def GoodUpTo (M : ℕ) {n : ℕ} (α β δ : ℝ) (w : Entry (SymmetricAlphabet n) → Bool) :=
  ∀ b : BoundedShape M, b.Good α β δ w
instance (M : ℕ) {n : ℕ} (α β δ : ℝ) : DecidablePred (GoodUpTo M (n := n) α β δ) :=
  fun _ => Classical.propDecidable _

def rankRate (M : ℕ) (α β δ N : ℝ) : ℝ := ∑ b : BoundedShape M, b.rate α β δ N

lemma rankRate_nonneg (M : ℕ) (α β δ : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ rankRate M α β δ N := Finset.sum_nonneg fun b _ => b.rate_nonneg α β δ hN

lemma rankRate_tendsto (M : ℕ) (α β δ : ℝ) : Tendsto (rankRate M α β δ) atTop (𝓝 0) := by
  unfold rankRate
  simpa only [rankRate,Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (BoundedShape M)) (fun b _ => b.rate_tendsto α β δ)

/-- The bounded-rank bad-event probability tends to zero, with literal costs
and original full probability space. -/
theorem rank_bad_bound (M : ℕ) {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).prob (fun w => ¬GoodUpTo M α β δ w) ≤
      rankRate M α β δ (Fintype.card (SymmetricAlphabet n)) := by
  classical
  simp only [GoodUpTo,not_forall]
  exact (FiniteLaw.prob_exists_le _ _).trans (Finset.sum_le_sum fun b _ => b.bad_bound ha hb hd)

lemma GoodUpTo.rank_bound {M n s u q v : ℕ} {α β δ : ℝ}
    {w : Entry (SymmetricAlphabet n) → Bool} (h : GoodUpTo M α β δ w)
    (T : Shape s u q) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M) :
    T.Good (v := v) α β δ w :=
  h ⟨⟨s,Nat.lt_succ_of_le hs⟩,⟨u,Nat.lt_succ_of_le hu⟩,
    ⟨q,Nat.lt_succ_of_le hq⟩,⟨v,Nat.lt_succ_of_le hv⟩,T⟩

lemma GoodUpTo.mono {M L n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hLM : L ≤ M) : GoodUpTo L α β δ w := by
  intro b
  exact h.rank_bound b.shape ((Nat.le_of_lt_succ b.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.2.1.isLt).trans hLM)
    ((Nat.le_of_lt_succ b.2.2.2.1.isLt).trans hLM)

end IncidenceTemplate.Occurrences
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RankSelection
section
namespace OAI

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace FiniteLaw

lemma bernoulliProduct_sum_expect {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (f : (I ⊕ J → Bool) → ℝ) :
    (bernoulliProduct (Sum.elim p q) (fun i => by cases i <;> simp_all)).expect f =
      ((bernoulliProduct p hp).prod (bernoulliProduct q hq)).expect
        (fun z => f (Sum.elim z.1 z.2)) := by
  unfold expect
  rw [← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp
    (fun w => (bernoulliProduct (Sum.elim p q) _).mass w * f w)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [bernoulliProduct,prod,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

end FiniteLaw
namespace IncidenceTemplate
namespace Occurrences

lemma expect_join {n : ℕ} {α β δ : ℝ} (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (f : (Entry (SymmetricAlphabet n) → Bool) → ℝ) :
    (FiniteLaw.bernoulliProduct (probability α β δ (SymmetricAlphabet n))
      (probability_mem ha hb hd)).expect f =
    ((TableModel.law rowSupport (actualProbability α β δ (SymmetricAlphabet n))
      (actualProbability_mem ha hb hd)).prod (SixTable.law (A := SymmetricAlphabet n) δ hd)).expect
        (fun z => f (Sum.elim z.1 z.2)) := by
  convert FiniteLaw.bernoulliProduct_sum_expect
    (fun e : TableModel.Entry (A := SymmetricAlphabet n) rowSupport => actualProbability α β δ (SymmetricAlphabet n) e.1)
    (fun _ : Fin 6 → SymmetricAlphabet n => SixTable.probability (A := SymmetricAlphabet n) δ)
    (fun e => actualProbability_mem ha hb hd e.1) (fun _ => SixTable.probability_mem hd) f using 1
  · congr 2
    funext e
    cases e <;> rfl
  · rfl

lemma rank_bad_join_bound (M : ℕ) {n : ℕ} {α β δ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ) :
    ((TableModel.law rowSupport (actualProbability α β δ (SymmetricAlphabet n))
      (actualProbability_mem ha hb hd)).prod (SixTable.law (A := SymmetricAlphabet n) δ hd)).prob
        (fun z => ¬GoodUpTo M α β δ (Sum.elim z.1 z.2)) ≤
      rankRate M α β δ (Fintype.card (SymmetricAlphabet n)) := by
  have hh := rank_bad_bound M (n := n) ha hb hd
  unfold FiniteLaw.prob at *
  rw [expect_join ha hb hd] at hh
  exact hh

/-- Simultaneous selection with the genuine bounded-rank event, not independent
new copies of the arrays used for sampling. -/
theorem exists_tables_of_estimate {J : Type*} [Fintype J]
    (T : J → ConditionalTest) (M n : ℕ) {α β δ ε τ : ℝ}
    (ha : 0 ≤ α) (hb : 7*α ≤ β) (hd : 0 ≤ δ)
    (hsmall : ∀ j, ((T j).k+1:ℝ)*(β+90*δ) ≤ 1/2)
    (hN : ∀ j, (T j).threshold ≤ Fintype.card (SymmetricAlphabet n))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2)
    (hest : (∑ j, (T j).rate (Fintype.card (SymmetricAlphabet n))) +
      ε*(60*(Fintype.card (SymmetricAlphabet n):ℝ)^2*
        Real.exp (-τ^2*(Fintype.card (SymmetricAlphabet n):ℝ)^(1-δ)/4) +
        rankRate M α β δ (Fintype.card (SymmetricAlphabet n))) < ε) :
    ∃ (w : TableModel.Entry (A := SymmetricAlphabet n) rowSupport → Bool)
      (d : (Fin 6 → SymmetricAlphabet n) → Bool),
      ¬SixTable.BadPairs δ τ d ∧ GoodUpTo M α β δ (Sum.elim w d) ∧
      ∀ j, (T j).Satisfies w
        (ε/(1-ε) + (1-((Fintype.card (SymmetricAlphabet n)).descFactorial ((T j).k+1):ℝ)/
          (Fintype.card (SymmetricAlphabet n):ℝ)^((T j).k+1))) := by
  classical
  let A := SymmetricAlphabet n
  let μ : FiniteLaw (TableModel.Entry (A := A) rowSupport → Bool) :=
    TableModel.law rowSupport (actualProbability α β δ A) (actualProbability_mem ha hb hd)
  let ν := SixTable.law (A := A) δ hd
  let E (j : J) (w : TableModel.Entry (A := A) rowSupport → Bool) :=
    (T j).error α β δ ha hb hd (hN j) w
  have hx (j : J) : (μ.prod ν).expect (fun z => E j z.1) ≤ (T j).rate (Fintype.card A) := by
    rw [FiniteLaw.expect_prod_fst]
    exact ConditionalTest.expectedError _ ha hb hd (hsmall j) (hN j)
  let B (z : (TableModel.Entry (A := A) rowSupport → Bool) × ((Fin 6 → A) → Bool)) :=
    SixTable.BadPairs δ τ z.2 ∨ ¬GoodUpTo M α β δ (Sum.elim z.1 z.2)
  have hb' : (μ.prod ν).prob B ≤
      60*(Fintype.card A:ℝ)^2*Real.exp (-τ^2*(Fintype.card A:ℝ)^(1-δ)/4) +
        rankRate M α β δ (Fintype.card A) := by
    apply (FiniteLaw.prob_or_le (μ.prod ν) _ _).trans
    apply add_le_add _ (rank_bad_join_bound M ha hb hd)
    unfold FiniteLaw.prob
    rw [FiniteLaw.expect_prod_snd μ ν (fun d => if SixTable.BadPairs δ τ d then 1 else 0)]
    exact SixTable.badPairs_bound hd hτ0 hτ2
  have hh : (∑ j, (μ.prod ν).expect (fun z => E j z.1)) + ε*(μ.prod ν).prob B < ε :=
    lt_of_le_of_lt (add_le_add (Finset.sum_le_sum fun j _ => hx j)
      (mul_le_mul_of_nonneg_left hb' hε0.le)) hest
  obtain ⟨⟨w,d⟩,hw,hE⟩ := FiniteLaw.exists_good_simultaneously (μ.prod ν) (fun j z => E j z.1)
    (fun j z => ConditionalTest.error_nonneg _ _ _ _ _ _ _ _ _) B hε0 hh
  refine ⟨w,d,fun h => hw (Or.inl h),not_not.mp (fun h => hw (Or.inr h)),?_⟩
  exact fun j => (T j).satisfies_of_error ha hb hd (hN j) w hε1 (hE j).le

end Occurrences
end IncidenceTemplate
end HyperbolicObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.RestrictOccurrence
section
namespace OAI

noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape

variable {s u q v : ℕ} (T : Shape s u q)

/-- Integer weights on the occurrences, with fan slots retained at every level. -/
structure Weights where
  top : Fin s → ℕ
  fan : Fin u → ℕ
  square : Fin q → ℕ
  six : Fin v → ℕ
  slot : ∀ a i, top a ≤ fan (T.2.1 a i).val

namespace Weights
variable {T}
variable (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

def position : T.Pos v → ℕ
  | .inl a => W.top a
  | .inr (.inl ⟨b,_⟩) => W.fan b
  | .inr (.inr (.inl ⟨e,_⟩)) => W.square e
  | .inr (.inr (.inr (e,_))) => W.six e

abbrev TopAt (j : ℕ) := {a : Fin s // j < W.top a}
abbrev FanAt (j : ℕ) := {b : Fin u // j < W.fan b}
abbrev SquareAt (j : ℕ) := {e : Fin q // j < W.square e}
abbrev SixAt (j : ℕ) := {e : Fin v // j < W.six e}

abbrev topEnum (j : ℕ) := Fintype.equivFin (W.TopAt j)
abbrev fanEnum (j : ℕ) := Fintype.equivFin (W.FanAt j)
abbrev squareEnum (j : ℕ) := Fintype.equivFin (W.SquareAt j)
abbrev sixEnum (j : ℕ) := Fintype.equivFin (W.SixAt j)

abbrev topIndex (j : ℕ) (a : Fin (Fintype.card (W.TopAt j))) : Fin s := ((W.topEnum j).symm a).val
abbrev fanIndex (j : ℕ) (b : Fin (Fintype.card (W.FanAt j))) : Fin u := ((W.fanEnum j).symm b).val
abbrev squareIndex (j : ℕ) (e : Fin (Fintype.card (W.SquareAt j))) : Fin q := ((W.squareEnum j).symm e).val
abbrev sixIndex (j : ℕ) (e : Fin (Fintype.card (W.SixAt j))) : Fin v := ((W.sixEnum j).symm e).val

/-- The literal collection at level j; a retained top keeps every fan slot. -/
def atLevel (j : ℕ) : Shape (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) :=
  ⟨fun b => T.1 (W.fanIndex j b),
    (fun a i => ⟨W.fanEnum j ⟨(T.2.1 (W.topIndex j a) i).val,
      lt_of_lt_of_le ((W.topEnum j).symm a).property (W.slot _ i)⟩, by
        simp only [fanIndex,Equiv.symm_apply_apply]
        exact (T.2.1 (W.topIndex j a) i).property⟩),
    fun e => T.2.2 (W.squareIndex j e)⟩

/-- Positions and trials embed in the unchanged original arrays. -/
def embedPosition (j : ℕ) : (W.atLevel j).Pos (Fintype.card (W.SixAt j)) → T.Pos v
  | .inl a => .inl (W.topIndex j a)
  | .inr (.inl ⟨b,f⟩) => .inr (.inl ⟨W.fanIndex j b,f⟩)
  | .inr (.inr (.inl ⟨e,f⟩)) => .inr (.inr (.inl ⟨W.squareIndex j e,f⟩))
  | .inr (.inr (.inr (e,i))) => .inr (.inr (.inr (W.sixIndex j e,i)))

def embedTrial (j : ℕ) : Trial (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) (Fintype.card (W.SixAt j)) → Trial s u q v
  | .inl a => .inl (W.topIndex j a)
  | .inr (.inl b) => .inr (.inl (W.fanIndex j b))
  | .inr (.inr (.inl e)) => .inr (.inr (.inl (W.squareIndex j e)))
  | .inr (.inr (.inr e)) => .inr (.inr (.inr (W.sixIndex j e)))

lemma embedPosition_injective (j : ℕ) : Function.Injective (W.embedPosition j) := by
  intro x y h
  rcases x with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩)) <;>
    rcases y with a' | (⟨b',f'⟩ | (⟨e',f'⟩ | ⟨e',i'⟩)) <;>
    simp only [embedPosition,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (W.topEnum j).symm.injective (Subtype.ext h)
  · have hb : b = b' := (W.fanEnum j).symm.injective (Subtype.ext (congrArg Sigma.fst h))
    subst b'
    cases h
    rfl
  · have he : e = e' := (W.squareEnum j).symm.injective (Subtype.ext (congrArg Sigma.fst h))
    subst e'
    cases h
    rfl
  · obtain ⟨he,hi⟩ := Prod.mk.inj h
    exact Prod.ext ((W.sixEnum j).symm.injective (Subtype.ext he)) hi

lemma embedTrial_injective (j : ℕ) : Function.Injective (W.embedTrial j) := by
  intro x y h
  rcases x with a | (b | (e | e)) <;>
    rcases y with a' | (b' | (e' | e')) <;>
    simp only [embedTrial,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at h ⊢
  · exact (W.topEnum j).symm.injective (Subtype.ext h)
  · exact (W.fanEnum j).symm.injective (Subtype.ext h)
  · exact (W.squareEnum j).symm.injective (Subtype.ext h)
  · exact (W.sixEnum j).symm.injective (Subtype.ext h)

lemma image_embedPosition (j : ℕ) : Finset.univ.image (W.embedPosition j) =
    Finset.univ.filter (fun p => j < W.position p) := by
  ext p
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨x,rfl⟩
    rcases x with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
    · exact ((W.topEnum j).symm a).property
    · exact ((W.fanEnum j).symm b).property
    · exact ((W.squareEnum j).symm e).property
    · exact ((W.sixEnum j).symm e).property
  · intro hp
    rcases p with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
    · exact ⟨.inl (W.topEnum j ⟨a,hp⟩),by simp only [embedPosition,topIndex,Equiv.symm_apply_apply]⟩
    · refine ⟨.inr (.inl ⟨W.fanEnum j ⟨b,hp⟩,⟨f.val,?_⟩⟩),?_⟩
      · simpa only [atLevel,fanIndex,Equiv.symm_apply_apply] using f.property
      · simp only [embedPosition,Sum.inr.injEq,Sum.inl.injEq]
        refine Sigma.ext ?_ ?_
        · exact congrArg Subtype.val ((W.fanEnum j).symm_apply_apply ⟨b,hp⟩)
        · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
          · intro x; simp only [fanIndex,Equiv.symm_apply_apply]
          · rfl
    · refine ⟨.inr (.inr (.inl ⟨W.squareEnum j ⟨e,hp⟩,⟨f.val,?_⟩⟩)),?_⟩
      · simpa only [atLevel,squareIndex,Equiv.symm_apply_apply] using f.property
      · simp only [embedPosition,Sum.inr.injEq,Sum.inl.injEq]
        refine Sigma.ext ?_ ?_
        · exact congrArg Subtype.val ((W.squareEnum j).symm_apply_apply ⟨e,hp⟩)
        · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
          · intro x; simp only [squareIndex,Equiv.symm_apply_apply]
          · rfl
    · exact ⟨.inr (.inr (.inr (W.sixEnum j ⟨e,hp⟩,i))),by simp only [embedPosition,sixIndex,Equiv.symm_apply_apply]⟩

lemma coreCoord_embed (j : ℕ) (a : Fin (Fintype.card (W.TopAt j))) (e : Edge) :
    W.embedPosition j ((W.atLevel j).coreCoord (v := Fintype.card (W.SixAt j)) a e) =
      T.coreCoord (v := v) (W.topIndex j a) e := by
  simp only [coreCoord]
  split_ifs <;> simp [embedPosition,atLevel,fanIndex]
  refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
  · intro f; simp only [Equiv.symm_apply_apply]
  · rfl

lemma row_embed {A : Type*} (j : ℕ) (σ : T.Pos v → A)
    (r : Trial (Fintype.card (W.TopAt j)) (Fintype.card (W.FanAt j))
    (Fintype.card (W.SquareAt j)) (Fintype.card (W.SixAt j))) :
    (W.atLevel j).row (σ ∘ W.embedPosition j) r = T.row σ (W.embedTrial j r) := by
  rcases r with a | (b | (e | e))
  · simp only [row,embedTrial]
    apply congrArg Sum.inl
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    funext f
    rcases f with ⟨f,hf⟩
    rcases f with e | x
    · simp only [Function.comp_apply,topCoord,coreCoord_embed]
    · simp [rowSupport] at hf
  · rfl
  · rfl
  · rfl

lemma rank_embed {n : ℕ} (j : ℕ) (σ : T.Pos v → SymmetricAlphabet n) :
    Coincidence.unsignedRank (σ ∘ W.embedPosition j) =
      Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) := by
  rw [← image_embedPosition]
  simp only [Coincidence.unsignedRank,Coincidence.rankOn,Coincidence.unsignedValues,
    Finset.card_image_of_injective _ (W.embedPosition_injective j),Finset.card_univ,
    Finset.image_image,Function.comp_def]

/-- Any good bounded-rank table supplies the full weighted-level estimates on
actual field positions; the restricted collection is reindexed rather than
assumed to satisfy a new condition. -/
theorem rank_level_bound {M n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ) (j : ℕ) :
    (Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) : ℝ) ≤
      ((3-β)-7*(2-α)) * Fintype.card (W.TopAt j) + (2-α) * Fintype.card (W.FanAt j) +
        (2-δ) * Fintype.card (W.SquareAt j) + (3-δ) * Fintype.card (W.SixAt j) := by
  have hh := h.rank_bound (v := Fintype.card (W.SixAt j)) (W.atLevel j)
    ((Fintype.card_subtype_le _).trans (by simpa using hs))
    ((Fintype.card_subtype_le _).trans (by simpa using hu))
    ((Fintype.card_subtype_le _).trans (by simpa using hq))
    ((Fintype.card_subtype_le _).trans (by simpa using hv))
  rw [← W.rank_embed j σ]
  apply hh
  · intro a b hab
    simp only [W.row_embed] at hab
    exact W.embedTrial_injective j (hi hab)
  · intro r
    rw [W.row_embed]
    exact hp _

end Weights
end IncidenceTemplate.Occurrences.Shape
end HyperbolicObstruction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WeightedRank
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape.Weights

variable {s u q v : ℕ} {T : Shape s u q} (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

lemma positions_le {K : ℕ} (ht : ∀ a, W.top a ≤ K) (hf : ∀ b, W.fan b ≤ K)
    (hq : ∀ e, W.square e ≤ K) (hd : ∀ e, W.six e ≤ K) (p : T.Pos v) : W.position p ≤ K := by
  rcases p with a | (⟨b,f⟩ | (⟨e,f⟩ | ⟨e,i⟩))
  · exact ht a
  · exact hf b
  · exact hq e
  · exact hd e

lemma layer_card {I : Type*} [Fintype I] (r : I → ℕ) (K : ℕ) (h : ∀ i, r i ≤ K) :
    (∑ j ∈ Finset.range K, (Fintype.card {i : I // j < r i} : ℝ)) = ∑ i, (r i : ℝ) := by
  classical
  have hh := Coincidence.layer_cake Finset.univ r K (fun i _ => h i)
  exact_mod_cast (by simpa only [Fintype.card_subtype] using hh :
    (∑ j ∈ Finset.range K, Fintype.card {i : I // j < r i}) = ∑ i, r i)

/-- Source weighted-coincidence for literal field positions and the SAME good
arrays that were selected with all conditional tests. -/
theorem weighted_rank_bound {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K) :
    ((∑ j ∈ Finset.range K, Coincidence.rankOn (fun p => (σ p).1)
      (Finset.univ.filter (fun p => j < W.position p)) : ℕ) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
        (2-δ) * (∑ e, (W.square e : ℝ)) + (3-δ) * (∑ e, (W.six e : ℝ)) := by
  push_cast
  have hh := Finset.sum_le_sum (s := Finset.range K)
    (fun j _ => W.rank_level_bound h hs hu hq hv σ hi hp j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simpa only [TopAt,FanAt,SquareAt,SixAt,layer_card W.top K htK,layer_card W.fan K hfK,
    layer_card W.square K hqK,layer_card W.six K hdK] using hh

/-- Literal internal-letter-contact estimate. The hypotheses on contacts are
exactly the indexed-side normality and side multiplicity conditions supplied
by source normal form; arbitrary cycles of contacts are allowed. -/
theorem contact_bound {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K)
    {E : Type*} [Fintype E] [DecidableEq E] (l r : E → T.Pos v)
    (hne : ∀ e, l e ≠ r e) (hc : ∀ e, (σ (l e)).1 = (σ (r e)).1)
    (hcap : ∀ p, (Finset.univ.filter (fun e => l e = p ∨ r e = p)).card ≤ W.position p) :
    (Fintype.card E : ℝ) ≤ ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) +
      (2-α) * (∑ b, (W.fan b : ℝ)) + (2-δ) * (∑ e, (W.square e : ℝ)) +
      (3-δ) * (∑ e, (W.six e : ℝ)) := by
  have hh := Coincidence.contacts_le_weighted_rank (fun p => (σ p).1) W.position l r hne hc hcap K
    (W.positions_le htK hfK hqK hdK)
  exact (Nat.cast_le.mpr hh).trans (W.weighted_rank_bound h hs hu hq hv σ hi hp htK hfK hqK hdK)

end IncidenceTemplate.Occurrences.Shape.Weights
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Fragment
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
namespace IncidenceTemplate.Occurrences.Shape

/-- Exact source defect constant. It depends on the fixed parameters, not on
alphabet size, the picture or fragment. -/
def defectConstant (α β δ : ℝ) : ℝ := min (β-7*α) (min (α/5) δ)

lemma defectConstant_pos {α β δ : ℝ} (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    0 < defectConstant α β δ := by
  exact lt_min (sub_pos.mpr hb) (lt_min (div_pos ha (by norm_num)) hd)

/-- Per-fan normal link data, all indexed sides, and elementary side counts of
an actual fragment. No filling or area inequality is a field of this structure. -/
structure FragmentData {s u q v : ℕ} (T : Shape s u q) (W : T.Weights (v := v)) where
  r : Fin u → ℕ
  slots : Fin u → ℕ
  links : (b : Fin u) → FanLink.FanData (r b) (slots b) s
  weight_eq : ∀ b, (links b).weight = W.fan b
  slots_eq : (∑ b, slots b) = 7 * ∑ a, W.top a
  turns_ge : 3 * (∑ a, W.top a) ≤ ∑ b, (links b).turns
  contacts : ℕ
  left : Fin contacts → T.Pos v
  right : Fin contacts → T.Pos v
  different : ∀ e, left e ≠ right e
  capacity : ∀ p, (Finset.univ.filter (fun e => left e = p ∨ right e = p)).card ≤ W.position p
  rawBoundary : ℕ
  radialBoundary : ℕ
  raw_sides : rawBoundary + 2*contacts = (∑ b, (links b).triangles) +
    (∑ b, (links b).payments) + 4*(∑ e, W.square e) + 6*(∑ e, W.six e)
  radial_sides : (∑ b, (links b).boundary) ≤ radialBoundary

namespace FragmentData
variable {s u q v : ℕ} {T : Shape s u q} {W : T.Weights (v := v)} (F : FragmentData T W)

def tops (_F : FragmentData T W) : ℕ := ∑ a, W.top a
def triangles : ℕ := ∑ b, (F.links b).triangles
def squares (_F : FragmentData T W) : ℕ := ∑ e, W.square e
def hexagons (_F : FragmentData T W) : ℕ := ∑ e, W.six e
def fanWeight (_F : FragmentData T W) : ℕ := ∑ b, W.fan b
def payments : ℕ := ∑ b, (F.links b).payments
def partialCount : ℕ := ∑ b, (F.links b).partialCount
def area : ℕ := F.tops + F.triangles + F.squares + F.hexagons
def boundary : ℕ := F.rawBoundary + F.radialBoundary

def defect (α β δ : ℝ) : ℝ := (β-7*α)*F.tops + α*F.fanWeight + δ*(F.squares+F.hexagons)

lemma nominal_apex :
    3*(F.tops:ℝ) + 2*((F.fanWeight:ℝ)-7*F.tops) ≤
      ((F.triangles:ℝ)+F.payments)/2 + 2*F.partialCount := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (F.links b).apex_bound)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
    F.weight_eq] at hh
  have hs : (∑ b, (F.slots b:ℝ)) = 7*(F.tops:ℝ) := by
    exact_mod_cast F.slots_eq
  have ht : 3*(F.tops:ℝ) ≤ ∑ b, ((F.links b).turns:ℝ) := by
    exact_mod_cast F.turns_ge
  simp only [hs] at hh
  have hh' : (∑ b, ((F.links b).turns:ℝ)) + 2*((F.fanWeight:ℝ)-7*F.tops) ≤
    ((F.triangles:ℝ)+F.payments)/2+2*F.partialCount := by
    simpa only [fanWeight,triangles,payments,partialCount,Nat.cast_sum] using hh
  linarith

lemma triangles_le : F.triangles ≤ 5*F.fanWeight := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (F.links b).triangles_le)
  simpa only [triangles,fanWeight,F.weight_eq,← Finset.mul_sum] using h

lemma partial_le : 2*F.partialCount ≤ F.radialBoundary := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (F.links b).partial_le_boundary)
  have h' : 2*F.partialCount ≤ ∑ b, (F.links b).boundary := by
    simpa only [partialCount,← Finset.mul_sum] using h
  exact h'.trans F.radial_sides

lemma defect_ge {α β δ : ℝ} (ha : 0 ≤ α) :
    defectConstant α β δ * F.area ≤ F.defect α β δ := by
  have h1 : defectConstant α β δ ≤ β-7*α := min_le_left _ _
  have h2 : defectConstant α β δ ≤ α/5 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : defectConstant α β δ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have ht := F.triangles_le
  have ht' : (F.triangles:ℝ) ≤ 5*F.fanWeight := by exact_mod_cast ht
  have hq : α/5*(F.triangles:ℝ) ≤ α*F.fanWeight := by nlinarith
  have ht1 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg F.tops)
  have ht2 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg F.triangles)
  have ht3 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ F.squares+F.hexagons by positivity)
  dsimp [defect,area]
  push_cast
  dsimp [tops,triangles,squares,hexagons,fanWeight] at *
  push_cast at *
  nlinarith

/-- Full source fragment inequality, derived from the produced rank event on
the actual same arrays and the normal links/indexed side data above. -/
theorem bound {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (ha : 0 ≤ α) (h : GoodUpTo M α β δ w)
    (hs : s ≤ M) (hu : u ≤ M) (hq : q ≤ M) (hv : v ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K)
    (hc : ∀ e, (σ (F.left e)).1 = (σ (F.right e)).1) :
    defectConstant α β δ * F.area ≤ F.boundary := by
  have hcontact := W.contact_bound h hs hu hq hv σ hi hp htK hfK hqK hdK
    F.left F.right F.different hc (fun p => by
      convert F.capacity p using 1
      congr 1
      exact Finset.filter_congr_decidable _ _ _)
  simp only [Fintype.card_fin] at hcontact
  have hcontact' : (F.contacts:ℝ) ≤ ((3-β)-7*(2-α))*F.tops + (2-α)*F.fanWeight +
    (2-δ)*F.squares+(3-δ)*F.hexagons := by
    simpa only [tops,fanWeight,squares,hexagons,Nat.cast_sum] using hcontact
  have hapex := F.nominal_apex
  have hd := F.defect_ge (β := β) (δ := δ) ha
  have hj : 2*(F.partialCount:ℝ) ≤ F.radialBoundary := by exact_mod_cast F.partial_le
  have hr : (F.rawBoundary:ℝ)+2*F.contacts = (F.triangles:ℝ)+F.payments+
      4*F.squares+6*F.hexagons := by exact_mod_cast F.raw_sides
  have hb : (0:ℝ) ≤ F.rawBoundary := Nat.cast_nonneg _
  dsimp [defect] at hd
  simp only [boundary,Nat.cast_add]
  nlinarith

theorem area_le {κ C : ℝ} (hk : 0 < κ) (hC : C = 1/κ)
    (h : κ * F.area ≤ F.boundary) : (F.area:ℝ) ≤ C*F.boundary := by
  rw [hC,one_div,← div_eq_inv_mul]
  exact (le_div_iff₀ hk).mpr (by simpa [mul_comm] using h)

end FragmentData
end IncidenceTemplate.Occurrences.Shape
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LocalWeightedRank
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.IncidenceTemplate.Occurrences.Shape.Weights
attribute [local instance] Classical.propDecidable
variable {s u q v : ℕ} {T : Shape s u q} (W : T.Weights (v := v))
local instance : DecidableEq (T.Pos v) := Classical.typeDecidableEq _

/-- Only the occurrence collections retained at each positive weight level
need be small; the complete alphabet's array is not bounded by the fragment.
This is the literal layer application of source diagram:weighted-rank. -/
theorem rank_level_bound_local {M n : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w) (j : ℕ)
    (hs : Fintype.card (W.TopAt j) ≤ M) (hu : Fintype.card (W.FanAt j) ≤ M)
    (hq : Fintype.card (W.SquareAt j) ≤ M) (hv : Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ) :
    (Coincidence.rankOn (fun p => (σ p).1) (Finset.univ.filter (fun p => j < W.position p)) : ℝ) ≤
      ((3-β)-7*(2-α)) * Fintype.card (W.TopAt j) + (2-α) * Fintype.card (W.FanAt j) +
        (2-δ) * Fintype.card (W.SquareAt j) + (3-δ) * Fintype.card (W.SixAt j) := by
  rw [← W.rank_embed j σ]
  apply h.rank_bound (v := Fintype.card (W.SixAt j)) (W.atLevel j) hs hu hq hv
  · intro a b hab
    simp only [W.row_embed] at hab
    exact W.embedTrial_injective j (hi hab)
  · intro r
    rw [W.row_embed]
    exact hp _

theorem weighted_rank_bound_local {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w)
    (hs : ∀ j, Fintype.card (W.TopAt j) ≤ M) (hu : ∀ j, Fintype.card (W.FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card (W.SquareAt j) ≤ M) (hv : ∀ j, Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K) :
    ((∑ j ∈ Finset.range K, Coincidence.rankOn (fun p => (σ p).1)
      (Finset.univ.filter (fun p => j < W.position p)) : ℕ) : ℝ) ≤
      ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) + (2-α) * (∑ b, (W.fan b : ℝ)) +
        (2-δ) * (∑ e, (W.square e : ℝ)) + (3-δ) * (∑ e, (W.six e : ℝ)) := by
  push_cast
  have hh := Finset.sum_le_sum (s := Finset.range K)
    (fun j _ => W.rank_level_bound_local h j (hs j) (hu j) (hq j) (hv j) σ hi hp)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simpa only [TopAt,FanAt,SquareAt,SixAt,layer_card W.top K htK,layer_card W.fan K hfK,
    layer_card W.square K hqK,layer_card W.six K hdK] using hh

theorem contact_bound_local {M n K : ℕ} {α β δ : ℝ} {w : Entry (SymmetricAlphabet n) → Bool}
    (h : GoodUpTo M α β δ w)
    (hs : ∀ j, Fintype.card (W.TopAt j) ≤ M) (hu : ∀ j, Fintype.card (W.FanAt j) ≤ M)
    (hq : ∀ j, Fintype.card (W.SquareAt j) ≤ M) (hv : ∀ j, Fintype.card (W.SixAt j) ≤ M)
    (σ : T.Pos v → SymmetricAlphabet n) (hi : Function.Injective (T.row σ))
    (hp : BernoulliCandidates.Present T.row w σ)
    (htK : ∀ a, W.top a ≤ K) (hfK : ∀ b, W.fan b ≤ K)
    (hqK : ∀ e, W.square e ≤ K) (hdK : ∀ e, W.six e ≤ K)
    {E : Type*} [Fintype E] [DecidableEq E] (l r : E → T.Pos v)
    (hne : ∀ e, l e ≠ r e) (hc : ∀ e, (σ (l e)).1 = (σ (r e)).1)
    (hcap : ∀ p, (Finset.univ.filter (fun e => l e = p ∨ r e = p)).card ≤ W.position p) :
    (Fintype.card E : ℝ) ≤ ((3-β)-7*(2-α)) * (∑ a, (W.top a : ℝ)) +
      (2-α) * (∑ b, (W.fan b : ℝ)) + (2-δ) * (∑ e, (W.square e : ℝ)) +
      (3-δ) * (∑ e, (W.six e : ℝ)) := by
  have hh := Coincidence.contacts_le_weighted_rank (fun p => (σ p).1) W.position l r hne hc hcap K
    (W.positions_le htK hfK hqK hdK)
  exact (Nat.cast_le.mpr hh).trans (W.weighted_rank_bound_local h hs hu hq hv σ hi hp htK hfK hqK hdK)
end HyperbolicObstruction.IncidenceTemplate.Occurrences.Shape.Weights
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.DiagonalSampling
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate

def stageError (m : ℕ) : ℝ := 1 / (m+4:ℝ)
lemma stageError_pos (m : ℕ) : 0 < stageError m := by unfold stageError; positivity
lemma stageError_le_third (m : ℕ) : stageError m ≤ 1/3 := by
  unfold stageError
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) m]
lemma stageError_tendsto : Tendsto stageError atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => m+4) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => Nat.le_add_right m 4) tendsto_id
  change Tendsto (fun m : ℕ => (1:ℝ) / ((m:ℝ)+4)) atTop (𝓝 0)
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht

/-- All finitely many requested tests and the actual six-letter array at one
stage. This is selected below, not an assumption about a desired action. -/
structure SamplingStage (m : ℕ) (δ : ℝ) where
  size : ℕ
  large : m ≤ size
  master : TableModel.Entry (A := SymmetricAlphabet size) rowSupport → Bool
  six : (Fin 6 → SymmetricAlphabet size) → Bool
  nonempty : Nonempty (StarModel.Matches rowSupport master)
  six_good : ¬SixTable.BadPairs δ (stageError m) six
  tests : ∀ p : ConditionalData, ∀ k : ℕ, k ≤ m → (p.test k).Satisfies master (stageError m)

lemma exists_samplingStage (m : ℕ) {φ : ℝ} (hφ : 0 < φ) (hφ1 : φ < 1)
    (hsmall : (m+1:ℝ)*(98*φ) ≤ 1/2) : Nonempty (SamplingStage m φ) := by
  let T (j : ConditionalData × Fin (m+1)) := j.1.test j.2.val
  have hest : ∀ j, ((T j).k+1:ℝ)*(8*φ+90*φ) ≤ 1/2 := by
    intro j
    have hk : ((T j).k+1:ℝ) ≤ m+1 := by
      dsimp [T,ConditionalData.test]
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ j.2.isLt)
    have hh := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 98*φ)
    nlinarith
  have hh := eventually_exists_tables_precision T hφ.le (by linarith : 7*φ ≤ 8*φ)
    hφ.le hφ1 hest (stageError_pos m) (stageError_pos m)
    ((stageError_le_third m).trans (by norm_num : (1:ℝ)/3 ≤ 2))
  obtain ⟨n,hn,hw⟩ := (hh.and (eventually_ge_atTop m)).exists
  obtain ⟨w,d,hd,ht⟩ := hn
  have ht' (p : ConditionalData) (k : ℕ) (hk : k ≤ m) :
      (p.test k).Satisfies w (stageError m) := ht (p,⟨k,Nat.lt_succ_of_le hk⟩)
  have he : Nonempty Field := Fintype.card_pos_iff.mp (by rw [card_fields]; decide)
  let e : Field := Classical.choice he
  have hne := (ht' (singletonData e) 0 (Nat.zero_le _)).choose
  exact ⟨⟨n,hw,w,d,hne,hd,ht'⟩⟩


end IncidenceTemplate
end HyperbolicObstruction
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SamplingStage
section
namespace OAI

section
section
noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate

namespace SamplingStage
variable {δ : ℕ → ℝ} (s : ∀ m, SamplingStage m (δ m))
abbrev Alphabet (m : ℕ) := SymmetricAlphabet (s m).size
abbrev Matches (m : ℕ) := StarModel.Matches rowSupport (s m).master
instance (m : ℕ) : Nonempty ((Matches s) m) := (s m).nonempty

def label (m : ℕ) (a : (Matches s) m) : Field → (Alphabet s) m := a.val

lemma size_tendsto : Tendsto (fun m => (s m).size) atTop atTop :=
  tendsto_atTop_mono (fun m => (s m).large) tendsto_id

/-- The genuine pure combinatorial sampling sequence, obtained by diagonalizing
actual finite table realizations. The laws in its conclusion are not hypotheses. -/
theorem samplingSequence : SamplingSequence Field Admissible (Alphabet s) (Matches s) (label s) where
  singleton e := by
    have hh : ∀ m, (((FiniteLaw.uniform : FiniteLaw ((Matches s) m)).map
        (fun a => (label s) m a e)).totalVariation FiniteLaw.uniform) ≤ 2*stageError m := by
      intro m
      exact ((ConditionalTest.singleton_bound e ((s m).tests (singletonData e) 0 (Nat.zero_le _))).choose_spec)
    exact squeeze_zero (fun m => FiniteLaw.totalVariation_nonneg _ _) hh
      (by simpa using stageError_tendsto.const_mul 2)
  star I e he ha k := by
    let p : ConditionalData := ⟨(I,e),he,ha⟩
    refine ⟨stageError,stageError_tendsto,?_⟩
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨hne,κ,hb,hl⟩ := (s m).tests p k hm
    exact ⟨κ,hb,hl⟩

end SamplingStage

/-- One admissible positive parameter sequence. Later diagram restrictions may
be imposed by choosing smaller parameters before each finite selection. -/
def samplingParameter (m : ℕ) : ℝ := 1 / (1000*(m+1:ℝ))
lemma samplingParameter_pos (m : ℕ) : 0 < samplingParameter m := by unfold samplingParameter; positivity
lemma samplingParameter_lt_one (m : ℕ) : samplingParameter m < 1 := by
  unfold samplingParameter
  rw [div_lt_one (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]
lemma samplingParameter_small (m : ℕ) : (m+1:ℝ)*(98*samplingParameter m) ≤ 1/2 := by
  unfold samplingParameter
  have hp : (m+1:ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) m]
lemma samplingParameter_tendsto : Tendsto samplingParameter atTop (𝓝 0) := by
  have hh := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hf : samplingParameter = fun n : ℕ => (1/1000:ℝ) * (1 / (n+1:ℝ)) := by
    funext n
    simp only [samplingParameter,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  rw [hf]
  simpa using hh.const_mul (1/1000:ℝ)

def actualSamplingStage (m : ℕ) : SamplingStage m (samplingParameter m) :=
  Classical.choice (exists_samplingStage m (samplingParameter_pos m)
    (samplingParameter_lt_one m) (samplingParameter_small m))

/-- An unconditional table sampling producer. Asphericity and filling still
require the separate diagram event on these same tables. -/
theorem actualSamplingSequence : SamplingSequence Field Admissible
    (SamplingStage.Alphabet actualSamplingStage) (SamplingStage.Matches actualSamplingStage)
    (SamplingStage.label actualSamplingStage) := SamplingStage.samplingSequence actualSamplingStage

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end
