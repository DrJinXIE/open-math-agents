-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0246b
import OAI.Fused.B0231b

-- SOURCE OAI.Geometry.HyperbolicGroups.LiftedBasis
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v

/-- One (unoriented) elementary top triangle per actual macro edge. The finite
vertex numbering only chooses signs; it does not identify different edges. -/
abbrev MacroCell := {e : Sym2 MacroGraph.Vertex // e ∈ MacroGraph.graph.edgeSet}

def macroCell (e : MacroGraph.graph.Dart) : MacroCell := ⟨e.edge,e.edge_mem⟩
lemma macroCell_symm (e : MacroGraph.graph.Dart) : macroCell e.symm = macroCell e := by
  apply Subtype.ext
  exact e.edge_symm

def macroOrientation (e : MacroGraph.graph.Dart) : ℤ :=
  if Fintype.equivFin MacroGraph.Vertex e.fst < Fintype.equivFin MacroGraph.Vertex e.snd
    then 1 else -1

lemma macroOrientation_symm (e : MacroGraph.graph.Dart) :
    macroOrientation e.symm = -macroOrientation e := by
  have hne : Fintype.equivFin MacroGraph.Vertex e.fst ≠ Fintype.equivFin MacroGraph.Vertex e.snd :=
    fun h => e.fst_ne_snd ((Fintype.equivFin _).injective h)
  change (if Fintype.equivFin MacroGraph.Vertex e.snd < Fintype.equivFin MacroGraph.Vertex e.fst
    then (1:ℤ) else -1) = - (if Fintype.equivFin MacroGraph.Vertex e.fst <
      Fintype.equivFin MacroGraph.Vertex e.snd then 1 else -1)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]; norm_num

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool) (G : Type v)

/-- Integral chains with independent coordinates for every deck translate of
an elementary top triangle, fan triangle, square, or six-cell. No topological
realization or equation on these chains is part of the definition. -/
abbrev LiftedCellularChain := (G × ((Top n w × MacroCell) ⊕ FrozenCell n w d)) →₀ ℤ

def liftedTopBasis (g : G) (a : Top n w) (e : MacroGraph.graph.Dart) :
    LiftedCellularChain n w d G :=
  Finsupp.single (g,Sum.inl (a,macroCell e)) (macroOrientation e)

lemma liftedTopBasis_symm (g : G) (a : Top n w) (e : MacroGraph.graph.Dart) :
    liftedTopBasis n w d G g a e.symm = -liftedTopBasis n w d G g a e := by
  simp only [liftedTopBasis,macroCell_symm,macroOrientation_symm,Finsupp.single_neg]

def liftedFrozenBasis (g : G) (a : FrozenCell n w d) : LiftedCellularChain n w d G :=
  Finsupp.single (g,Sum.inr a) 1

variable [Group G] (voltage : Dart n w → G)
  (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)

def integralLiftedTarget := liftedWalkTarget n w d voltage hv hcell
  (liftedTopBasis n w d G) (liftedTopBasis_symm n w d G) (liftedFrozenBasis n w d G)

def integralLiftedFrozenTarget := liftedFrozenTarget n w d voltage hv hcell
  (liftedTopBasis n w d G) (liftedTopBasis_symm n w d G) (liftedFrozenBasis n w d G)

/-- The entire signed integral lifted cell vector vanishes, not just a scalar
augmentation. -/
theorem uniform_integral_lifted_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ (G : Type v) [Group G] (voltage : Dart n w → G)
        (hv : ∀ e, voltage (rev n w e) = (voltage e)⁻¹)
        (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => voltage (side n w d a i))).prod = 1)
        (P : WalkPicture.{u} (integralLiftedTarget n w d G voltage hv hcell)),
        P.FrozenMapped (integralLiftedFrozenTarget n w d G voltage hv hcell) → P.chain = 0 := by
  obtain ⟨M,hM,hh⟩ := uniform_actual_lifted_chain_zero.{u,v,v} ha hb hd
  refine ⟨M,hM,?_⟩
  intro n w d hgood G _ voltage hv hcell P hm
  exact hh n w d hgood G (LiftedCellularChain n w d G) voltage hv hcell
    (liftedTopBasis n w d G) (liftedTopBasis_symm n w d G) (liftedFrozenBasis n w d G) P hm

/-- The same final sampled arrays have the integral lifted-chain conclusion,
with no additional event or a posteriori choice of presentation. -/
theorem finalDiagramStage_integral_chain_zero (m : ℕ)
    (G : Type) [Group G]
    (voltage : Dart (finalDiagramStage m).size (finalDiagramStage m).master → G)
    (hv : ∀ e, voltage (rev (finalDiagramStage m).size (finalDiagramStage m).master e) = (voltage e)⁻¹)
    (hcell : ∀ a : Cell (finalDiagramStage m).size (finalDiagramStage m).master (finalDiagramStage m).six,
      (List.ofFn (fun i => voltage (side (finalDiagramStage m).size (finalDiagramStage m).master
        (finalDiagramStage m).six a i))).prod = 1)
    (P : WalkPicture.{0} (integralLiftedTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six G voltage hv hcell))
    (hm : P.FrozenMapped (integralLiftedFrozenTarget (finalDiagramStage m).size (finalDiagramStage m).master
      (finalDiagramStage m).six G voltage hv hcell)) : P.chain = 0 :=
  finalDiagramStage_lifted_chain_zero m G _ voltage hv hcell _
    (liftedTopBasis_symm _ _ _ G) _ P hm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LetterCover
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual original marked presentation supplies the deck labels, via
fixed fan routes; the larger auxiliary polygon bouquet group is not used. -/
def letterVoltage (e : Dart n w) : LetterPresentation.Group n w d :=
  PresentedGroup.mk (Relator n w d) (FreeGroup.mk (collapse n w e))

lemma letterVoltage_rev (e : Dart n w) :
    letterVoltage n w d (rev n w e) = (letterVoltage n w d e)⁻¹ := by
  simp only [letterVoltage,collapse_rev,← FreeGroup.inv_mk,map_inv]

lemma letterVoltage_word (z : List (Dart n w)) :
    (z.map (letterVoltage n w d)).prod =
      PresentedGroup.mk (Relator n w d) (FreeGroup.mk (z.flatMap (collapse n w))) := by
  induction z with
  | nil => simp only [List.map_nil,List.prod_nil,List.flatMap_nil,← FreeGroup.one_eq_mk,map_one]
  | cons e z ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,← FreeGroup.mul_mk,map_mul,← ih]
    rfl

lemma letterVoltage_cell (a : Cell n w d) :
    (List.ofFn (fun i => letterVoltage n w d (side n w d a i))).prod = 1 := by
  have heq := letterVoltage_word n w d (List.ofFn (side n w d a))
  simp only [List.map_ofFn,Function.comp_def] at heq
  rw [heq]
  obtain ⟨_, _, filling⟩ := cell_collapse_filling n w d a
  have he := WordPictures.sound filling
  apply PresentedGroup.mk_eq_one_iff.mpr
  have hm := PresentedGroup.mk_eq_one_iff.mp he
  rw [simple_presentation_normalClosure] at hm
  exact hm

lemma letterVoltage_letter (a : Alphabet n) :
    letterVoltage n w d (letterDart n w a) = LetterPresentation.letter n w d a := by
  simp only [letterVoltage,collapse_letter,LetterPresentation.letter,freeLetter_mk]

/-- A fully constructed cover target for the actual letter quotient. Its
relation equations are theorems, not assumptions of the chain conclusion. -/
def letterGroupCover := actualCellCover n w d (letterVoltage n w d)
  (letterVoltage_rev n w d) (letterVoltage_cell n w d)

def letterIntegralTarget := integralLiftedTarget n w d (LetterPresentation.Group n w d)
  (letterVoltage n w d) (letterVoltage_rev n w d) (letterVoltage_cell n w d)

def letterIntegralFrozenTarget := integralLiftedFrozenTarget n w d (LetterPresentation.Group n w d)
  (letterVoltage n w d) (letterVoltage_rev n w d) (letterVoltage_cell n w d)

/-- Uniformly in every realization of the original arrays, not a scalar
projection and not a conclusion conditional on cover equations. -/
theorem uniform_letter_integral_chain_zero {α β δ : ℝ}
    (ha : 0 < α) (hb : 7*α < β) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ)
      (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
      (d : (Fin 6 → Alphabet n) → Bool),
      Occurrences.GoodUpTo M α β δ (Sum.elim w d) →
      ∀ P : WalkPicture.{u} (letterIntegralTarget n w d),
        P.FrozenMapped (letterIntegralFrozenTarget n w d) → P.chain = 0 := by
  obtain ⟨M,hM,hh⟩ := uniform_integral_lifted_chain_zero.{u,0} ha hb hd
  refine ⟨M,hM,?_⟩
  intro n w d hgood P hm
  exact hh n w d hgood _ _ (letterVoltage_rev n w d) (letterVoltage_cell n w d) P hm

/-- For the SAME independently sampled presentation, every spherical picture
with its actual original-group lift has zero full integral cell vector.
Infinitude and identification with the topological universal cover are NOT
asserted by this combinatorial theorem. -/
theorem finalDiagramStage_letter_chain_zero (m : ℕ)
    (P : WalkPicture.{0} (letterIntegralTarget (finalDiagramStage m).size
      (finalDiagramStage m).master (finalDiagramStage m).six))
    (hm : P.FrozenMapped (letterIntegralFrozenTarget (finalDiagramStage m).size
      (finalDiagramStage m).master (finalDiagramStage m).six)) : P.chain = 0 :=
  finalDiagramStage_integral_chain_zero m _ _
    (letterVoltage_rev _ _ _) (letterVoltage_cell _ _ _) P hm

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ElementaryCone
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable

lemma macroCell_representative (c : MacroCell) :
    ∃ e : MacroGraph.graph.Dart, macroCell e = c ∧ macroOrientation e = 1 := by
  have h : ∃ e : MacroGraph.graph.Dart, macroCell e = c := by
    rcases c with ⟨c,hc⟩
    induction c using Sym2.inductionOn with
    | hf a b => exact ⟨⟨(a,b),hc⟩,rfl⟩
  obtain ⟨e,he⟩ := h
  by_cases ho : macroOrientation e = 1
  · exact ⟨e,he,ho⟩
  · refine ⟨e.symm,(macroCell_symm e).trans he,?_⟩
    rw [macroOrientation_symm]
    have hn : macroOrientation e = -1 := by
      have hh : macroOrientation e = 1 ∨ macroOrientation e = -1 := by
        unfold macroOrientation
        split_ifs <;> simp
      exact hh.resolve_left ho
    rw [hn]; norm_num

/-- A canonical positive orientation, with exactly ONE elementary triangle
per unoriented macro edge. No redundant simple-cycle disks are introduced. -/
def macroCellDart (c : MacroCell) : MacroGraph.graph.Dart := (macroCell_representative c).choose
lemma macroCellDart_cell (c : MacroCell) : macroCell (macroCellDart c) = c :=
  (macroCell_representative c).choose_spec.1
lemma macroCellDart_orientation (c : MacroCell) : macroOrientation (macroCellDart c) = 1 :=
  (macroCell_representative c).choose_spec.2

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual pre-compression finite incidence data:
old fan apices, separate top apices, every labelled radial edge, and elementary
triangles. This data is not claimed to be a constructed topological CW space. -/
abbrev ElementaryVertex := Vertex n w ⊕ Top n w
abbrev ElementaryEdge := Edge n w ⊕ (Top n w × MacroGraph.Vertex)
abbrev ElementaryDart := ElementaryEdge n w × Bool
abbrev ElementaryCell := (Top n w × MacroCell) ⊕ FrozenCell n w d

def elementaryOld (e : Dart n w) : ElementaryDart n w := (.inl e.1,e.2)
def elementaryRev (e : ElementaryDart n w) : ElementaryDart n w := (e.1,!e.2)
def elementaryStart : ElementaryDart n w → ElementaryVertex n w
  | (.inl e,b) => .inl (start n w (e,b))
  | (.inr a,true) => .inr a.1
  | (.inr a,false) => .inl (macroVertex n w a.1 a.2)

lemma elementaryRev_rev (e : ElementaryDart n w) :
    elementaryRev n w (elementaryRev n w e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

lemma elementaryOld_rev (e : Dart n w) :
    elementaryOld n w (rev n w e) = elementaryRev n w (elementaryOld n w e) := rfl

/-- The three literal sides of a top cone triangle, including its two new
radial edges; arbitrary repeated OLD endpoints remain allowed. -/
def elementaryTriangle (a : Top n w) (e : MacroGraph.graph.Dart) : Fin 3 → ElementaryDart n w :=
  ![(.inr (a,e.fst),true), elementaryOld n w (macroStep n w a e.adj), (.inr (a,e.snd),false)]

lemma elementaryTriangle_closed (a : Top n w) (e : MacroGraph.graph.Dart) (i : Fin 3) :
    elementaryStart n w (elementaryTriangle n w a e (finRotate 3 i)) =
      elementaryStart n w (elementaryRev n w (elementaryTriangle n w a e i)) := by
  fin_cases i
  · change Sum.inl (start n w (macroStep n w a e.adj)) = Sum.inl (macroVertex n w a e.fst)
    exact congrArg Sum.inl (macroStep_start n w a e.adj)
  · change Sum.inl (macroVertex n w a e.snd) = Sum.inl (start n w (rev n w (macroStep n w a e.adj)))
    exact congrArg Sum.inl (macroStep_end n w a e.adj).symm
  · rfl

def elementarySize : ElementaryCell n w d → ℕ
  | .inl _ => 3
  | .inr a => (frozenBoundary n w d).size a

def elementarySide : (a : ElementaryCell n w d) → Fin (elementarySize n w d a) → ElementaryDart n w
  | .inl a => elementaryTriangle n w a.1 (macroCellDart a.2)
  | .inr a => fun i => elementaryOld n w ((frozenBoundary n w d).label a i)

/-- Full boundary certificate for the actual elementary two-cells. -/
def elementaryBoundary : PolygonTarget.Boundary (ElementaryCell n w d) (ElementaryDart n w)
    (ElementaryVertex n w) where
  size := elementarySize n w d
  positive := by rintro (a|a); exact Nat.zero_lt_succ _; exact (frozenBoundary n w d).positive a
  label := elementarySide n w d
  start := elementaryStart n w
  rev := elementaryRev n w
  inv := elementaryRev_rev n w
  closed := by
    rintro (a|a) i
    · exact elementaryTriangle_closed n w a.1 (macroCellDart a.2) i
    · exact congrArg Sum.inl ((frozenBoundary n w d).closed a i)

/-- The elementary cells have the SAME independent lift indices as the
integral chain endpoint, not the redundant auxiliary polygon-cell indices. -/
lemma elementaryCell_eq_chain_index :
    ElementaryCell n w d = ((Top n w × MacroCell) ⊕ FrozenCell n w d) := rfl

variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

/-- Extension to the actual top radial edges. Deck coordinates of a top lift
are measured at its apex, so all of its elementary triangles have the same
apex coordinate used by `LiftedCellularChain`. -/
def elementaryVoltage : ElementaryDart n w → G
  | (.inl e,b) => v (e,b)
  | (.inr a,true) => macroPotential n w v a.1 a.2
  | (.inr a,false) => (macroPotential n w v a.1 a.2)⁻¹

include hv in
lemma elementaryVoltage_rev (e : ElementaryDart n w) :
    elementaryVoltage n w v (elementaryRev n w e) = (elementaryVoltage n w v e)⁻¹ := by
  rcases e with ⟨e|a,b⟩
  · exact hv (e,b)
  · cases b <;> simp [elementaryVoltage,elementaryRev]

include hv hcell in
lemma elementaryVoltage_triangle (a : Top n w) (e : MacroGraph.graph.Dart) :
    (List.ofFn (fun i => elementaryVoltage n w v (elementaryTriangle n w a e i))).prod = 1 := by
  have he := macroPotential_edge n w d v hv hcell a e.adj
  simp only [elementaryTriangle,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    List.prod_cons,List.prod_nil,elementaryOld,elementaryVoltage,mul_one]
  rw [← mul_assoc,he,mul_inv_cancel]

include hv hcell in
lemma elementaryVoltage_cell (a : ElementaryCell n w d) :
    (List.ofFn (fun i => elementaryVoltage n w v (elementarySide n w d a i))).prod = 1 := by
  rcases a with a|a
  · exact elementaryVoltage_triangle n w d v hv hcell a.1 (macroCellDart a.2)
  · exact hcell (frozenCell n w d a)

/-- Unconditional original-group values on the actual pre-compression cells. -/
lemma elementaryLetterVoltage_cell (a : ElementaryCell n w d) :
    (List.ofFn (fun i => elementaryVoltage n w (letterVoltage n w d)
      (elementarySide n w d a i))).prod = 1 :=
  elementaryVoltage_cell n w d (letterVoltage n w d)
    (letterVoltage_rev n w d) (letterVoltage_cell n w d) a

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ElementaryCover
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

/-- Deck offset from the specified basepoint of each literal elementary cell.
For a triangle, that basepoint is its top apex; for a frozen cell it is the
initial vertex of the fixed boundary indexing. -/
def elementaryOffset (a : ElementaryCell n w d) (i : Fin (elementarySize n w d a)) : G :=
  ((List.ofFn (fun j => elementaryVoltage n w v (elementarySide n w d a j))).take i.val).prod

include hv hcell in
lemma elementaryOffset_next (a : ElementaryCell n w d) (i : Fin (elementarySize n w d a)) :
    elementaryOffset n w d v a (finRotate _ i) =
      elementaryOffset n w d v a i * elementaryVoltage n w v (elementarySide n w d a i) :=
  group_prefix_rotate _ (elementaryVoltage_cell n w d v hv hcell a) i

/-- Apex coordinate of a triangle lift is exactly its independent chain index. -/
lemma elementaryOffset_triangle_zero (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (0 : Fin 3) = 1 := rfl

lemma elementaryOffset_triangle_one (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (1 : Fin 3) =
      macroPotential n w v a (macroCellDart c).fst := by
  change ((List.ofFn (fun j : Fin 3 => elementaryVoltage n w v
    (elementaryTriangle n w a (macroCellDart c) j))).take 1).prod = _
  simp [elementaryTriangle,List.ofFn_succ,elementaryVoltage]

include hv hcell in
lemma elementaryOffset_triangle_two (a : Top n w) (c : MacroCell) :
    elementaryOffset n w d v (.inl (a,c)) (2 : Fin 3) =
      macroPotential n w v a (macroCellDart c).snd := by
  have he := macroPotential_edge n w d v hv hcell a (macroCellDart c).adj
  change ((List.ofFn (fun j : Fin 3 => elementaryVoltage n w v
    (elementaryTriangle n w a (macroCellDart c) j))).take 2).prod = _
  simpa [elementaryTriangle,List.ofFn_succ,elementaryVoltage,elementaryOld] using he

/-- Literal elementary boundary incidence in the voltage cover, at every deck
translate, including the wraparound side. No covering-space or CW-realization
assertion is made by this finite incidence construction. -/
def elementaryLiftedBoundary : PolygonTarget.Boundary
    (G × ElementaryCell n w d) (G × ElementaryDart n w) (G × ElementaryVertex n w) where
  size a := elementarySize n w d a.2
  positive a := (elementaryBoundary n w d).positive a.2
  label a i := (a.1 * elementaryOffset n w d v a.2 i, elementarySide n w d a.2 i)
  start e := (e.1, elementaryStart n w e.2)
  rev e := (e.1 * elementaryVoltage n w v e.2, elementaryRev n w e.2)
  inv e := by
    apply Prod.ext
    · simp only [elementaryVoltage_rev n w v hv,mul_inv_cancel_right]
    · exact elementaryRev_rev n w e.2
  closed a i := by
    apply Prod.ext
    · exact (congrArg (a.1 * ·) (elementaryOffset_next n w d v hv hcell a.2 i)).trans
        (mul_assoc _ _ _).symm
    · exact (elementaryBoundary n w d).closed a.2 i

/-- The actual original quotient supplies every triangle and frozen-cell lift;
no relator equations or nonvacuity properties are added as hypotheses. -/
def elementaryLetterLiftedBoundary :=
  elementaryLiftedBoundary n w d (letterVoltage n w d)
    (letterVoltage_rev n w d) (letterVoltage_cell n w d)

end HyperbolicObstruction.ConeSkeleton
end
end

section

end
end

end OAI
end
