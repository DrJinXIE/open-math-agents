-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0027
import OAI.Fused.B0029
import OAI.Fused.B0030

-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronDeck
section
namespace OAI

/-! The literal voltage cover has a free transitive deck action. This supplies
an actual quotient covering to Mathlib's monodromy theorems. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def coordinate (e : v.TotalSpace) : G := e.snd

lemma totalSpace_ext {e f : v.TotalSpace} (h₁ : e.proj = f.proj)
    (h₂ : v.coordinate e = v.coordinate f) : e = f := by
  cases e with | mk a g =>
  cases f with | mk b h =>
  dsimp at h₁
  subst b
  congr

instance deckAction : MulAction G v.TotalSpace where
  smul g e := ⟨e.proj,g * v.coordinate e⟩
  one_smul e := v.totalSpace_ext rfl (one_mul (v.coordinate e))
  mul_smul g h e := v.totalSpace_ext rfl (mul_assoc g h (v.coordinate e))

@[simp] lemma deck_proj (g : G) (e : v.TotalSpace) : v.proj (g • e) = v.proj e := rfl
@[simp] lemma deck_coordinate (g : G) (e : v.TotalSpace) :
    v.coordinate (g • e) = g * v.coordinate e := rfl

lemma chart_deck (i : V) (g : G) (e : v.TotalSpace) :
    v.core.localTriv i (g • e) = ((v.core.localTriv i e).1,g * (v.core.localTriv i e).2) := by
  change (e.proj,(g * v.coordinate e) * v.value _ i) =
    (e.proj,g * (v.coordinate e * v.value _ i))
  rw [mul_assoc]
  rfl

instance deckContinuous : ContinuousConstSMul G v.TotalSpace where
  continuous_const_smul g := by
    apply continuous_iff_continuousAt.mpr
    intro e
    let i := v.core.indexAt e.proj
    let t := v.core.localTriv i
    have he : e.proj ∈ t.baseSet := v.core.mem_baseSet_at e.proj
    apply t.continuousAt_of_comp_left
    · exact v.core.continuous_proj.continuousAt
    · exact he
    · have ht : ContinuousAt t e := t.continuousAt (t.mem_source.mpr he)
      have hg : Continuous (fun a : G => g * a) := continuous_of_discreteTopology
      have hc := ht.fst.prodMk (hg.continuousAt.comp ht.snd)
      convert hc using 1
      funext z
      exact v.chart_deck i g z

lemma same_fiber_iff_orbit (e f : v.TotalSpace) :
    v.proj e = v.proj f ↔ e ∈ MulAction.orbit G f := by
  constructor
  · intro he
    refine ⟨v.coordinate e * (v.coordinate f)⁻¹,?_⟩
    apply v.totalSpace_ext
    · exact he.symm
    · rw [deck_coordinate,mul_assoc,inv_mul_cancel,mul_one]
  · rintro ⟨g,rfl⟩
    rfl

lemma disjoint_deck_neighborhood (e : v.TotalSpace) :
    ∃ U ∈ 𝓝 e, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  let t := v.core.localTriv (v.core.indexAt e.proj)
  have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
  let U : Set v.TotalSpace := t.source ∩ (fun z => (t z).2) ⁻¹' {(t e).2}
  have hopen : IsOpen U := t.continuousOn.snd.isOpen_inter_preimage t.open_source (isOpen_discrete _)
  refine ⟨U,hopen.mem_nhds ⟨he,rfl⟩,?_⟩
  intro g hg
  obtain ⟨z,⟨y,hy,rfl⟩,hz⟩ := hg
  have hy' : (t y).2 = (t e).2 := hy.2
  have hz' : (t (g • y)).2 = (t e).2 := hz.2
  rw [chart_deck] at hz'
  change g * (t y).2 = (t e).2 at hz'
  rw [hy'] at hz'
  exact mul_right_cancel (hz'.trans (one_mul _).symm)

lemma isQuotientCoveringMap : IsQuotientCoveringMap v.proj G where
  toIsQuotientMap := v.isCoveringMap.isQuotientMap v.proj_surjective
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := v.same_fiber_iff_orbit _ _
  disjoint := v.disjoint_deck_neighborhood

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronPaths
section
namespace OAI

/-! Canonical straight paths and the actual contractible open vertex stars.
There are no combinatorial-to-topological equivalences assumed here. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

lemma wideStar_vertex (v : V) : wideStar K (vertex K v) = {y | 0 < y v} := by
  ext y
  simp only [wideStar,vertex,mem_ofPred_eq,Pi.single_apply]
  constructor
  · intro h; simpa using h v (by simp)
  · intro h i hi
    by_cases hv : i = v
    · subst i; exact h
    · simp [hv] at hi

lemma openStar_ambient_starConvex (v : V) :
    StarConvex ℝ (vertex K v).val (carrierSet K ∩ {y | 0 < y v}) := by
  simpa only [wideStar_vertex] using wideStar_starConvex K (vertex K v)

omit [DecidableEq V] in
lemma vertex_mem_openStar (v : V) : vertex K v ∈ openStar K v := by
  simp [openStar,vertex]

def openStarHomeomorph (v : V) :
    openStar K v ≃ₜ ((carrierSet K ∩ {y : V → ℝ | 0 < y v}) : Set (V → ℝ)) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

instance openStar_contractible (v : V) : ContractibleSpace (openStar K v) := by
  have : ContractibleSpace ((carrierSet K ∩ {y : V → ℝ | 0 < y v}) : Set (V → ℝ)) :=
    (openStar_ambient_starConvex K v).contractibleSpace
      ⟨(vertex K v).val,(vertex K v).property,vertex_mem_openStar K v⟩
  exact (openStarHomeomorph K v).contractibleSpace

/-- The affine path when its entire segment lies in the actual carrier. -/
def straight (x y : Carrier K) (h : segment ℝ x.val y.val ⊆ carrierSet K) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t,h (Path.range_segment x.val y.val ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

omit [DecidableEq V] in
@[simp] lemma straight_val (x y : Carrier K) (h) (t) :
    (straight K x y h t).val = AffineMap.lineMap x.val y.val (t : ℝ) := rfl

omit [DecidableEq V] in
lemma straight_in_face {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) :
    segment ℝ x.val y.val ⊆ carrierSet K :=
  ((simplex_convex s).segment_subset hx hy).trans (simplex_subset_carrier K hs)

def facePath {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) : Path x y :=
  straight K x y (straight_in_face K hs x y hx hy)

def edgePath {a b : V} (h : {a,b} ∈ K.faces) : Path (vertex K a) (vertex K b) :=
  facePath K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))

/-- The radial path from a star-center to a point in its open star. -/
def starPath (v : V) (x : Carrier K) (hx : x ∈ openStar K v) : Path (vertex K v) x :=
  straight K _ _ (((openStar_ambient_starConvex K v).segment_subset ⟨x.property,hx⟩).trans inter_subset_left)

lemma starPath_mem (v : V) (x : Carrier K) (hx : x ∈ openStar K v) (t) :
    starPath K v x hx t ∈ openStar K v :=
  ((openStar_ambient_starConvex K v).segment_subset ⟨x.property,hx⟩
    (Path.range_segment (vertex K v).val x.val ▸ mem_range_self t)).2

lemma homotopic_in_star (v : V) {x y : Carrier K} (p q : Path x y)
    (hp : ∀ t, p t ∈ openStar K v) (hq : ∀ t, q t ∈ openStar K v) : p.Homotopic q :=
  PathInSet.homotopic (openStar K v) p q hp hq

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronEdgePaths
section
namespace OAI

/-! Edge paths generate the actual path homotopy groupoid of a finite
barycentric realization. The proof uses the literal open stars, not an
unproved simplicial-approximation principle. -/
noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

abbrev inFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}

def inFaceHomeomorph {s : Finset V} (hs : s ∈ K.faces) : inFace K s ≃ₜ simplex s where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,simplex_subset_carrier K hs x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [DecidableEq V] in
lemma inFace_contractible {s : Finset V} (hs : s ∈ K.faces) : ContractibleSpace (inFace K s) := by
  obtain ⟨i,hi⟩ := (K.isRelLowerSet_faces hs).1
  have : Nonempty (simplex s) := ⟨⟨(vertex K i).val,vertex_mem_simplex K hi⟩⟩
  have : ContractibleSpace (simplex s) := (simplex_convex s).contractibleSpace ⟨(vertex K i).val,vertex_mem_simplex K hi⟩
  exact (inFaceHomeomorph K hs).contractibleSpace

omit [DecidableEq V] in
lemma homotopic_in_face {s : Finset V} (hs : s ∈ K.faces) {x y : Carrier K}
    (p q : Path x y) (hp : ∀ t, p t ∈ inFace K s) (hq : ∀ t, q t ∈ inFace K s) : p.Homotopic q := by
  have := inFace_contractible K hs
  exact PathInSet.homotopic (inFace K s) p q hp hq

omit [DecidableEq V] in
lemma straight_mem_face {s : Finset V} {x y : Carrier K} (h)
    (hx : x ∈ inFace K s) (hy : y ∈ inFace K s) (t) : straight K x y h t ∈ inFace K s :=
  (simplex_convex s).segment_subset hx hy
    (Path.range_segment x.val y.val ▸ mem_range_self t)

lemma positive_mem_face {s : Finset V} (x : Carrier K)
    (hx : x ∈ inFace K s) {a : V} (ha : x ∈ openStar K a) : a ∈ s := by
  by_contra hn
  have hp : 0 < x.val a := ha
  rw [hx.2.2 a hn] at hp
  exact lt_irrefl _ hp

lemma commonStar_edge (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) : {a,b} ∈ K.faces := by
  apply face_of_positive K x (by simp)
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> assumption

lemma radial_bridge (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) :
    ((starPath K a x ha).trans (starPath K b x hb).symm).Homotopic
      (edgePath K (commonStar_edge K x ha hb)) := by
  obtain ⟨s,hs,hxs⟩ := x.property.2.2
  have hx : x ∈ inFace K s := ⟨x.property.1,x.property.2.1,hxs⟩
  have hsa := vertex_mem_simplex K (positive_mem_face K x hx ha)
  have hsb := vertex_mem_simplex K (positive_mem_face K x hx hb)
  apply homotopic_in_face K hs
  · intro t
    have ht := mem_range_self (f := (starPath K a x ha).trans (starPath K b x hb).symm) t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u,heq⟩|⟨u,heq⟩
    · rw [←heq]; exact straight_mem_face K _ hsa hx u
    · rw [←heq]
      change starPath K b x hb (unitInterval.symm u) ∈ inFace K s
      exact straight_mem_face K _ hsb hx _
  · intro t
    unfold edgePath facePath
    exact straight_mem_face K _ hsa hsb t

/-- A genuine finite vertex edge path. -/
inductive EdgeChain : V → V → Type _
  | nil (a) : EdgeChain a a
  | cons {a b c} (edge : {a,b} ∈ K.faces) (tail : EdgeChain b c) : EdgeChain a c

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeCoordinates
section
namespace OAI

/-! Literal equality tests for barycentric edges. These prevent arbitrary
choices of edge homotopies from being silently identified at intersections. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

lemma vertex_injective : Function.Injective (vertex K) := by
  intro a b hab
  by_contra hn
  have hh := congrArg (fun x : Carrier K => x.val a) hab
  simp [vertex,hn] at hh

lemma edgePath_coordinate {a b : V} (h : {a,b} ∈ K.faces) (s : I) (j : V) :
    (edgePath K h s).val j = (if j = a then 1-(s:ℝ) else 0) + (if j = b then (s:ℝ) else 0) := by
  change (AffineMap.lineMap (vertex K a).val (vertex K b).val (s:ℝ)) j = _
  simp [AffineMap.lineMap_apply_module,vertex,Pi.single_apply]

lemma edgePath_eq_vertex_cases {a b c : V} (h : {a,b} ∈ K.faces) (hab : a ≠ b)
    (s : I) (he : edgePath K h s = vertex K c) :
    (s = 0 ∧ a = c) ∨ (s = 1 ∧ b = c) := by
  have hc : c = a ∨ c = b := by
    by_contra hn
    push Not at hn
    have hh := congrArg (fun x : Carrier K => x.val c) he
    change (edgePath K h s).val c = (vertex K c).val c at hh
    rw [edgePath_coordinate] at hh
    simp [vertex,hn.1,hn.2] at hh
  rcases hc with hc|hc
  all_goals subst c
  · left
    refine ⟨Subtype.ext ?_,rfl⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    change (edgePath K h s).val b = (vertex K _).val b at hh
    rw [edgePath_coordinate] at hh
    simpa [vertex,Pi.single_apply,hab,Ne.symm hab] using hh
  · right
    refine ⟨Subtype.ext ?_,rfl⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    change (edgePath K h s).val b = (vertex K _).val b at hh
    rw [edgePath_coordinate] at hh
    simpa [vertex,Pi.single_apply,hab,Ne.symm hab] using hh

lemma edgePath_eq_edge_interior {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (hab : a ≠ b) (hcd : c ≠ d) (s t : I) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (he : edgePath K h s = edgePath K h' t) :
    (a = c ∧ b = d ∧ s = t) ∨ (a = d ∧ b = c ∧ s = unitInterval.symm t) := by
  have hspos : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (fun hz => hs0 (Subtype.ext hz.symm))
  have hslt : (s:ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun hz => hs1 (Subtype.ext hz))
  have ha : a = c ∨ a = d := by
    by_contra hn
    push Not at hn
    have hh := congrArg (fun x : Carrier K => x.val a) he
    simp [edgePath_coordinate,hn.1,hn.2,hab] at hh
    linarith
  have hb : b = c ∨ b = d := by
    by_contra hn
    push Not at hn
    have hh := congrArg (fun x : Carrier K => x.val b) he
    simp [edgePath_coordinate,hn.1,hn.2,Ne.symm hab] at hh
    exact hs0 hh
  rcases ha with rfl|rfl <;> rcases hb with hb|hb
  · exact (hab hb.symm).elim
  · subst d
    left
    refine ⟨rfl,rfl,Subtype.ext ?_⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    simpa [edgePath_coordinate,Ne.symm hab] using hh
  · subst c
    right
    refine ⟨rfl,rfl,Subtype.ext ?_⟩
    have hh := congrArg (fun x : Carrier K => x.val b) he
    simpa [edgePath_coordinate,Ne.symm hab] using hh
  · exact (hab hb.symm).elim

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.EdgeChain
section
namespace OAI

noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

namespace EdgeChain
variable {K}
def append {a b c : V} : EdgeChain K a b → EdgeChain K b c → EdgeChain K a c
  | .nil _, q => q
  | .cons h p, q => .cons h (append p q)

def path {a b : V} : EdgeChain K a b → Path (vertex K a) (vertex K b)
  | .nil _ => .refl _
  | .cons h p => (edgePath K h).trans p.path

abbrev pathClass {a b : V} (p : EdgeChain K a b) :
    Path.Homotopic.Quotient (vertex K a) (vertex K b) := .mk p.path

@[simp] lemma pathClass_nil (a : V) : pathClass (.nil a : EdgeChain K a a) = .refl _ := rfl
@[simp] lemma pathClass_cons {a b c : V} (h : {a,b} ∈ K.faces) (p : EdgeChain K b c) :
    pathClass (.cons h p) = (Path.Homotopic.Quotient.mk (edgePath K h)).trans p.pathClass := rfl

@[simp] lemma pathClass_append {a b c : V} (p : EdgeChain K a b) (q : EdgeChain K b c) :
    (p.append q).pathClass = p.pathClass.trans q.pathClass := by
  induction p with
  | nil _ => simp [append]
  | cons h p ih => simp only [append,pathClass_cons,ih,Path.Homotopic.Quotient.trans_assoc]
end EdgeChain

/-- Normal form with one radial segment at each endpoint. -/
def EdgeTame {x y : Carrier K} (p : Path.Homotopic.Quotient x y) : Prop :=
  ∃ (a b : V) (ha : x ∈ openStar K a) (hb : y ∈ openStar K b) (c : EdgeChain K a b),
    p = (Path.Homotopic.Quotient.mk (starPath K a x ha)).symm.trans
      (c.pathClass.trans (Path.Homotopic.Quotient.mk (starPath K b y hb)))

lemma edgeTame_of_star {x y : Carrier K} (v : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K v) : EdgeTame K (.mk p) := by
  have hx : x ∈ openStar K v := p.source ▸ hp 0
  have hy : y ∈ openStar K v := p.target ▸ hp 1
  refine ⟨v,v,hx,hy,.nil v,?_⟩
  simp only [EdgeChain.pathClass_nil,Path.Homotopic.Quotient.refl_trans,
    ←Path.Homotopic.Quotient.mk_symm,←Path.Homotopic.Quotient.mk_trans]
  apply Path.Homotopic.Quotient.eq.mpr
  apply homotopic_in_star K v p _ hp
  intro t
  have ht := mem_range_self (f := (starPath K v x hx).symm.trans (starPath K v y hy)) t
  rw [Path.trans_range] at ht
  rcases ht with ⟨u,heq⟩|⟨u,heq⟩
  · rw [←heq]; exact starPath_mem K v x hx (unitInterval.symm u)
  · rw [←heq]; exact starPath_mem K v y hy u

lemma edgeTame_refl (x : Carrier K) : EdgeTame K (.refl x) := by
  obtain ⟨v,hv⟩ := exists_positive K x
  exact edgeTame_of_star K v (.refl x) (fun _ => hv)

lemma edgeTame_trans {x y z : Carrier K} {p : Path.Homotopic.Quotient x y}
    {q : Path.Homotopic.Quotient y z} (hp : EdgeTame K p) (hq : EdgeTame K q) :
    EdgeTame K (p.trans q) := by
  obtain ⟨a,b,ha,hb,c,rfl⟩ := hp
  obtain ⟨d,e,hd,he,f,rfl⟩ := hq
  refine ⟨a,e,ha,he,c.append (.cons (commonStar_edge K y hb hd) f),?_⟩
  have hbridge := Path.Homotopic.Quotient.eq.mpr (radial_bridge K y hb hd)
  change (Path.Homotopic.Quotient.mk (starPath K b y hb)).trans
    (Path.Homotopic.Quotient.mk (starPath K d y hd)).symm = _ at hbridge
  simp only [EdgeChain.pathClass_append,EdgeChain.pathClass_cons,
    Path.Homotopic.Quotient.trans_assoc]
  rw [←hbridge]
  simp only [Path.Homotopic.Quotient.trans_assoc]

theorem all_paths_edgeTame {x y : Carrier K} (p : Path x y) : EdgeTame K (.mk p) :=
  PathLocalToGlobal.of_open_cover (fun _ _ => EdgeTame K) (openStar K)
    (openStar_isOpen K) (exists_positive K) (edgeTame_refl K)
    (fun hp hq => edgeTame_trans K hp hq)
    (fun index {_ _} path hypothesis => edgeTame_of_star K index path hypothesis) p

lemma vertex_in_openStar {a b : V} (h : vertex K a ∈ openStar K b) : a = b := by
  by_contra hn
  have he : b ≠ a := Ne.symm hn
  change 0 < (vertex K a).val b at h
  simp [vertex,he] at h

@[simp] lemma starPath_self (a : V) (h : vertex K a ∈ openStar K a) :
    starPath K a (vertex K a) h = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

/-- Every actual continuous path between vertices has a finite edge-chain
representative, with the same endpoints and in its actual homotopy class. -/
theorem edgePath_representative {a b : V} (p : Path (vertex K a) (vertex K b)) :
    ∃ c : EdgeChain K a b, p.Homotopic c.path := by
  obtain ⟨x,y,hx,hy,c,hc⟩ := all_paths_edgeTame K p
  have ha := vertex_in_openStar K hx
  have hb := vertex_in_openStar K hy
  subst x; subst y
  refine ⟨c,Path.Homotopic.Quotient.eq.mp ?_⟩
  have hr : (Path.Homotopic.Quotient.refl (vertex K a)).symm = .refl _ := rfl
  simpa only [starPath_self, Path.Homotopic.Quotient.mk_refl, hr,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] using hc

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronMonodromy
section
namespace OAI

/-! Actual path-homotopy invariance of edge voltages, obtained from the
constructed covering and its literal charts. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def inChart (a : V) (x : Carrier K) (g : G) : v.TotalSpace :=
  (v.core.localTriv a).toOpenPartialHomeomorph.symm (x,g)

@[simp] lemma inChart_proj (a : V) (x : Carrier K) (g : G) :
    v.proj (v.inChart a x g) = x := rfl

@[simp] lemma inChart_coordinate (a : V) (x : Carrier K) (g : G) :
    v.coordinate (v.inChart a x g) = g * v.value a (v.core.indexAt x) := rfl

def chartFiber (a : V) (x : Carrier K) (g : G) : v.proj ⁻¹' {x} :=
  ⟨v.inChart a x g,rfl⟩

def vertexFiber (a : V) (g : G) : v.proj ⁻¹' {vertex K a} :=
  ⟨⟨vertex K a,g⟩,rfl⟩

lemma indexAt_vertex (a : V) : v.core.indexAt (vertex K a) = a :=
  (vertex_in_openStar K (v.core.mem_baseSet_at (vertex K a))).symm

@[simp] lemma chartFiber_vertex (a : V) (g : G) :
    v.chartFiber a (vertex K a) g = v.vertexFiber a g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  · change g * v.value a (v.core.indexAt (vertex K a)) = g
    rw [indexAt_vertex,v.self,mul_one]

lemma chartFiber_change (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) (g : G) :
    v.chartFiber b x (g * v.value a b) = v.chartFiber a x g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  change (g * v.value a b) * v.value b (v.core.indexAt x) = g * v.value a (v.core.indexAt x)
  rw [mul_assoc,v.triangle a b _ (triangle_of_positive K x ha hb (v.core.mem_baseSet_at x))]

def liftInChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    Path (v.inChart a x g) (v.inChart a y g) where
  toFun t := v.inChart a (p t) g
  continuous_toFun := (v.core.localTriv a).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (p.continuous.prodMk continuous_const) (fun t => (v.core.localTriv a).mem_target.mpr (hp t))
  source' := by rw [p.source]
  target' := by rw [p.target]

lemma monodromy_inChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk p) (v.chartFiber a x g) = v.chartFiber a y g := by
  apply v.isCoveringMap.monodromy_eq_of_map_eq (.mk (v.liftInChart a p hp g))
  rfl

lemma monodromy_starPath (a : V) (x : Carrier K) (hx : x ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk (starPath K a x hx)) (v.vertexFiber a g) =
      v.chartFiber a x g := by
  simpa only [chartFiber_vertex] using v.monodromy_inChart a (starPath K a x hx)
    (starPath_mem K a x hx) g

lemma monodromy_symm {x y : Carrier K} (p : Path.Homotopic.Quotient x y)
    (e : v.proj ⁻¹' {x}) :
    v.isCoveringMap.monodromy p.symm (v.isCoveringMap.monodromy p e) = e := by
  rw [←v.isCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,
    v.isCoveringMap.monodromy_refl]
  rfl

/-- The midpoint lies in both endpoint stars, even for a collapsed edge. -/
def edgeMid {a b : V} (h : {a,b} ∈ K.faces) : Carrier K :=
  edgePath K h ⟨1/2,by norm_num,by norm_num⟩

lemma edgeMid_left {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K a := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) a
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have ha : (vertex K a).val a = 1 := by simp [vertex]
  rw [ha]
  have hb := (vertex K b).property.1 a
  linarith

lemma edgeMid_right {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K b := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) b
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hb : (vertex K b).val b = 1 := by simp [vertex]
  rw [hb]
  have ha := (vertex K a).property.1 b
  linarith

lemma monodromy_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    v.isCoveringMap.monodromy (.mk (edgePath K h)) (v.vertexFiber a g) =
      v.vertexFiber b (g * v.value a b) := by
  let x : Carrier K := edgeMid h
  have ha : x ∈ openStar K a := edgeMid_left h
  have hb : x ∈ openStar K b := edgeMid_right h
  have hh := Path.Homotopic.Quotient.eq.mpr (radial_bridge K x ha hb)
  rw [←hh,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    v.isCoveringMap.monodromy_trans_apply,v.monodromy_starPath]
  rw [←v.chartFiber_change x ha hb g]
  rw [←v.monodromy_starPath b x hb (g * v.value a b),v.monodromy_symm]

namespace EdgeChain
variable {v} {a b : V}
def eval (v : Voltage K G) {a b : V} (p : FinitePolyhedron.EdgeChain K a b) : G := by
  induction p with
  | nil _ => exact 1
  | @cons a b c h q ih => exact v.value a b * ih

omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_nil (a : V) : eval v (.nil a) = 1 := rfl
omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_cons {a b c : V} (h : {a,b} ∈ K.faces) (q : FinitePolyhedron.EdgeChain K b c) :
    eval v (.cons h q) = v.value a b * eval v q := rfl

lemma monodromy (q : FinitePolyhedron.EdgeChain K a b) (g : G) :
    v.isCoveringMap.monodromy q.pathClass (v.vertexFiber a g) =
      v.vertexFiber b (g * eval v q) := by
  induction q generalizing g with
  | nil a => simp [FinitePolyhedron.EdgeChain.pathClass_nil,v.isCoveringMap.monodromy_refl]
  | cons h q ih =>
    rw [FinitePolyhedron.EdgeChain.pathClass_cons,v.isCoveringMap.monodromy_trans_apply,
      v.monodromy_edge,ih,eval_cons,mul_assoc]
end EdgeChain

/-- Every literal triangular cocycle is invariant under actual continuous
relative-endpoint path homotopies, not just formal triangle moves. -/
theorem eval_eq_of_homotopic {a b : V} (p q : FinitePolyhedron.EdgeChain K a b)
    (h : p.path.Homotopic q.path) : EdgeChain.eval v p = EdgeChain.eval v q := by
  have hh := congrArg (fun z => v.isCoveringMap.monodromy z (v.vertexFiber a 1))
    (Path.Homotopic.Quotient.eq.mpr h)
  rw [EdgeChain.monodromy,EdgeChain.monodromy] at hh
  have he := congrArg (fun z : v.proj ⁻¹' {vertex K b} => v.coordinate z.val) hh
  simpa only [vertexFiber,coordinate,one_mul] using he

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolyhedronPathAlgebra
section
namespace OAI

/-! The triangle relations and rooted path groupoid calculations in the
actual realization. -/
noncomputable section

open Set
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

omit [Fintype V] in
lemma edge_of_subset {s : Finset V} (hs : s ∈ K.faces) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) : {a,b} ∈ K.faces := by
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  simpa using (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)

omit [Fintype V] in
lemma edge_self (a : V) : {a,a} ∈ K.faces := by simpa using K.singleton_mem a

@[simp] lemma edgePath_self (a : V) (h : {a,a} ∈ K.faces) :
    edgePath K h = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

lemma edgePath_triangle {a b c : V} (hs : {a,b,c} ∈ K.faces)
    (hab : {a,b} ∈ K.faces) (hbc : {b,c} ∈ K.faces) (hac : {a,c} ∈ K.faces) :
    ((edgePath K hab).trans (edgePath K hbc)).Homotopic (edgePath K hac) := by
  apply homotopic_in_face K hs
  · intro t
    have ht := mem_range_self (f := (edgePath K hab).trans (edgePath K hbc)) t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u,hu⟩|⟨u,hu⟩ <;> rw [←hu]
    · unfold edgePath facePath
      exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) u
    · unfold edgePath facePath
      exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) u
  · intro t
    unfold edgePath facePath
    exact straight_mem_face K _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) t

namespace RootedPaths
variable {K} (o : V) (R : ∀ a : V, Path.Homotopic.Quotient (vertex K o) (vertex K a))

abbrev PiOne := (FundamentalGroup (Carrier K) (vertex K o))ᵐᵒᵖ

def based {a b : V} (p : Path.Homotopic.Quotient (vertex K a) (vertex K b)) : PiOne (K := K) o :=
  MulOpposite.op ((R a).trans (p.trans (R b).symm))

omit [DecidableEq V] in
lemma based_refl (a : V) : based o R (.refl (vertex K a)) = 1 := by
  apply MulOpposite.unop_injective
  change (R a).trans ((Path.Homotopic.Quotient.refl _).trans (R a).symm) = .refl _
  simp

omit [DecidableEq V] in
lemma based_trans {a b c : V} (p : Path.Homotopic.Quotient (vertex K a) (vertex K b))
    (q : Path.Homotopic.Quotient (vertex K b) (vertex K c)) :
    based o R (p.trans q) = based o R p * based o R q := by
  apply MulOpposite.unop_injective
  change (R a).trans ((p.trans q).trans (R c).symm) =
    ((R a).trans (p.trans (R b).symm)).trans ((R b).trans (q.trans (R c).symm))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  have hc : (R b).symm.trans ((R b).trans (q.trans (R c).symm)) = q.trans (R c).symm := by
    rw [←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [hc]

omit [DecidableEq V] in
lemma based_route (hR : R o = .refl _) (a : V) : based o R (R a) = 1 := by
  apply MulOpposite.unop_injective
  change (R o).trans ((R a).trans (R a).symm) = .refl _
  rw [hR,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

omit [DecidableEq V] in
lemma based_loop (hR : R o = .refl _) (p : FundamentalGroup (Carrier K) (vertex K o)) :
    based o R p = MulOpposite.op p := by
  apply MulOpposite.unop_injective
  change (R o).trans (p.trans (R o).symm) = p
  rw [hR]
  have hr : (Path.Homotopic.Quotient.refl (vertex K o)).symm = .refl _ := rfl
  rw [hr,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.refl_trans]

/-- Every edge yields the actual loop obtained by the fixed endpoint routes. -/
def edgeLoop (a b : V) : PiOne (K := K) o :=
  if h : {a,b} ∈ K.faces then based o R (.mk (edgePath K h)) else 1

lemma edgeLoop_of_edge {a b : V} (h : {a,b} ∈ K.faces) :
    edgeLoop o R a b = based o R (.mk (edgePath K h)) := dite_eq_left h

/-- The actual triangle disks imply a group-valued flat cocycle. -/
def voltage : Voltage K (PiOne (K := K) o) where
  value := edgeLoop o R
  self a := by rw [edgeLoop_of_edge o R (edge_self K a),edgePath_self]; exact based_refl o R a
  triangle a b c h := by
    have hab := edge_of_subset K h (a := a) (b := b) (by simp) (by simp)
    have hbc := edge_of_subset K h (a := b) (b := c) (by simp) (by simp)
    have hac := edge_of_subset K h (a := a) (b := c) (by simp) (by simp)
    rw [edgeLoop_of_edge o R hab,edgeLoop_of_edge o R hbc,edgeLoop_of_edge o R hac,
      ←based_trans]
    congr 1
    exact Path.Homotopic.Quotient.eq.mpr (edgePath_triangle K h hab hbc hac)

lemma eval_chain {a b : V} (p : EdgeChain K a b) :
    Voltage.EdgeChain.eval (voltage o R) p = based o R p.pathClass := by
  induction p with
  | nil a => exact (based_refl o R a).symm
  | @cons a b c h p ih =>
    rw [Voltage.EdgeChain.eval_cons,ih,EdgeChain.pathClass_cons,based_trans]
    congr 1
    exact edgeLoop_of_edge o R h
end RootedPaths

/-- Actual edge-chain routes exist in every path-connected finite realization. -/
def edgeRoutes [PathConnectedSpace (Carrier K)] (o : V) (a : V) : EdgeChain K o a :=
  if h : a = o then h.symm ▸ .nil o else
    (edgePath_representative K (PathConnectedSpace.somePath (vertex K o) (vertex K a))).choose

@[simp] lemma edgeRoutes_self [PathConnectedSpace (Carrier K)] (o : V) :
    edgeRoutes K o o = .nil o := by simp [edgeRoutes]

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageClosedCells
section
namespace OAI

/-! Closed simplices in the actual voltage cover. The extended chart formula is
continuous even when its anchor coordinate is zero, by the triangle cocycle. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

instance totalSpace_t2 : T2Space v.TotalSpace := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro e f hne
  by_cases hp : v.proj e = v.proj f
  · let j := v.core.indexAt e.proj
    let t := v.core.localTriv j
    have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
    have hf : f ∈ t.source := t.mem_source.mpr (by
      change v.proj f ∈ openStar K j
      rw [←hp]
      exact v.core.mem_baseSet_at e.proj)
    have hn : t e ≠ t f := fun h => hne (t.injOn he hf h)
    exact (t.continuousAt he).disjoint (disjoint_nhds_nhds.mpr hn) (t.continuousAt hf)
  · exact v.core.continuous_proj.continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hp) v.core.continuous_proj.continuousAt

def closedFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}
omit [DecidableEq V] in
lemma closedFace_isClosed (s : Finset V) : IsClosed (closedFace (K := K) s) :=
  (simplex_closed s).preimage continuous_subtype_val
instance closedFace_compact (s : Finset V) : CompactSpace (closedFace (K := K) s) :=
  isCompact_iff_compactSpace.mp (closedFace_isClosed s).isCompact

lemma member_of_positive {s : Finset V} (x : closedFace (K := K) s) {a : V}
    (ha : 0 < x.val.val a) : a ∈ s := by
  by_contra hn
  have hz := x.property.2.2 a hn
  exact (ne_of_gt ha) hz

lemma inChart_change_face {s : Finset V} (hs : s ∈ K.faces)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (x : closedFace (K := K) s) (g : G) :
    v.inChart b x.val (g * v.value a b) = v.inChart a x.val g := by
  apply v.totalSpace_ext
  · rfl
  simp only [inChart_coordinate,mul_assoc]
  congr 1
  apply v.triangle
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact member_of_positive x (v.core.mem_baseSet_at x.val)

lemma inChart_continuous_face {s : Finset V} (hs : s ∈ K.faces)
    {a : V} (ha : a ∈ s) (g : G) :
    Continuous (fun x : closedFace (K := K) s => v.inChart a x.val g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let j := v.core.indexAt x.val
  have hx : x.val ∈ openStar K j := v.core.mem_baseSet_at x.val
  have hj : j ∈ s := member_of_positive x hx
  have he : (fun z : closedFace (K := K) s => v.inChart a z.val g) =
      fun z => v.inChart j z.val (g * v.value a j) := by
    funext z
    exact (v.inChart_change_face hs ha hj z g).symm
  rw [he]
  apply ((v.core.localTriv j).toOpenPartialHomeomorph.continuousAt_symm ?_).comp
    (continuousAt_subtype_val.prodMk continuousAt_const)
  exact (v.core.localTriv j).mem_target.mpr hx

def faceLift {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∈ s) (g : G) :
    C(closedFace (K := K) s,v.TotalSpace) :=
  ⟨fun x => v.inChart a x.val g,v.inChart_continuous_face hs ha g⟩

@[simp] lemma faceLift_proj {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) (x : closedFace (K := K) s) :
    v.proj (v.faceLift hs ha g x) = x.val := rfl

lemma faceLift_injective {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) : Function.Injective (v.faceLift hs ha g) := by
  intro x y h
  exact Subtype.ext (congrArg v.proj h)

lemma faceLift_closedEmbedding {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) : Topology.IsClosedEmbedding (v.faceLift hs ha g) :=
  (v.faceLift hs ha g).continuous.isClosedEmbedding (v.faceLift_injective hs ha g)

lemma faceLift_chart {s : Finset V} (hs : s ∈ K.faces) {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (g : G) (x : closedFace (K := K) s) :
    v.core.localTriv b (v.faceLift hs ha g x) = (x.val,g * v.value a b) := by
  apply Prod.ext
  · rfl
  change (g * v.value a (v.core.indexAt x.val)) * v.value (v.core.indexAt x.val) b = _
  rw [mul_assoc]
  congr 1
  apply v.triangle
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ha
  · exact member_of_positive x (v.core.mem_baseSet_at x.val)
  · exact hb

/-- Anchor is finite data; no choice of deck coordinate is lost. -/
abbrev FaceAnchor := {sa : Finset V × V // sa.1 ∈ K.faces ∧ sa.2 ∈ sa.1}

def liftedClosedFace (q : FaceAnchor (K := K) × G) : Set v.TotalSpace :=
  Set.range (v.faceLift q.1.property.1 q.1.property.2 q.2)

lemma liftedClosedFace_closed (q : FaceAnchor (K := K) × G) :
    IsClosed (v.liftedClosedFace q) :=
  (v.faceLift_closedEmbedding q.1.property.1 q.1.property.2 q.2).isClosed_range

lemma liftedClosedFace_cover : ⋃ q, v.liftedClosedFace q = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  obtain ⟨s,hs,hx⟩ := e.proj.property.2.2
  have hxs : e.proj ∈ closedFace s := ⟨e.proj.property.1,e.proj.property.2.1,hx⟩
  let a := v.core.indexAt e.proj
  have ha : a ∈ s := member_of_positive ⟨e.proj,hxs⟩ (v.core.mem_baseSet_at e.proj)
  apply Set.mem_iUnion.mpr
  refine ⟨(⟨(s,a),hs,ha⟩,v.coordinate e),⟨e.proj,hxs⟩,?_⟩
  apply v.totalSpace_ext
  · rfl
  change v.coordinate e * v.value a a = v.coordinate e
  rw [v.self,mul_one]

/-- The original covering topology has a locally finite closed simplex cover.
There are only finitely many base faces/anchors and at most one deck label per
anchored face in a fixed small chart neighborhood. -/
lemma liftedClosedFace_locallyFinite : LocallyFinite v.liftedClosedFace := by
  intro e
  let j := v.core.indexAt e.proj
  let t := v.core.localTriv j
  have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
  let U : Set v.TotalSpace := t.source ∩ (fun z => (t z).2) ⁻¹' {(t e).2}
  have hopen : IsOpen U := t.continuousOn.snd.isOpen_inter_preimage t.open_source (isOpen_discrete _)
  refine ⟨U,hopen.mem_nhds ⟨he,rfl⟩,?_⟩
  apply Set.Finite.of_injOn (f := Prod.fst) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    (Set.toFinite _)
  rintro ⟨q,g⟩ hq ⟨q',g'⟩ hq' hqq
  change q = q' at hqq
  subst q'
  obtain ⟨x,⟨z,rfl⟩,hx⟩ := hq
  obtain ⟨x',⟨z',rfl⟩,hx'⟩ := hq'
  have hj : j ∈ q.val.1 := member_of_positive z (t.mem_source.mp hx.1)
  have h1 := congrArg Prod.snd (v.faceLift_chart q.property.1 q.property.2 hj g z)
  have h2 := congrArg Prod.snd (v.faceLift_chart q.property.1 q.property.2 hj g' z')
  have hx0 : (t (v.faceLift q.property.1 q.property.2 g z)).2 = (t e).2 := hx.2
  have hx1 : (t (v.faceLift q.property.1 q.property.2 g' z')).2 = (t e).2 := hx'.2
  apply Prod.ext
  · rfl
  exact mul_right_cancel (h1.symm.trans (hx0.trans (hx1.symm.trans h2)))

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageEdges
section
namespace OAI

/-! Literal oriented edges and triangles of the genuine voltage cover. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def vertexLift (a : V) (g : G) : v.TotalSpace := (v.vertexFiber a g).val
@[simp] lemma vertexLift_proj (a : V) (g : G) : v.proj (v.vertexLift a g) = vertex K a := rfl
@[simp] lemma vertexLift_coordinate (a : V) (g : G) : v.coordinate (v.vertexLift a g) = g := rfl
lemma inChart_vertex (a b : V) (g : G) :
    v.inChart a (vertex K b) g = v.vertexLift b (g * v.value a b) := by
  apply v.totalSpace_ext
  · rfl
  · simp [indexAt_vertex]

variable {v}
def edgePoint {a b : V} (h : {a,b} ∈ K.faces) : C(I,closedFace (K := K) {a,b}) where
  toFun t := ⟨edgePath K h t,
    straight_mem_face K (straight_in_face K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))) (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) t⟩
  continuous_toFun := (edgePath K h).continuous.subtype_mk _
variable (v)

def edgeLift {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    Path (v.vertexLift a g) (v.vertexLift b (g * v.value a b)) where
  toFun t := v.faceLift h (a:=a) (by simp) g (edgePoint h t)
  continuous_toFun := (v.faceLift h (a:=a) (by simp) g).continuous.comp (edgePoint h).continuous
  source' := by
    change v.inChart a (edgePath K h 0) g = _
    rw [Path.source,inChart_vertex,v.self,mul_one]
  target' := by
    change v.inChart a (edgePath K h 1) g = _
    rw [Path.target,inChart_vertex]

@[simp] lemma edgeLift_proj {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.proj (v.edgeLift h g t) = edgePath K h t := rfl
@[simp] lemma edgeLift_apply {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeLift h g t = v.inChart a (edgePath K h t) g := rfl

lemma edgePath_reverse {a b : V} (h : {a,b} ∈ K.faces) (t : I) :
    edgePath K (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h) t =
      edgePath K h (unitInterval.symm t) := by
  apply Subtype.ext
  change AffineMap.lineMap (vertex K b).val (vertex K a).val (t : ℝ) =
    AffineMap.lineMap (vertex K a).val (vertex K b).val (1-(t:ℝ))
  exact AffineMap.lineMap_apply_one_sub _ _ _ |>.symm

lemma edgeLift_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeLift (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g * v.value a b) t = v.edgeLift h g (unitInterval.symm t) := by
  rw [edgeLift_apply,edgeLift_apply,edgePath_reverse]
  exact v.inChart_change_face h (a:=a) (b:=b) (by simp) (by simp) (edgePoint h (unitInterval.symm t)) g

lemma edgeLift_self (a : V) (g : G) (t : I) :
    v.edgeLift (edge_self K a) g t = v.vertexLift a g := by
  rw [edgeLift_apply,edgePath_self]
  change v.inChart a (vertex K a) g = _
  rw [inChart_vertex,v.self,mul_one]

lemma edgeLift_deck {a b : V} (h : {a,b} ∈ K.faces) (g d : G) (t : I) :
    v.edgeLift h (d*g) t = d • v.edgeLift h g t := by
  apply v.totalSpace_ext
  · rfl
  · simp [edgeLift_apply,mul_assoc]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageGraphHomotopy
section
namespace OAI

/-! A coherent contraction of the actual lifted one-skeleton. The negative
orientation uses spatial reversal of the SAME square, not another choice. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G] in
lemma value_reverse_mul {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    (g * v.value a b) * v.value b a = g := by
  rw [mul_assoc,v.reverse h,mul_inv_cancel,mul_one]

variable [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
def vertexTrack (a : V) (g : G) : Path (v.vertexLift a g) z := by
  classical
  exact if h : v.vertexLift a g = z then (Path.refl z).cast h rfl
  else (PathConnectedSpace.joined (v.vertexLift a g) z).some

omit [LinearOrder V] in
lemma vertexTrack_fixed (a : V) (g : G) (h : v.vertexLift a g = z) (t : I) :
    v.vertexTrack z a g t = z := by
  simp [vertexTrack,h]

def rawEdgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  EdgeContraction.contraction (v.edgeLift h g) (v.vertexTrack z a g)
    (v.vertexTrack z b (g * v.value a b))

def edgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  if a = b then (v.vertexTrack z a g).toContinuousMap.comp (⟨Prod.fst,continuous_fst⟩ : C(I × I,I))
  else if a < b then v.rawEdgeHomotopy z h g
  else (v.rawEdgeHomotopy z (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
    (g*v.value a b)).comp ⟨fun ts => (ts.1,unitInterval.symm ts.2),by fun_prop⟩

lemma edgeHomotopy_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (0,s) = v.edgeLift h g s := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g 0 = _
    rw [Path.source]
    exact (v.edgeLift_self a g s).symm
  · exact EdgeContraction.contraction_initial _ _ _ s
  · change v.rawEdgeHomotopy z _ _ (0,unitInterval.symm s) = _
    rw [rawEdgeHomotopy,EdgeContraction.contraction_initial,v.edgeLift_reverse,unitInterval.symm_symm]

lemma edgeHomotopy_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (1,s) = z := by
  unfold edgeHomotopy
  split_ifs
  · exact Path.target _
  · exact EdgeContraction.contraction_final _ _ _ s
  · exact EdgeContraction.contraction_final _ _ _ (unitInterval.symm s)

lemma edgeHomotopy_left {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,0) = v.vertexTrack z a g t := by
  unfold edgeHomotopy
  split_ifs
  · rfl
  · exact EdgeContraction.contraction_left _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,rawEdgeHomotopy,EdgeContraction.contraction_right,v.value_reverse_mul h]

lemma edgeHomotopy_right {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,1) = v.vertexTrack z b (g*v.value a b) t := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g t = v.vertexTrack z a (g*v.value a a) t
    rw [v.self a,mul_one]
  · exact EdgeContraction.contraction_right _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 1) = _
    rw [unitInterval.symm_one,rawEdgeHomotopy,EdgeContraction.contraction_left]

lemma edgeHomotopy_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.edgeHomotopy z (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) (t,s) = v.edgeHomotopy z h g (t,unitInterval.symm s) := by
  by_cases hab : a = b
  · subst b
    simp only [edgeHomotopy,ite_true,eq_self]
    change v.vertexTrack z a (g*v.value a a) t = v.vertexTrack z a g t
    rw [v.self a,mul_one]
  by_cases hlt : a < b
  · have hnl : ¬ b < a := not_lt_of_gt hlt
    simp only [edgeHomotopy,hab,Ne.symm hab,ite_false,hlt,hnl,ite_true,ContinuousMap.comp_apply]
    rw [v.value_reverse_mul h]
    rfl
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
    simp only [edgeHomotopy,hab,Ne.symm hab,ite_false,hlt,hgt,ite_true,ContinuousMap.comp_apply]
    change _ = v.rawEdgeHomotopy z _ _ (t,unitInterval.symm (unitInterval.symm s))
    rw [unitInterval.symm_symm]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageEdgeAgreement
section
namespace OAI

/-! Gluing of edge data is proved from the literal lifted coordinates. No
agreement of independent choices on intersecting edges is assumed. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

lemma vertexLift_eq_iff (a b : V) (g d : G) :
    v.vertexLift a g = v.vertexLift b d ↔ a = b ∧ g = d := by
  refine ⟨fun h => ⟨vertex_injective K (congrArg v.proj h),congrArg v.coordinate h⟩,?_⟩
  rintro ⟨rfl,rfl⟩; rfl
lemma edgeLift_sheet_injective {a b : V} (h : {a,b} ∈ K.faces) (s : I) :
    Function.Injective (fun g => v.edgeLift h g s) := by
  intro g d he
  have hh := congrArg v.coordinate he
  change g*v.value a (v.core.indexAt (edgePath K h s)) = d*v.value a (v.core.indexAt (edgePath K h s)) at hh
  exact mul_right_cancel hh

variable {X : Type*}
structure EdgeData where
  vertex : V → G → I → X
  edge : ∀ {a b : V}, {a,b} ∈ K.faces → G → I → I → X
  left : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 0 = vertex a g t
  right : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 1 = vertex b (g*v.value a b) t
  collapsed : ∀ a g t s, edge (edge_self K a) g t s = vertex a g t
  reversed : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t s,
    edge (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h) (g*v.value a b) t s =
      edge h g t (unitInterval.symm s)

namespace EdgeData
variable {v} (H : v.EdgeData (X := X))
lemma at_vertex {a b c : V} (h : {a,b} ∈ K.faces) (g d : G) (t s : I)
    (he : v.edgeLift h g s = v.vertexLift c d) : H.edge h g t s = H.vertex c d t := by
  by_cases hab : a = b
  · subst b
    rw [v.edgeLift_self] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff a c g d).mp he
    exact H.collapsed _ _ _ _
  have hp := congrArg v.proj he
  obtain ⟨rfl,hac⟩|⟨rfl,hbc⟩ := edgePath_eq_vertex_cases K h hab s hp
  · rw [Path.source] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff a c g d).mp he
    exact H.left _ _ _
  · rw [Path.target] at he
    obtain ⟨rfl,rfl⟩ := (v.vertexLift_eq_iff b c (g*v.value a b) d).mp he
    exact H.right _ _ _

lemma agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    H.edge h g t s = H.edge h' k t r := by
  by_cases hab : a = b
  · subst b
    rw [H.collapsed]
    exact (H.at_vertex h' k g t r (he.symm.trans (v.edgeLift_self a g s))).symm
  by_cases hcd : c = d
  · subst d
    rw [H.collapsed]
    exact H.at_vertex h g k t s (he.trans (v.edgeLift_self c k r))
  by_cases hs0 : s = 0
  · subst s
    rw [H.left]
    exact (H.at_vertex h' k g t r (he.symm.trans (Path.source _))).symm
  by_cases hs1 : s = 1
  · subst s
    rw [H.right]
    exact (H.at_vertex h' k (g*v.value a b) t r (he.symm.trans (Path.target _))).symm
  have hp := congrArg v.proj he
  obtain ⟨hac,hbd,hst⟩|⟨had,hbc,hst⟩ := edgePath_eq_edge_interior K h h' hab hcd s r hs0 hs1 hp
  · subst c; subst d; subst r
    have hg : g = k := v.edgeLift_sheet_injective h s he
    subst k; rfl
  · subst d; subst c; subst s
    rw [←v.edgeLift_reverse h g r] at he
    have hg : g*v.value a b = k := v.edgeLift_sheet_injective h' r he
    subst k
    exact (H.reversed h g t r).symm
end EdgeData

variable [LinearOrder V] [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
def graphEdgeData : v.EdgeData (X := v.TotalSpace) where
  vertex a g t := v.vertexTrack z a g t
  edge h g t s := v.edgeHomotopy z h g (t,s)
  left := v.edgeHomotopy_left z
  right := v.edgeHomotopy_right z
  collapsed a g t s := by simp only [edgeHomotopy,ite_true,eq_self]; rfl
  reversed := v.edgeHomotopy_reverse z

lemma edgeHomotopy_agree {a b c d : V} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces)
    (g k : G) (t s r : I) (he : v.edgeLift h g s = v.edgeLift h' k r) :
    v.edgeHomotopy z h g (t,s) = v.edgeHomotopy z h' k (t,r) :=
  (v.graphEdgeData z).agree h h' g k t s r he

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageTriangles
section
namespace OAI

/-! Exact triangular coordinates in the independent lifted cells. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

omit [Fintype V] in
lemma triangle_image (a b c : V) : Finset.univ.image ![a,b,c] = {a,b,c} := by
  ext j
  simp [Fin.exists_fin_succ,eq_comm]

variable {v}
def trianglePoint {a b c : V} (h : {a,b,c} ∈ K.faces) : C(Triangle,closedFace (K := K) {a,b,c}) := by
  let f : C(Triangle,simplex {a,b,c}) :=
    ⟨fun z => ⟨barycentric ![a,b,c] z, by
      have hz := barycentric_mem ![a,b,c] z
      rw [triangle_image] at hz
      exact hz⟩, by
      apply Continuous.subtype_mk
      exact (barycentric_continuous ![a,b,c]).comp continuous_subtype_val⟩
  exact (⟨closedSimplexHomeomorph K h,(closedSimplexHomeomorph K h).continuous⟩ : C(simplex {a,b,c},closedFace (K := K) {a,b,c})).comp f

lemma trianglePoint_bottom {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (s,0))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (s,0)).val j =
    (AffineMap.lineMap (vertex K a).val (vertex K b).val (s:ℝ)) j
  rw [quotient_zero]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

lemma trianglePoint_left {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (0,s))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (0,s)).val j =
    (AffineMap.lineMap (vertex K a).val (vertex K c).val (s:ℝ)) j
  rw [quotient_left]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

lemma trianglePoint_right {a b c : V} (h : {a,b,c} ∈ K.faces) (s : I) :
    (trianglePoint h (quotient (1,s))).val =
      edgePath K (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) s := by
  apply Subtype.ext
  funext j
  change barycentric ![a,b,c] (quotient (1,s)).val j =
    (AffineMap.lineMap (vertex K b).val (vertex K c).val (s:ℝ)) j
  rw [quotient_right]
  simp [barycentric,Fin.sum_univ_succ,AffineMap.lineMap_apply_module,vertex,Pi.single_apply,eq_comm]

variable (v)
def triangleLift {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) : C(Triangle,v.TotalSpace) :=
  (v.faceLift h (a:=a) (by simp) g).comp (trianglePoint h)

lemma triangleLift_bottom {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (s,0)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g s := by
  change v.inChart a _ g = v.inChart a _ g
  rw [trianglePoint_bottom]
  rfl
lemma triangleLift_left {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (0,s)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g s := by
  change v.inChart a _ g = v.inChart a _ g
  rw [trianglePoint_left]
  rfl
lemma triangleLift_right {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) (s : I) :
    v.triangleLift h g (quotient (1,s)) =
      v.edgeLift (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) s := by
  rw [edgeLift_apply,←trianglePoint_right h]
  exact (v.inChart_change_face h (a:=a) (b:=b) (by simp) (by simp) (trianglePoint h (quotient (1,s))) g).symm

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltageCellGluing
section
namespace OAI

/-! Genuine homotopy gluing on the locally finite family of closed lifted
simplices, with no alteration of the voltage-cover topology. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  {X : Type*} [TopologicalSpace X]

def faceLiftHomeomorph (q : FaceAnchor (K := K) × G) :
    closedFace (K := K) q.1.val.1 ≃ₜ v.liftedClosedFace q :=
  (v.faceLift_closedEmbedding q.1.property.1 q.1.property.2 q.2).isEmbedding.toHomeomorph

variable (H : ∀ q : FaceAnchor (K := K) × G, C(I × closedFace (K := K) q.1.val.1,X))
  (ha : ∀ i j t x y,
    v.faceLift i.1.property.1 i.1.property.2 i.2 x = v.faceLift j.1.property.1 j.1.property.2 j.2 y →
      H i (t,x) = H j (t,y))

def homotopyOnRange (q : FaceAnchor (K := K) × G) : C(I × v.liftedClosedFace q,X) :=
  (H q).comp ((ContinuousMap.id I).prodMap
    ⟨(v.faceLiftHomeomorph q).symm,(v.faceLiftHomeomorph q).symm.continuous⟩)

include ha in
lemma homotopyOnRange_agree (i j : FaceAnchor (K := K) × G) (t : I) x
    (hi : x ∈ v.liftedClosedFace i) (hj : x ∈ v.liftedClosedFace j) :
    v.homotopyOnRange H i (t,⟨x,hi⟩) = v.homotopyOnRange H j (t,⟨x,hj⟩) := by
  apply ha
  have h1 := congrArg Subtype.val ((v.faceLiftHomeomorph i).apply_symm_apply ⟨x,hi⟩)
  have h2 := congrArg Subtype.val ((v.faceLiftHomeomorph j).apply_symm_apply ⟨x,hj⟩)
  exact h1.trans h2.symm

/-- The actual global continuous prism. -/
def glueFaceHomotopies : C(I × v.TotalSpace,X) :=
  ClosedCoverGluing.gluePrism v.liftedClosedFace v.liftedClosedFace_cover
    v.liftedClosedFace_closed v.liftedClosedFace_locallyFinite
    (v.homotopyOnRange H) (v.homotopyOnRange_agree H ha)

lemma glueFaceHomotopies_apply (q : FaceAnchor (K := K) × G) (t : I)
    (x : closedFace (K := K) q.1.val.1) :
    v.glueFaceHomotopies H ha (t,v.faceLift q.1.property.1 q.1.property.2 q.2 x) = H q (t,x) := by
  rw [glueFaceHomotopies,ClosedCoverGluing.gluePrism_apply _ _ _ _ _ _ q t
    ⟨_,Set.mem_range_self x⟩]
  change H q (t,(v.faceLiftHomeomorph q).symm ((v.faceLiftHomeomorph q) x)) = _
  rw [(v.faceLiftHomeomorph q).symm_apply_apply]

lemma glueFaceHomotopies_endpoint (f : v.TotalSpace → X) (t : I)
    (hf : ∀ q x, H q (t,x) = f (v.faceLift q.1.property.1 q.1.property.2 q.2 x))
    (e : v.TotalSpace) : v.glueFaceHomotopies H ha (t,e) = f e := by
  obtain ⟨q,hq⟩ := Set.iUnion_eq_univ_iff.mp v.liftedClosedFace_cover e
  obtain ⟨x,rfl⟩ := hq
  rw [glueFaceHomotopies_apply,hf]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SmallSimplexCoordinates
section
namespace OAI

/-! Low-dimensional shared-face coordinates, in the actual barycentric carrier. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

omit [DecidableEq V] in
lemma coordinate_le_one (x : Carrier K) (a : V) : x.val a ≤ 1 := by
  rw [←x.property.2.1]
  exact Finset.single_le_sum (fun i hi => x.property.1 i) (Finset.mem_univ a)

omit [Fintype V] in
lemma nonempty_pair_of_card_le_two {s : Finset V} (hs : s.Nonempty) (hc : s.card ≤ 2) :
    ∃ a b, s = {a,b} := by
  by_cases h2 : s.card = 2
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h2
    exact ⟨a,b,he⟩
  · obtain ⟨a,ha⟩ := hs
    refine ⟨a,a,?_⟩
    have h1 : s.card ≤ 1 := by omega
    ext j
    simp only [Finset.mem_insert,Finset.mem_singleton,or_self]
    exact ⟨fun hj => Finset.card_le_one.mp h1 j hj a ha,fun h => h.symm ▸ ha⟩

lemma simplex_sum_pair {a b : V} (hab : a ≠ b) (x : Voltage.closedFace (K := K) {a,b}) :
    x.val.val a + x.val.val b = 1 := by
  have hh := Finset.sum_subset (Finset.subset_univ ({a,b} : Finset V))
    (fun j hj hj' => x.property.2.2 j hj')
  simpa [Finset.sum_pair hab] using hh.trans x.property.2.1

namespace Voltage

def edgeParameter {a b : V} (x : closedFace (K := K) {a,b}) : I :=
  if a = b then 0 else ⟨x.val.val b,x.property.1 b,coordinate_le_one x.val b⟩

lemma edgeParameter_continuous (a b : V) :
    Continuous (edgeParameter (K := K) (a:=a) (b:=b)) := by
  unfold edgeParameter
  split_ifs
  · fun_prop
  · apply Continuous.subtype_mk
    exact (continuous_apply b).comp (continuous_subtype_val.comp continuous_subtype_val)

lemma edgePoint_parameter {a b : V} (h : {a,b} ∈ K.faces)
    (x : closedFace (K := K) {a,b}) : edgePoint h (edgeParameter x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change (edgePath K h (edgeParameter x)).val j = x.val.val j
  rw [edgePath_coordinate]
  by_cases hab : a = b
  · subst b
    have hh : x.val.val a = 1 := by
      have hh := Finset.sum_subset (Finset.subset_univ ({a} : Finset V))
        (fun j hj hj' => x.property.2.2 j (by simpa using hj'))
      simpa using hh.trans x.property.2.1
    by_cases hj : j = a
    · subst j; simp [edgeParameter,hh]
    · simp [hj,x.property.2.2 j (by simp [hj])]
  · have hsum := simplex_sum_pair hab x
    by_cases hj : j = a
    · subst j; simp [edgeParameter,hab]; linarith
    · by_cases hjb : j = b
      · subst j; simp [edgeParameter,hab,hj]
      · simp [hj,hjb,x.property.2.2 j (by simp [hj,hjb])]

lemma closedFace_inter {s t : Finset V} (x : Carrier K)
    (hs : x ∈ closedFace s) (ht : x ∈ closedFace t) : x ∈ closedFace (s ∩ t) := by
  refine ⟨hs.1,hs.2.1,?_⟩
  intro a ha
  by_cases hsa : a ∈ s
  · exact ht.2.2 a (fun hta => ha (Finset.mem_inter.mpr ⟨hsa,hta⟩))
  · exact hs.2.2 a hsa

omit [DecidableEq V] in
lemma closedFace_nonempty {s : Finset V} (x : closedFace (K := K) s) : s.Nonempty := by
  by_contra hn
  have hz : ∀ a, x.val.val a = 0 := fun a => x.property.2.2 a (fun ha => hn ⟨a,ha⟩)
  have hh := x.property.2.1
  simp [hz] at hh

omit [Fintype V] in
lemma inter_card_le_two {s t : Finset V} (hs : s.card ≤ 3) (ht : t.card ≤ 3) (hne : s ≠ t) :
    (s ∩ t).card ≤ 2 := by
  by_contra hn
  have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁:=s) (s₂:=t))
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁:=s) (s₂:=t))
  have h3 : s = s ∩ t := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm
  have h4 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h3.trans h4)

end Voltage
end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.VoltagePrismGluing
section
namespace OAI

/-! A genuine dimension-two contraction gluing theorem. Its local input is a
continuous prism for each face, compatible with the SAME edge prisms. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
  {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (v : Voltage K G)

lemma faceLift_sheet_injective {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∈ s)
    (g k : G) (x y : closedFace (K := K) s)
    (he : v.faceLift hs ha g x = v.faceLift hs ha k y) : g = k ∧ x = y := by
  have hxy : x = y := Subtype.ext (congrArg v.proj he)
  subst y
  have h1 := congrArg Prod.snd (v.faceLift_chart hs ha ha g x)
  have h2 := congrArg Prod.snd (v.faceLift_chart hs ha ha k x)
  rw [he] at h1
  exact ⟨by simpa [v.self] using h1.symm.trans h2,rfl⟩

lemma edgeLift_exists {a b : V} (h : {a,b} ∈ K.faces) (e : v.TotalSpace)
    (he : v.proj e ∈ closedFace {a,b}) : ∃ g r, v.edgeLift h g r = e := by
  let x : closedFace (K := K) {a,b} := ⟨v.proj e,he⟩
  let g := v.coordinate e * (v.value a (v.core.indexAt (v.proj e)))⁻¹
  refine ⟨g,edgeParameter x,?_⟩
  have hp : edgePath K h (edgeParameter x) = v.proj e :=
    congrArg Subtype.val (edgePoint_parameter h x)
  rw [v.edgeLift_apply,hp]
  apply v.totalSpace_ext
  · rfl
  · simp [inChart_coordinate,g,mul_assoc]

lemma intersection_edge {s t : Finset V} (hs : s ∈ K.faces) (_ : t ∈ K.faces)
    (hsc : s.card ≤ 3) (htc : t.card ≤ 3) (hne : s ≠ t) (e : v.TotalSpace)
    (hx : v.proj e ∈ closedFace s) (hy : v.proj e ∈ closedFace t) :
    ∃ (a b : V) (h : {a,b} ∈ K.faces) (g : G) (r : I), v.edgeLift h g r = e := by
  have hxy := closedFace_inter (v.proj e) hx hy
  obtain ⟨a,b,hab⟩ := nonempty_pair_of_card_le_two
    (closedFace_nonempty (⟨v.proj e,hxy⟩ : closedFace (K := K) (s ∩ t)))
    (inter_card_le_two hsc htc hne)
  have he : {a,b} ∈ K.faces :=
    (K.isRelLowerSet_faces hs).2 (by rw [←hab]; exact Finset.inter_subset_left) (by simp)
  rw [hab] at hxy
  obtain ⟨g,r,hr⟩ := v.edgeLift_exists he e hxy
  exact ⟨a,b,he,g,r,hr⟩

variable (z : v.TotalSpace)
structure EdgePrisms where
  H : ∀ {a b : V}, {a,b} ∈ K.faces → G → C(I × I,v.TotalSpace)
  initial : ∀ {a b} (h : {a,b} ∈ K.faces) g r, H h g (0,r) = v.edgeLift h g r
  final : ∀ {a b} (h : {a,b} ∈ K.faces) g r, H h g (1,r) = z
  agree : ∀ {a b c d} (h : {a,b} ∈ K.faces) (h' : {c,d} ∈ K.faces) g k t r s,
    v.edgeLift h g r = v.edgeLift h' k s → H h g (t,r) = H h' k (t,s)

variable (E : v.EdgePrisms z)
structure FacePrism (s : Finset V) (hs : s ∈ K.faces) where
  anchor : V
  mem_anchor : anchor ∈ s
  H : G → C(I × closedFace (K := K) s,v.TotalSpace)
  initial : ∀ g x, H g (0,x) = v.faceLift hs mem_anchor g x
  final : ∀ g x, H g (1,x) = z
  edge : ∀ {a b} (he : {a,b} ∈ K.faces) g k t r x,
    v.faceLift hs mem_anchor g x = v.edgeLift he k r → H g (t,x) = E.H he k (t,r)

variable (F : ∀ (s : Finset V) (hs : s ∈ K.faces), v.FacePrism z E s hs)

def anchoredFacePrism (q : FaceAnchor (K := K) × G) :
    C(I × closedFace (K := K) q.1.val.1,v.TotalSpace) :=
  (F q.1.val.1 q.1.property.1).H
    (q.2 * v.value q.1.val.2 (F q.1.val.1 q.1.property.1).anchor)

lemma anchoredFacePrism_lift (q : FaceAnchor (K := K) × G)
    (x : closedFace (K := K) q.1.val.1) :
    v.faceLift q.1.property.1 (F q.1.val.1 q.1.property.1).mem_anchor
      (q.2 * v.value q.1.val.2 (F q.1.val.1 q.1.property.1).anchor) x =
      v.faceLift q.1.property.1 q.1.property.2 q.2 x :=
  v.inChart_change_face q.1.property.1 q.1.property.2
    (F q.1.val.1 q.1.property.1).mem_anchor x q.2

variable (hd : ∀ s ∈ K.faces, s.card ≤ 3)
include hd in
lemma anchoredFacePrism_agree (i j : FaceAnchor (K := K) × G) (t : I)
    (x : closedFace (K := K) i.1.val.1) (y : closedFace (K := K) j.1.val.1)
    (he : v.faceLift i.1.property.1 i.1.property.2 i.2 x =
      v.faceLift j.1.property.1 j.1.property.2 j.2 y) :
    v.anchoredFacePrism z E F i (t,x) = v.anchoredFacePrism z E F j (t,y) := by
  have hh := (v.anchoredFacePrism_lift z E F i x).trans
    (he.trans (v.anchoredFacePrism_lift z E F j y).symm)
  by_cases hst : i.1.val.1 = j.1.val.1
  · rcases i with ⟨⟨⟨s,a⟩,hs,ha⟩,g⟩
    rcases j with ⟨⟨⟨s',b⟩,hs',hb⟩,k⟩
    dsimp at hst
    subst s'
    obtain ⟨hg,hxy⟩ := v.faceLift_sheet_injective hs (F s hs).mem_anchor _ _ x y hh
    change (F s hs).H _ (t,x) = (F s hs).H _ (t,y)
    rw [hg,hxy]
  · let e := v.faceLift i.1.property.1 i.1.property.2 i.2 x
    have hy : v.proj e ∈ closedFace j.1.val.1 := by
      change v.proj (v.faceLift i.1.property.1 i.1.property.2 i.2 x) ∈ _
      rw [he]; exact y.property
    obtain ⟨a,b,h,g,r,hr⟩ := v.intersection_edge i.1.property.1 j.1.property.1
      (hd _ i.1.property.1) (hd _ j.1.property.1) hst e x.property hy
    change (F _ _).H _ (t,x) = (F _ _).H _ (t,y)
    rw [(F _ _).edge h _ g t r x ((v.anchoredFacePrism_lift z E F i x).trans hr.symm),
      (F _ _).edge h _ g t r y ((v.anchoredFacePrism_lift z E F j y).trans (he.symm.trans hr.symm))]

def contraction : C(I × v.TotalSpace,v.TotalSpace) :=
  v.glueFaceHomotopies (v.anchoredFacePrism z E F) (v.anchoredFacePrism_agree z E F hd)

lemma contraction_initial (e : v.TotalSpace) : v.contraction z E F hd (0,e) = e := by
  apply v.glueFaceHomotopies_endpoint
  intro q x
  exact ((F _ _).initial _ x).trans (v.anchoredFacePrism_lift z E F q x)
lemma contraction_final (e : v.TotalSpace) : v.contraction z E F hd (1,e) = z := by
  apply v.glueFaceHomotopies_endpoint (f := fun _ => z)
  intro q x
  exact (F _ _).final _ x

lemma contraction_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t r : I) :
    v.contraction z E F hd (t,v.edgeLift h g r) = E.H h g (t,r) := by
  let q : FaceAnchor (K := K) × G := (⟨({a,b},a),h,by simp⟩,g)
  change v.glueFaceHomotopies _ _ (t,v.faceLift h (a := a) (by simp) g (edgePoint h r)) = _
  rw [v.glueFaceHomotopies_apply (q := q)]
  exact (F _ _).edge h _ g t r (edgePoint h r)
    (v.anchoredFacePrism_lift z E F q (edgePoint h r))

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleCoordinates
section
namespace OAI

/-! Actual simplex coordinates and exact boundary decomposition. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

omit [Fintype V] [DecidableEq V] in
lemma three_injective {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a,b,c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def triangleCoordinates {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) : Triangle ≃ₜ closedFace (K := K) {a,b,c} :=
  (simplexCoordinates he).trans
    ((Homeomorph.setCongr (congrArg simplex (triangle_image a b c))).trans
      (closedSimplexHomeomorph K h))

lemma triangleCoordinates_apply {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) (z : Triangle) :
    triangleCoordinates h he z = trianglePoint h z := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

lemma trianglePoint_surjective {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) : Function.Surjective (trianglePoint h) := by
  intro x
  obtain ⟨z,hz⟩ := (triangleCoordinates h he).surjective x
  exact ⟨z,(triangleCoordinates_apply h he z).symm.trans hz⟩

lemma trianglePoint_coordinate {a b c : V} (h : {a,b,c} ∈ K.faces)
    (he : Function.Injective ![a,b,c]) (z : Triangle) (i : Fin 3) :
    (trianglePoint h z).val.val (![a,b,c] i) = z.val i :=
  barycentric_at he z i

end HyperbolicObstruction.FinitePolyhedron.Voltage

end

end OAI
end
