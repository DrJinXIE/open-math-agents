-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0112
import OAI.Fused.B0142
import OAI.Fused.B0113
import OAI.Fused.B0143
import OAI.Fused.B0008
import OAI.Fused.B0029
import OAI.Fused.B0027
import OAI.Fused.B0011
import OAI.Fused.B0064
import OAI.Fused.B0141
import OAI.Fused.B0140

-- SOURCE OAI.Geometry.HyperbolicGroups.TreeSubpairingLift
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Every spanning tree of the actual underlying graph lifts to a genuine
one-boundary dart subpairing. Kruskal is applied ONLY to actual copies of
its own edges; connectedness then forces equality with the selected tree.
This permits a shortest-path tree, rather than an arbitrary-radius tree. -/
theorem lift_spanning_tree (T : SimpleGraph M.GraphVertex)
    (hle : T ≤ M.underlyingGraph) (hT : T.IsTree) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      M.subpairingGraph q (M.subpairing_sq q hq) = T := by
  let p := M.graphPairing T
  have hp := M.graphPairing_sub T
  have hpg := M.graphPairing_graph T hle
  have hspan := M.subpairing_span_of_connected p (M.subpairing_sq p hp)
    (hpg ▸ hT.connected)
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs p (M.subpairing_sq p hp)
  let t := forestEdges (SameCycle.setoid M.vertex) l
  let q := swaps t
  have hmem : ∀ ab ∈ l, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases hp ab.1 with he | he
    · exact ((hpairs ab hab).1 (he.symm.trans (hpairs ab hab).2)).elim
    · exact he.symm.trans (hpairs ab hab).2
  have hq := M.swaps_subpairing t (fun ab hab => hmem ab ((forestEdges_sublist _ l).subset hab))
  have hjoin : joins (SameCycle.setoid M.vertex) l = ⊤ :=
    (joins_pairing M.vertex p l hl (fun ab hab => (hpairs ab hab).2)).trans hspan
  have hb : cycles (M.vertex*q) = 1 := by
    have hc := forestEdges_cycles M.vertex (SameCycle.setoid M.vertex) le_rfl l
    have hd := forestEdges_card (SameCycle.setoid M.vertex) l
    rw [hjoin,card_quotient_top_one,← cycles_eq_card_classes] at hd
    change cycles (M.vertex*q) = _ at hc
    omega
  have hqs : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ := by
    have hs : SameCycle.setoid (M.vertex*q) = ⊤ := by
      apply setoid_eq_of_card_eq le_top
      rw [cycles_eq_card_classes] at hb
      have hc : Nat.card (Quotient (SameCycle.setoid (M.vertex*q))) = 1 := by exact_mod_cast hb
      exact hc.trans card_quotient_top_one.symm
    exact top_unique (hs ▸ sameCycle_mul_le (p := M.vertex) (q := q) le_sup_left le_sup_right)
  let Q := M.subpairingGraph q (M.subpairing_sq q hq)
  have hQT : Q ≤ T := by
    rintro v w ⟨hne,x,rfl,rfl⟩
    have hx : q x ≠ x := fun he => hne (congrArg M.vertexClass he.symm)
    have hqx : q x = M.edge x := (hq x).resolve_left hx
    rw [hqx]
    have hex : ∃ ab ∈ t, x = ab.1 ∨ x = ab.2 := by
      by_contra hh
      push Not at hh
      exact hx (swaps_fix_of_outside t x hh)
    obtain ⟨ab,hab,ha | ha⟩ := hex
    all_goals
      have habl := (forestEdges_sublist _ l).subset hab
      have hpab := (hpairs ab habl).2
      have ht : T.Adj (M.vertexClass ab.1) (M.vertexClass ab.2) := by
        rw [show p ab.1 = if T.Adj (M.vertexClass ab.1) (M.vertexClass (M.edge ab.1))
          then M.edge ab.1 else ab.1 from rfl] at hpab
        split_ifs at hpab with hadj
        · rwa [hpab] at hadj
        · exact ((hpairs ab habl).1 hpab).elim
    · simpa only [ha,hmem ab habl] using ht
    · have haedge : M.edge ab.2 = ab.1 := by rw [← hmem ab habl,M.edge_edge]
      simpa only [ha,haedge] using ht.symm
  have hQc : Q.Connected := M.subpairing_connected q (M.subpairing_sq q hq) hqs
  have hmin := SimpleGraph.isTree_iff_minimal_connected.mp hT
  have hEQ : Q = T := le_antisymm hQT (hmin.2 hQc hQT)
  exact ⟨q,hq,hqs,hb,hEQ⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureBFSSeparator
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Radius-preserving literal dart-tree producer. The finite graph BFS
construction is lifted without forgetting actual parallel edge copies. -/
theorem bfs_subpairing (hc : M.underlyingGraph.Connected) (root : M.GraphVertex) :
    ∃ q : Perm D, ∃ hq : ∀ x, q x = x ∨ q x = M.edge x,
      SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤ ∧
      cycles (M.vertex*q) = 1 ∧
      ∀ v, (M.subpairingGraph q (M.subpairing_sq q hq)).dist root v =
        M.underlyingGraph.dist root v := by
  obtain ⟨T,hle,hT,hdepth⟩ := exists_bfs_tree M.underlyingGraph hc root
  obtain ⟨q,hq,hspan,hb,he⟩ := M.lift_spanning_tree T hle hT
  exact ⟨q,hq,hspan,hb,fun v => by rw [he]; exact hdepth v⟩

/-- Bounded-radius weighted separator with NO provided tree or separator
assumption: the radius is that of the actual planar graph itself. -/
theorem separator_of_graph_radius (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (k : ℕ) (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (root : M.GraphVertex) (R : ℕ) (hR : ∀ v, M.underlyingGraph.dist root v ≤ R)
    (weight : M.GraphVertex → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    ∃ S : Finset M.GraphVertex, S.card ≤ k*(R+1) ∧
      ∀ U : Finset M.GraphVertex, Disjoint U S →
        (M.underlyingGraph.induce (U : Set M.GraphVertex)).Preconnected →
        2 * ∑ v ∈ U, weight v ≤ ∑ v : M.GraphVertex, weight v := by
  obtain ⟨q,hq,hspan,hb,hd⟩ := M.bfs_subpairing hc root
  exact M.bounded_radius_weighted_separator q hq hG hspan hb k hdegree root R
    (fun v => (hd v).trans_le (hR v)) weight hw

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureRootSeparator
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

/-- A dual centroid gives a separator consisting of the actual root paths
to one face. No radius hypothesis is imposed; a later annulus argument
counts only the portion between two selected BFS levels. -/
theorem root_path_weighted_separator (hG : M.GenusZero)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1)
    (root : M.GraphVertex)
    (weight : M.GraphVertex → ℝ) (hw : ∀ v, 0 ≤ weight v) :
    ∃ f : M.dual.GraphVertex, ∀ U : Finset M.GraphVertex,
      Disjoint U (treePathHull _ (M.subpairing_isTree hG q hq hspan hboundary) root (M.faceCorners f)) →
      (M.underlyingGraph.induce (U : Set M.GraphVertex)).Preconnected →
      2 * ∑ v ∈ U, weight v ≤ ∑ v : M.GraphVertex, weight v := by
  classical
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hboundary
  let A : M.GraphVertex → M.dual.GraphVertex :=
    fun v => M.dual.vertexClass (M.vertexRepresentative v)
  let mass := pushMass A weight
  have hm : ∀ f, 0 ≤ mass f := pushMass_nonneg A weight hw
  obtain ⟨f,hf⟩ := weighted_tree_component_separator (M.cotreeGraph q hq)
    (M.cotree_isTree q hq hG hspan hboundary) mass hm
  let S := treePathHull T hT root (M.faceCorners f)
  refine ⟨f,?_⟩
  intro U hUS hconn
  have hout : ∀ v ∈ U, v ∉ (S : Set M.GraphVertex) := by
    intro v hv hs
    exact Finset.disjoint_left.mp hUS hv hs
  have hbound : ∀ x, M.cotreeColor q hq f (M.edge x) ≠ M.cotreeColor q hq f x →
      M.vertexClass x ∈ (S : Set M.GraphVertex) :=
    M.cotree_color_boundary_in_path_hull q hq hG hspan hboundary root f
  have hcolor := M.vertexColor_connected_outside (M.cotreeColor q hq f)
    (M.cotreeColor_face q hq f) (S : Set M.GraphVertex) hbound
    (U : Set M.GraphVertex) hout hconn
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv⟩ := hU
    let H := (M.cotreeGraph q hq).deleteIncidenceSet f
    let C := H.connectedComponentMk (A v)
    have hAf : A v ≠ f := by
      intro he
      have hcorner := M.corner_mem f (M.vertexRepresentative v) he
      rw [M.vertexClass_representative] at hcorner
      exact hout v hv (subset_treePathHull T hT root (M.faceCorners f) hcorner)
    have hC : C ≠ H.connectedComponentMk f := by
      intro he
      exact hAf ((deleteIncidence_center_component_iff (M.cotreeGraph q hq) f (A v)).mp he)
    have hUC : ∀ w ∈ U, A w ∈ C.supp.toFinset := by
      intro w hwU
      rw [Set.mem_toFinset]
      exact hcolor w hwU v hv
    calc
      2 * ∑ v ∈ U, weight v ≤ 2 * ∑ g ∈ C.supp.toFinset, mass g :=
        mul_le_mul_of_nonneg_left (mass_le_pushMass A weight hw U C.supp.toFinset hUC) (by norm_num)
      _ ≤ ∑ g : M.dual.GraphVertex, mass g := hf C hC
      _ = ∑ v : M.GraphVertex, weight v := pushMass_total A weight
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun v _ => hw v)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureSqrtSeparator
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- A sqrt-cardinality separator of EVERY specified vertex carrier in a
connected literal genus-zero map. Unlike the radius precursor, this has no
tree, diameter, radius, or separator assumption. -/
theorem sqrt_component_separator (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (k : ℕ) (hdegree : ∀ x : D, Fintype.card {y : D // M.face.SameCycle x y} ≤ k)
    (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ (3*k+2)*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card := by
  classical
  let root : M.GraphVertex := M.vertexClass (Classical.choice inferInstance)
  obtain ⟨q,hq,hspan,hb,hd⟩ := M.bfs_subpairing hc root
  let T := M.subpairingGraph q (M.subpairing_sq q hq)
  have hT : T.IsTree := M.subpairing_isTree hG q hq hspan hb
  let weight : M.GraphVertex → ℝ := fun v => if v ∈ U then 1 else 0
  have hw : ∀ v, 0 ≤ weight v := by intro v; dsimp [weight]; split_ifs <;> norm_num
  obtain ⟨f,hf⟩ := M.root_path_weighted_separator q hq hG hspan hb root weight hw
  let B := treePathHull T hT root (M.faceCorners f)
  apply sqrt_separator_of_banded_hull M.underlyingGraph U B (M.underlyingGraph.dist root) k
    (graph_dist_int_adj M.underlyingGraph root)
  · intro L H
    have he : ∀ v, M.underlyingGraph.dist root v = T.dist root v := fun v => (hd v).symm
    simp only [he]
    exact (treePathHull_intBand_card_le T hT root (M.faceCorners f) L H).trans
      (Nat.mul_le_mul_right _ (M.faceCorners_card_le k (fun dart => by
        simpa only [← Nat.card_eq_fintype_card] using hdegree dart) f))
  · intro W hWU hWB hconn
    have hh := hf W hWB hconn
    have htotal : ∑ v : M.GraphVertex, weight v = (U.card : ℝ) := by
      simp [weight]
    have hpart : ∑ v ∈ W, weight v = (W.card : ℝ) := by
      calc
        _ = ∑ v ∈ W, (1 : ℝ) := Finset.sum_congr rfl (fun vertex hvertex => ite_eq_left (hWU hvertex))
        _ = _ := by simp
    rw [htotal,hpart] at hh
    exact_mod_cast hh

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PicturePlanarSeparator
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D)

/-- Literal genus-zero planar separator, independent of face degrees,
vertex degrees, all parallel copies, and the specified vertex carrier. -/
theorem planar_component_separator (hG : M.GenusZero) (hc : M.underlyingGraph.Connected)
    (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card := by
  have hs := M.triangulation.sqrt_component_separator (M.triangulation_genusZero hG)
    (M.triangulation_connected hc) 3 (fun x => (M.triangulation_face_degree x).le)
  exact component_separator_pullback M.underlyingGraph M.triangulation.underlyingGraph
    M.starOldHom M.starOldVertex_injective 11 (by simpa using hs) U

/-- A connected genus-zero rotation system has balanced separators. -/
theorem planar_balanced_separators (hG : M.GenusZero) (hc : M.underlyingGraph.Connected) :
    HasBalancedSeparators M.underlyingGraph 11 :=
  balanced_separators_of_component_separators M.underlyingGraph 11
    (M.planar_component_separator hG hc)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureComponentGraph
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion SimpleGraph
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (C : M.underlyingGraph.ConnectedComponent)

def componentDarts (x : D) : Prop := M.vertexClass x ∈ C.supp

omit [DecidableEq D] in
lemma componentDarts_face (x : D) : M.componentDarts C (M.face x) ↔ M.componentDarts C x := by
  have hh := ConnectedComponent.sound ((M.underlying_reachable_iff (M.face x) x).mpr
    (M.face_le_components SameCycle.rfl.apply_left))
  change M.underlyingGraph.connectedComponentMk (M.vertexClass (M.face x)) = C ↔
    M.underlyingGraph.connectedComponentMk (M.vertexClass x) = C
  rw [hh]

omit [DecidableEq D] in
lemma componentDarts_edge (x : D) : M.componentDarts C (M.edge x) ↔ M.componentDarts C x := by
  have hh := ConnectedComponent.sound ((M.underlying_reachable_iff (M.edge x) x).mpr
    (M.edge_le_components SameCycle.rfl.apply_left))
  change M.underlyingGraph.connectedComponentMk (M.vertexClass (M.edge x)) = C ↔
    M.underlyingGraph.connectedComponentMk (M.vertexClass x) = C
  rw [hh]

def componentPicture : PictureMap {x : D // M.componentDarts C x} :=
  M.restrict (M.componentDarts C) (M.componentDarts_face C) (M.componentDarts_edge C)

lemma componentPicture_genusZero (hG : M.GenusZero) : (M.componentPicture C).GenusZero :=
  M.restrict_genusZero _ hG _ _

omit [DecidableEq D] in
lemma componentPicture_cycle (x y : {x : D // M.componentDarts C x}) :
    (M.componentPicture C).vertex.SameCycle x y ↔ M.vertex.SameCycle x.val y.val := by
  unfold componentPicture
  rw [M.restrict_vertex]
  exact sameCycle_subtypePerm_iff _ _ x y

instance componentDarts_nonempty : Nonempty {x : D // M.componentDarts C x} := by
  obtain ⟨v,hv⟩ := C.connected_toSimpleGraph.nonempty
  obtain ⟨x,hx⟩ := Quotient.exists_rep v
  change M.vertexClass x = v at hx
  exact ⟨⟨x,by change M.vertexClass x ∈ C.supp; rw [hx]; exact hv⟩⟩

omit [DecidableEq D] in
lemma componentPicture_connected : (M.componentPicture C).underlyingGraph.Connected := by
  have : Nonempty (M.componentPicture C).GraphVertex :=
    ⟨(M.componentPicture C).vertexClass (Classical.choice (M.componentDarts_nonempty C))⟩
  apply Connected.mk
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      apply ((M.componentPicture C).underlying_reachable_iff x y).mpr
      change (M.restrict (M.componentDarts C) _ _).components x y
      rw [M.restrict_components]
      exact (M.underlying_reachable_iff x.val y.val).mp
        (C.reachable_of_mem_supp x.property y.property)

/-- Original graph-component vertices are carried to the actual restricted
rotation system, using representatives only to define the quotient map. -/
def componentVertex (v : C.supp) : (M.componentPicture C).GraphVertex :=
  (M.componentPicture C).vertexClass ⟨M.vertexRepresentative v.val,by
    change M.vertexClass (M.vertexRepresentative v.val) ∈ C.supp
    rw [M.vertexClass_representative]
    exact v.property⟩

omit [DecidableEq D] in
lemma componentVertex_class (x : D) (hx : M.componentDarts C x) :
    M.componentVertex C ⟨M.vertexClass x,hx⟩ =
      (M.componentPicture C).vertexClass ⟨x,hx⟩ := by
  apply Quotient.sound
  apply (M.componentPicture_cycle C _ _).mpr
  exact Quotient.exact (M.vertexClass_representative (M.vertexClass x))

omit [DecidableEq D] in
lemma componentVertex_injective : Function.Injective (M.componentVertex C) := by
  intro v w h
  apply Subtype.ext
  have hh := (M.componentPicture_cycle C _ _).mp (Quotient.exact h)
  have he : M.vertexClass (M.vertexRepresentative v.val) =
      M.vertexClass (M.vertexRepresentative w.val) := Quotient.sound hh
  simpa only [M.vertexClass_representative] using he

def componentHom : C.toSimpleGraph →g (M.componentPicture C).underlyingGraph where
  toFun := M.componentVertex C
  map_rel' := by
    intro v w h
    obtain ⟨hne,x,hx,he⟩ := h
    have hxp : M.componentDarts C x := by change M.vertexClass x ∈ C.supp; rw [hx]; exact v.property
    have hep : M.componentDarts C (M.edge x) := by change M.vertexClass (M.edge x) ∈ C.supp; rw [he]; exact w.property
    have hxv : (⟨M.vertexClass x,hxp⟩ : C.supp) = v := Subtype.ext hx
    have hew : (⟨M.vertexClass (M.edge x),hep⟩ : C.supp) = w := Subtype.ext he
    refine ⟨fun hh => hne (congrArg Subtype.val (M.componentVertex_injective C hh)),⟨x,hxp⟩,?_,?_⟩
    · rw [← hxv,M.componentVertex_class]
    · rw [← hew,M.componentVertex_class]
      rfl

/-- Every graph component has the separator produced by its literal
restricted genus-zero map. In particular no embedding of an induced graph
is being assumed. -/
theorem graph_component_separator (hG : M.GenusZero) (U : Finset C.supp) :
    ∃ S : Finset C.supp, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset C.supp, W ⊆ U → Disjoint W S →
        (C.toSimpleGraph.induce (W : Set C.supp)).Preconnected → 2*W.card ≤ U.card := by
  exact component_separator_pullback C.toSimpleGraph (M.componentPicture C).underlyingGraph
    (M.componentHom C) (M.componentVertex_injective C) 11
    ((M.componentPicture C).planar_component_separator (M.componentPicture_genusZero C hG)
      (M.componentPicture_connected C)) U

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureFullSeparator
section
namespace OAI

universe u

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

/-- Uniform planar separator for an arbitrary (possibly empty or
 disconnected) literal genus-zero rotation system and every vertex carrier.
 All genus, component, radius, triangulation and tree obligations are proved. -/
theorem genusZero_component_separator (hG : M.GenusZero) (U : Finset M.GraphVertex) :
    ∃ S : Finset M.GraphVertex, S ⊆ U ∧ S.card ≤ 11*Nat.sqrt U.card ∧
      ∀ W : Finset M.GraphVertex, W ⊆ U → Disjoint W S →
        (M.underlyingGraph.induce (W : Set M.GraphVertex)).Preconnected →
        2*W.card ≤ U.card :=
  component_separators_union M.underlyingGraph 11 (fun C => M.graph_component_separator C hG) U

/-- The actual Lipton--Tarjan-style input required by the manuscript's
recursive partition proof, proved from its finite genus-zero maps. -/
theorem genusZero_balanced_separators (hG : M.GenusZero) :
    HasBalancedSeparators M.underlyingGraph 11 :=
  balanced_separators_of_component_separators M.underlyingGraph 11
    (M.genusZero_component_separator hG)

end HyperbolicObstruction.PictureSwitch.PictureMap
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- The planar-multigraph partition producer. K is chosen
before EVERY finite dart type, genus-zero map and active carrier. The exact
multigraph cut cost is retained, including loops/parallel copies and an
arbitrary-degree protected exterior. -/
theorem uniform_genusZero_cut_partition (d : ℕ) (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      M.GenusZero → ∀ U : Finset M.GraphVertex,
      (∀ v ∈ U, Nat.card {x : D // M.vertexClass x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : M.GraphVertex → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M (fun x => M.vertexClass x ∈ U)
          (part ∘ M.vertexClass)) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,hh⟩ := uniform_relative_cut_partition 11 d eta (by norm_num) heta
  exact ⟨K,hK,fun D _ _ M hM U hd => hh D M (M.genusZero_balanced_separators hM) U hd⟩

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PlanarFacePartition
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
universe u
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable

/-- Dual form of the proved genus-zero partition theorem, with literal
selected face classes and the original map's unordered edge-copy cuts. -/
theorem uniform_genusZero_face_partition (d : ℕ) (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : Type u) [Fintype D] [DecidableEq D] (M : PictureMap D),
      M.GenusZero → ∀ U : Finset (Quotient (SameCycle.setoid M.face)),
      (∀ v ∈ U, Nat.card {x : D // Quotient.mk (SameCycle.setoid M.face) x = v} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : Quotient (SameCycle.setoid M.face) → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Fintype.card (RelativeCutContact M
          (fun x => Quotient.mk (SameCycle.setoid M.face) x ∈ U)
          (part ∘ Quotient.mk (SameCycle.setoid M.face))) : ℝ) ≤ eta * U.card := by
  obtain ⟨K,hK,hh⟩ := uniform_genusZero_cut_partition d eta heta
  refine ⟨K,hK,?_⟩
  intro D _ _ M hG
  let Q (v : Perm D) : Prop :=
    ∀ U : Finset (Quotient (SameCycle.setoid v)),
      (∀ f ∈ U, Nat.card {x : D // Quotient.mk (SameCycle.setoid v) x = f} ≤ d) →
      ∃ (I : Type) (_ : Fintype I) (part : Quotient (SameCycle.setoid v) → I),
        (∀ i, (U.filter (fun x => part x = i)).card ≤ K) ∧
        (Nat.card {x : D // Quotient.mk (SameCycle.setoid v) x ∈ U ∧
            Quotient.mk (SameCycle.setoid v) (M.edge x) ∈ U ∧
            part (Quotient.mk (SameCycle.setoid v) x) ≠
              part (Quotient.mk (SameCycle.setoid v) (M.edge x)) ∧
            M.number x < M.number (M.edge x)} : ℝ) ≤ eta * U.card
  have h := hh D M.dual (M.dual_genusZero hG)
  simp only [← Nat.card_eq_fintype_card] at h
  have hQ : Q M.dual.vertex := by
    simpa only [Q,PictureMap.GraphVertex,PictureMap.vertexClass,RelativeCutContact,
      Function.comp_apply,PictureMap.dual_edge,PictureMap.number] using h
  rw [M.dual_vertex] at hQ
  simpa only [Q,RelativeCutContact,Function.comp_apply,← Nat.card_eq_fintype_card] using hQ

end HyperbolicObstruction.PictureSwitch
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FrozenPrevious
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.WalkPicture
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

lemma free_previous {x : P.Dart} :
    T.free (T.kind (P.index (P.pairing.face⁻¹ x))) = T.free (T.kind (P.index x)) := by
  have h := congrArg T.free (P.kind (P.pairing.face⁻¹ x))
  simpa only [Function.comp_apply,Perm.inv_def,apply_symm_apply] using h.symm

lemma frozen_previous_index (B : FrozenTarget T) (hm : P.FrozenMapped B)
    {x : P.Dart} (hx : T.free (T.kind (P.index x)) = false) :
    P.index (P.pairing.face⁻¹ x) = B.next⁻¹ (P.index x) := by
  have hy : T.free (T.kind (P.index (P.pairing.face⁻¹ x))) = false := P.free_previous.trans hx
  have h := hm.commute ⟨P.pairing.face⁻¹ x,hy⟩
  change P.index (P.pairing.face (P.pairing.face⁻¹ x)) = B.next (P.index (P.pairing.face⁻¹ x)) at h
  apply B.next.injective
  simpa only [Perm.inv_def,apply_symm_apply] using h.symm

lemma faceClass_apply (x : P.Dart) : P.faceClass (P.pairing.face x) = P.faceClass x :=
  P.faceClass_eq.mpr (SameCycle.rfl.apply_left)
lemma faceClass_previous (x : P.Dart) : P.faceClass (P.pairing.face⁻¹ x) = P.faceClass x :=
  P.faceClass_eq.mpr (sameCycle_inv.mp (SameCycle.rfl.apply_left))

end HyperbolicObstruction.PictureSwitch.WalkPicture
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FrozenCancel
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- Frozen dipole cancellation in a picture which also has arbitrary free
macro faces. It removes complete opposite frozen cells, preserves every
surviving frozen face, and preserves the exact elementary signed chain. -/
theorem cancel_frozen (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (a : P.Dart) (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a)) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
      Fintype.card Q.Dart < Fintype.card P.Dart ∧ Q.chain = P.chain := by
  let a' : P.FrozenDart := ⟨a,ha⟩
  let I := {x : P.FrozenDart // P.frozenFace.SameCycle a' x}
  obtain ⟨q,v,hF,hv,hmap⟩ := P.frozen_opposite_faces B hm a (P.pairing.edge a) ha hop
  let i₀ : I := ⟨a',SameCycle.rfl⟩
  obtain ⟨R,hRG,hRM,hRF,hRC,hRW,hRchain⟩ := P.pairing.cancel_mapped_dipole hF i₀ hv.symm
    P.respects P.genusZero T.rev_rev
    (fun i => by change T.label (P.index (v i)) = _; rw [hmap,T.opposite_label]; rfl)
    (fun _ : P.Dart => (0 : ℤ)) (fun _ => rfl) (by simp)
  let Q : WalkPicture.{u} T := {
    Dart := {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x}
    pairing := R
    index := P.index ∘ Subtype.val
    closed := by
      intro x
      change T.front (P.index (R.face x).val) = T.back (P.index x.val)
      rw [hRF]
      exact P.closed x.val
    kind := by
      intro x
      change T.kind (P.index (R.face x).val) = T.kind (P.index x.val)
      rw [hRF]
      exact P.kind x.val
    paired := hRM.2
    genusZero := hRG }
  have hret : P.Survives Q :=
    ⟨Subtype.val,Subtype.val_injective,fun _ => rfl,fun x _ => hRF x⟩
  refine ⟨Q,⟨hret⟩,hret.frozenMapped P B hm,?_,?_⟩
  · exact Fintype.card_subtype_lt (x := a) (by
      intro hh
      exact hh (Or.inl ⟨i₀,rfl⟩))
  · change (∑ x : {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x},
        T.weight (P.index x.val)) = ∑ x : P.Dart, T.weight (P.index x)
    apply PictureMap.sum_not_inDipole hF (T.weight ∘ P.index)
    intro i
    change T.weight (P.index i.val.val) + T.weight (P.index (v i)) = 0
    rw [hmap,← B.reverse_eq]
    exact B.opposite_weight _

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FullWalkNormal
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- No adjacent sides are oppositely indexed pieces of the same target cell,
including both the free top occurrences and all genuine frozen cells. -/
def FullyReduced : Prop := ∀ a, P.index (P.pairing.edge a) ≠ T.opposite (P.index a)

/-- Simultaneous normal form for mixed macro walks and literal frozen cells.
Frozen dipoles may be exposed by top surgery or radial switches. The induction
therefore retests all these conditions, and preserves the full elementary
chain, rather than separately asserting that the operations commute. -/
theorem normalize_full (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      P.FrozenMapped B →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
        Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
        Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn hm
      obtain ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩ := P.normalize_radial apex hr
      let hsur := hret.survives
      have hm' := hsur.frozenMapped P B hm
      by_cases hf : P'.FullyReduced
      · exact ⟨P',⟨hsur⟩,hm',hs,hnb,hf,hrad,hc⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hf
        have hop : P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := not_not.mp ha
        have hfree : T.free (T.kind (P'.index a)) = false := by
          cases hb : T.free (T.kind (P'.index a)) with
          | false => rfl
          | true => exact False.elim (hred a hb hop)
        obtain ⟨P₀,⟨hcan⟩,hm₀,hsmall,hchain⟩ := P'.cancel_frozen B hm' a hfree hop
        have hsmall' : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le hsmall
          rw [← hn]
          exact Fintype.card_le_of_injective _ hret.injective
        obtain ⟨Q,⟨hq⟩,hqm,hqs,hqb,hqr,hqd,hqc⟩ := ih _ hsmall' P₀ rfl hm₀
        exact ⟨Q,⟨Survives.trans P hsur (Survives.trans P' hcan hq)⟩,
          hqm,hqs,hqb,hqr,hqd,hqc.trans (hchain.trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl hm
end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.WalkCover
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r q p
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

/-- Literal voltage data for a regular cover of the indexed cell target.
`offset` is the position of a side's initial vertex relative to its cell lift.
These are local edge equations, not a chain-vanishing assumption. -/
structure WalkCellCover (T : WalkCellTarget S C W L V A) (G : Type q) [Group G] where
  voltage : L → G
  voltage_rev : ∀ l, voltage (T.rev l) = (voltage l)⁻¹
  offset : S → G
  offset_opposite : ∀ s, offset (T.opposite s) = offset s * voltage (T.label s)
  free_back : ∀ s t, T.free (T.kind s) = true → T.kind s = T.kind t →
    T.back s = T.back t → offset (T.opposite s) = offset (T.opposite t)

namespace WalkCellCover
variable {T : WalkCellTarget S C W L V A} {G : Type q} [Group G]
  (H : WalkCellCover T G) {B : Type p} [AddCommMonoid B]

lemma offset_opposite_opposite (s : S) : H.offset (T.opposite (T.opposite s)) = H.offset s := by
  rw [H.offset_opposite,H.offset_opposite,T.opposite_label,H.voltage_rev,mul_inv_cancel_right]

def target (weight : G → S → B)
    (hw : ∀ g s, T.free (T.kind s) = true → weight g s + weight g (T.opposite s) = 0) :
    WalkCellTarget (G × S) (G × C) (G × W) (G × L) (G × V) B where
  kind s := (s.1,T.kind s.2)
  free c := T.free c.2
  front s := (s.1 * H.offset s.2,T.front s.2)
  back s := (s.1 * H.offset (T.opposite s.2),T.back s.2)
  vertex x := (x.1,T.vertex x.2)
  label s := (s.1 * H.offset s.2,T.label s.2)
  start l := (l.1,T.start l.2)
  rev l := (l.1 * H.voltage l.2,T.rev l.2)
  rev_rev := by intro l; ext <;> simp [T.rev_rev,H.voltage_rev]
  front_label := by intro s; exact Prod.ext rfl (T.front_label s.2)
  back_label := by
    intro s; apply Prod.ext
    · exact (mul_assoc _ _ _).trans (congrArg (s.1 * ·) (H.offset_opposite s.2).symm)
    · exact T.back_label s.2
  opposite s := (s.1,T.opposite s.2)
  opposite_kind := by intro s; exact Prod.ext rfl (T.opposite_kind s.2)
  opposite_front := by intro s; exact Prod.ext rfl (T.opposite_front s.2)
  opposite_back := by
    intro s; exact Prod.ext (congrArg (s.1 * ·) (H.offset_opposite_opposite s.2)) (T.opposite_back s.2)
  opposite_label := by
    intro s; apply Prod.ext
    · exact (congrArg (s.1 * ·) (H.offset_opposite s.2)).trans (mul_assoc _ _ _).symm
    · exact T.opposite_label s.2
  loopless := by intro s hs he; exact T.loopless s.2 hs (congrArg Prod.snd he)
  simple := by
    intro s t hs hk hf hb
    exact Prod.ext (congrArg (fun q : G × C => q.1) hk)
      (T.simple s.2 t.2 hs (congrArg Prod.snd hk) (congrArg Prod.snd hf) (congrArg Prod.snd hb))
  weight s := weight s.1 s.2
  opposite_weight := by intro s hs; exact hw s.1 s.2 hs

variable (weight : G → S → B)
  (hw : ∀ g s, T.free (T.kind s) = true → weight g s + weight g (T.opposite s) = 0)

def frozenTarget (F : FrozenTarget T)
    (hw' : ∀ g s, weight g s + weight g (T.opposite s) = 0) :
    FrozenTarget (H.target weight hw) where
  next := Equiv.prodCongr (Equiv.refl G) F.next
  reverse := Equiv.prodCongr (Equiv.refl G) F.reverse
  reverse_eq := by intro s; exact Prod.ext rfl (F.reverse_eq s.2)
  reverse_sq := by
    apply Equiv.ext; intro s
    change (s.1,F.reverse (F.reverse s.2)) = (s.1,s.2)
    apply Prod.ext
    · rfl
    · exact Equiv.congr_fun F.reverse_sq s.2
  reverse_next := by intro s; exact Prod.ext rfl (F.reverse_next s.2)
  opposite_cycle := by
    intro s hh
    apply F.opposite_cycle s.2
    exact semiconj_perm_sameCycle (j := (Prod.snd : G × S → S)) (fun _ => rfl) hh
  opposite_weight := by
    intro s
    change weight s.1 s.2 + weight s.1 (F.reverse s.2) = 0
    rw [F.reverse_eq]; exact hw' s.1 s.2

variable (P : WalkPicture.{u} (H.target weight hw))

/-- Forget deck coordinates but not a single dart or face. -/
def forget : WalkPicture.{u} T where
  Dart := P.Dart
  pairing := P.pairing
  index x := (P.index x).2
  closed := by intro x; exact congrArg Prod.snd (P.closed x)
  kind := by intro x; exact congrArg Prod.snd (P.kind x)
  paired := by intro x; exact congrArg Prod.snd (P.paired x)
  genusZero := P.genusZero

lemma deck_face {a b : P.Dart} (hab : P.pairing.face.SameCycle a b) :
    (P.index a).1 = (P.index b).1 :=
  congrArg (fun q : G × C => q.1) (PictureMap.kind_cycle P.kind hab)

lemma forget_simple (hs : P.Simple) : (H.forget weight hw P).Simple := by
  intro a b ha hab he
  apply hs a b ha hab
  apply Prod.ext
  · change (P.index a).1 * H.offset (T.opposite (P.index a).2) =
      (P.index b).1 * H.offset (T.opposite (P.index b).2)
    rw [H.deck_face weight hw P hab]
    congr 1
    exact H.free_back _ _ ha (PictureMap.kind_cycle (H.forget weight hw P).kind hab) he
  · exact he

lemma forget_noBigon (hs : P.NoBigon) : (H.forget weight hw P).NoBigon := hs

lemma forget_fullyReduced (hs : P.FullyReduced) : (H.forget weight hw P).FullyReduced := by
  intro a he
  apply hs a
  apply Prod.ext
  · have hp := congrArg Prod.fst (P.paired a)
    change (P.index (P.pairing.edge a)).1 * H.offset (P.index (P.pairing.edge a)).2 =
      ((P.index a).1 * H.offset (P.index a).2) * H.voltage (T.label (P.index a).2) at hp
    change (P.index (P.pairing.edge a)).2 = T.opposite (P.index a).2 at he
    rw [he,H.offset_opposite,mul_assoc] at hp
    exact mul_right_cancel hp
  · exact he

lemma forget_radialInjective (apex : V → Bool)
    (hs : P.RadialInjective (apex ∘ Prod.snd)) :
    (H.forget weight hw P).RadialInjective apex := by
  intro a b ha hab he
  apply hs a b ha hab
  apply Prod.ext
  · have hv := sameCycle_le_of_apply
      (s := Setoid.ker (fun x : P.Dart => (H.target weight hw).start ((H.target weight hw).label (P.index x))))
      (fun x => (P.respects.1 x).symm) hab
    exact congrArg (fun q : G × V => q.1) hv
  · exact he

lemma forget_frozenMapped (F : FrozenTarget T)
    (hw' : ∀ g s, weight g s + weight g (T.opposite s) = 0)
    (hm : P.FrozenMapped (H.frozenTarget weight hw F hw')) :
    (H.forget weight hw P).FrozenMapped F := by
  constructor
  · intro x; exact congrArg Prod.snd (hm.commute x)
  · intro x y hxy he
    apply hm.injective hxy
    apply Prod.ext
    · exact H.deck_face weight hw P (semiconj_perm_sameCycle (j := (Subtype.val : P.FrozenDart → P.Dart)) (fun _ => rfl) hxy)
    · exact he

end WalkCellCover
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ProtectedNormal
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- A protected indexed side has no oppositely indexed side anywhere in the
input. A single oriented exterior polygon satisfies this condition literally. -/
def Unopposed (keep : S → Prop) : Prop :=
  ∀ x y : P.Dart, keep (P.index x) → P.index y ≠ T.opposite (P.index x)

structure Preserves (keep : S → Prop) (Q : WalkPicture.{u} T) extends P.Survives Q where
  complete : ∀ x, keep (P.index x) → ∃ y, toSurvives.map y = x

variable {P}
def Preserves.trans {Q R : WalkPicture.{u} T} {keep : S → Prop}
    (hPQ : P.Preserves keep Q) (hQR : Q.Preserves keep R) : P.Preserves keep R := by
  refine ⟨Survives.trans P hPQ.toSurvives hQR.toSurvives,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hPQ.complete x hx
  obtain ⟨z,hz⟩ := hQR.complete y (by rw [hPQ.index,hy]; exact hx)
  exact ⟨z,by change hPQ.map (hQR.map z) = x; rw [hz,hy]⟩

lemma Survives.unopposed {Q : WalkPicture.{u} T} {keep : S → Prop}
    (hPQ : P.Survives Q) (h : P.Unopposed keep) : Q.Unopposed keep := by
  intro x y hx hy
  apply h (hPQ.map x) (hPQ.map y)
  · rwa [← hPQ.index]
  · rw [← hPQ.index,← hPQ.index]
    exact hy

variable (P)
lemma cancel_frozen_protected (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (keep : S → Prop) (hu : P.Unopposed keep)
    (a : P.Dart) (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a)) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
      Fintype.card Q.Dart < Fintype.card P.Dart ∧ Q.chain = P.chain := by
  let a' : P.FrozenDart := ⟨a,ha⟩
  let I := {x : P.FrozenDart // P.frozenFace.SameCycle a' x}
  obtain ⟨q,v,hF,hv,hmap⟩ := P.frozen_opposite_faces B hm a (P.pairing.edge a) ha hop
  let i₀ : I := ⟨a',SameCycle.rfl⟩
  obtain ⟨R,hRG,hRM,hRF,hRC,hRW,hRchain⟩ := P.pairing.cancel_mapped_dipole hF i₀ hv.symm
    P.respects P.genusZero T.rev_rev
    (fun i => by change T.label (P.index (v i)) = _; rw [hmap,T.opposite_label]; rfl)
    (fun _ : P.Dart => (0 : ℤ)) (fun _ => rfl) (by simp)
  let Q : WalkPicture.{u} T := {
    Dart := {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x}
    pairing := R
    index := P.index ∘ Subtype.val
    closed := by
      intro x
      change T.front (P.index (R.face x).val) = T.back (P.index x.val)
      rw [hRF]
      exact P.closed x.val
    kind := by
      intro x
      change T.kind (P.index (R.face x).val) = T.kind (P.index x.val)
      rw [hRF]
      exact P.kind x.val
    paired := hRM.2
    genusZero := hRG }
  have hret : P.Preserves keep Q := {
    map := Subtype.val
    injective := Subtype.val_injective
    index := fun _ => rfl
    face := fun x _ => hRF x
    complete := by
      intro x hx
      refine ⟨⟨x,?_⟩,rfl⟩
      rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · subst x
        exact hu i.val.val (v i) hx (hmap i)
      · subst x
        apply hu (v i) i.val.val hx
        rw [hmap,← B.reverse_eq,← B.reverse_eq]
        have h := congrArg (fun p : Perm S => p (P.index i.val.val)) B.reverse_sq
        exact h.symm }
  refine ⟨Q,⟨hret⟩,hret.toSurvives.frozenMapped P B hm,?_,?_⟩
  · exact Fintype.card_subtype_lt (x := a) (by
      intro hh
      exact hh (Or.inl ⟨i₀,rfl⟩))
  · change (∑ x : {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x},
        T.weight (P.index x.val)) = ∑ x : P.Dart, T.weight (P.index x)
    apply PictureMap.sum_not_inDipole hF (T.weight ∘ P.index)
    intro i
    change T.weight (P.index i.val.val) + T.weight (P.index (v i)) = 0
    rw [hmap,← B.reverse_eq]
    exact B.opposite_weight _

/-- Relative mixed normal form. Every protected frozen side, with its exact
cyclic successor and index, survives. In particular the operation does not
turn an exterior null-word into a fictitious target relator. -/
theorem normalize_protected (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (keep : S → Prop) (hk : ∀ s, keep s → T.free (T.kind s) = false)
    (hu : P.Unopposed keep) (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      P.FrozenMapped B → P.Unopposed keep →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
        Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
        Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn hm hu
      obtain ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩ := P.normalize_radial apex hr
      let hsur : P.Preserves keep P' :=
        ⟨hret.survives,fun x hx => hret.complete x (hk _ hx)⟩
      have hm' := hsur.toSurvives.frozenMapped P B hm
      have hu' := hsur.toSurvives.unopposed hu
      by_cases hf : P'.FullyReduced
      · exact ⟨P',⟨hsur⟩,hm',hs,hnb,hf,hrad,hc⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hf
        have hop : P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := not_not.mp ha
        have hfree : T.free (T.kind (P'.index a)) = false := by
          cases hb : T.free (T.kind (P'.index a)) with
          | false => rfl
          | true => exact False.elim (hred a hb hop)
        obtain ⟨P₀,⟨hcan⟩,hm₀,hsmall,hchain⟩ := P'.cancel_frozen_protected B hm' keep hu' a hfree hop
        have hsmall' : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le hsmall
          rw [← hn]
          exact Fintype.card_le_of_injective _ hret.injective
        obtain ⟨Q,⟨hq⟩,hqm,hqs,hqb,hqr,hqd,hqc⟩ :=
          ih _ hsmall' P₀ rfl hm₀ (hcan.toSurvives.unopposed hu')
        exact ⟨Q,⟨hsur.trans (hcan.trans hq)⟩,hqm,hqs,hqb,hqr,hqd,hqc.trans (hchain.trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl hm hu

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ExteriorTarget
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkCellTarget
variable (T : WalkCellTarget S C W L V A)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → L)
  (closed : ∀ i, T.start (word (finRotate ell i)) = T.start (T.rev (word i)))

/-- The outside word is an arbitrary closed edge path, not an attaching word
of a cell of the target. Its second orientation is solely bookkeeping. -/
def exteriorBoundary : PolygonTarget.Boundary Unit L V where
  size := fun _ => ell
  positive := fun _ => hell
  label := fun _ => word
  start := T.start
  rev := T.rev
  inv := T.rev_rev
  closed := fun _ => closed

abbrev ExteriorSide := (T.exteriorBoundary ell hell word closed).Side

/-- Enlarge the indexing types by one protected exterior polygon. Only the
original target's free cone-walk cells may be split. All added side weights
are zero, so the chain is exactly the interior cellular chain. -/
def withExterior : WalkCellTarget (S ⊕ T.ExteriorSide ell hell word closed)
    (C ⊕ Unit) (W ⊕ V) L V A where
  kind := Sum.elim (Sum.inl ∘ T.kind) (fun _ => .inr ())
  free := Sum.elim T.free (fun _ => false)
  front := Sum.elim (Sum.inl ∘ T.front)
    (fun s => .inr (T.start ((T.exteriorBoundary ell hell word closed).sideLabel s)))
  back := Sum.elim (Sum.inl ∘ T.back)
    (fun s => .inr (T.start (T.rev ((T.exteriorBoundary ell hell word closed).sideLabel s))))
  vertex := Sum.elim T.vertex id
  label := Sum.elim T.label (T.exteriorBoundary ell hell word closed).sideLabel
  start := T.start
  rev := T.rev
  rev_rev := T.rev_rev
  front_label := by rintro (s | s); exact T.front_label s; rfl
  back_label := by rintro (s | s); exact T.back_label s; rfl
  opposite := Sum.map T.opposite (T.exteriorBoundary ell hell word closed).opposite
  opposite_kind := by rintro (s | s); exact congrArg Sum.inl (T.opposite_kind s); rfl
  opposite_front := by
    rintro (s | s)
    · exact congrArg Sum.inl (T.opposite_front s)
    · exact congrArg Sum.inr (congrArg T.start ((T.exteriorBoundary ell hell word closed).edge_opposite s))
  opposite_back := by
    rintro (s | s)
    · exact congrArg Sum.inl (T.opposite_back s)
    · dsimp only [Sum.map_inr,Sum.elim_inr]
      rw [(T.exteriorBoundary ell hell word closed).edge_opposite]
      exact congrArg Sum.inr (congrArg T.start (T.rev_rev _))
  opposite_label := by
    rintro (s | s)
    · exact T.opposite_label s
    · exact (T.exteriorBoundary ell hell word closed).edge_opposite s
  loopless := by
    rintro (s | s) h
    · exact Sum.inl_injective.ne (T.loopless s h)
    · cases h
  simple := by
    rintro (s | s) (t | t) h hk hf hb
    · exact congrArg Sum.inl (T.simple s t h (Sum.inl.inj hk) (Sum.inl.inj hf) (Sum.inl.inj hb))
    · cases hk
    · cases h
    · cases h
  weight := Sum.elim T.weight (fun _ => 0)
  opposite_weight := by
    rintro (s | s) h
    · exact T.opposite_weight s h
    · cases h

variable (B : FrozenTarget T)
def exteriorFrozen : FrozenTarget (T.withExterior ell hell word closed) where
  next := Equiv.sumCongr B.next (T.exteriorBoundary ell hell word closed).next
  reverse := Equiv.sumCongr B.reverse (T.exteriorBoundary ell hell word closed).opposite
  reverse_eq := by rintro (s | s); exact congrArg Sum.inl (B.reverse_eq s); rfl
  reverse_sq := by
    apply Equiv.ext
    rintro (s | s)
    · have h := congrArg (fun p : Perm S => p s) B.reverse_sq
      exact congrArg Sum.inl h
    · have h := congrArg (fun p : Perm (T.ExteriorSide ell hell word closed) => p s)
        (T.exteriorBoundary ell hell word closed).opposite_sq
      exact congrArg Sum.inr h
  reverse_next := by
    rintro (s | s)
    · exact congrArg Sum.inl (B.reverse_next s)
    · exact congrArg Sum.inr ((T.exteriorBoundary ell hell word closed).reverse_next s)
  opposite_cycle := by
    let F : S ⊕ T.ExteriorSide ell hell word closed → Quotient (SameCycle.setoid B.next) ⊕ Bool :=
      Sum.elim (Sum.inl ∘ Quotient.mk _) (fun s => .inr s.2.1)
    have hf : ∀ s, F ((Equiv.sumCongr B.next (T.exteriorBoundary ell hell word closed).next) s) = F s := by
      rintro (s | s)
      · exact congrArg Sum.inl (Quotient.sound (SameCycle.rfl (f := B.next) (x := s)).apply_left)
      · rfl
    rintro (s | ⟨a,b,i⟩) h
    · have he := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid B.next) ⊕ Bool))) hf h)
      exact B.opposite_cycle s (Quotient.exact (Sum.inl.inj he))
    · have he := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid B.next) ⊕ Bool))) hf h)
      cases b <;> cases (Sum.inr.inj he)
  opposite_weight := by
    rintro (s | s)
    · exact B.opposite_weight s
    · exact add_zero _

/-- Protect precisely the added exterior sides. -/
def isExterior : S ⊕ T.ExteriorSide ell hell word closed → Prop := Sum.elim (fun _ => False) (fun _ => True)

lemma exterior_frozen (s) (hs : T.isExterior ell hell word closed s) :
    (T.withExterior ell hell word closed).free ((T.withExterior ell hell word closed).kind s) = false := by
  rcases s with s | s
  · exact False.elim hs
  · rfl

lemma exterior_unopposed (P : WalkPicture.{u} (T.withExterior ell hell word closed))
    (hp : ∀ x s, P.index x = .inr s → s.2.1 = true) :
    P.Unopposed (T.isExterior ell hell word closed) := by
  intro x y hx he
  cases hxi : P.index x with
  | inl s => rw [hxi] at hx; exact hx
  | inr s =>
    have hs := hp x s hxi
    rw [hxi] at he
    change P.index y = .inr ((T.exteriorBoundary ell hell word closed).opposite s) at he
    have ht := hp y _ he
    change (!s.2.1) = true at ht
    rw [hs] at ht
    cases ht

/-- Normalization with the literal outside word preserved side-for-side. -/
theorem normalize_exterior (P : WalkPicture.{u} (T.withExterior ell hell word closed))
    (hm : P.FrozenMapped (T.exteriorFrozen ell hell word closed B))
    (hp : ∀ x s, P.index x = .inr s → s.2.1 = true)
    (apex : V → Bool)
    (hr : ∀ l, apex (T.start l) = true → apex (T.start (T.rev l)) = false) :
    ∃ Q : WalkPicture.{u} (T.withExterior ell hell word closed),
      Nonempty (P.Preserves (T.isExterior ell hell word closed) Q) ∧
      Q.FrozenMapped (T.exteriorFrozen ell hell word closed B) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  exact P.normalize_protected _ hm _ (T.exterior_frozen ell hell word closed)
    (T.exterior_unopposed ell hell word closed P hp) apex (fun s => hr _)

end WalkCellTarget
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BoundaryLift
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

/-- A literal boundary can be pulled back through an injective survival map,
provided every one of its sides survives and its successor is retained. -/
lemma IsBoundary.pullback_surviving {D E : Type*} [DecidableEq D] [DecidableEq E]
    {p : Perm D} {q : Perm E} {xs : List D} (h : IsBoundary p xs)
    (j : E → D) (hj : Function.Injective j)
    (hcomplete : ∀ x ∈ xs, ∃ y, j y = x)
    (hface : ∀ y, j y ∈ xs → j (q y) = p (j y)) :
    ∃ ys : List E, IsBoundary q ys ∧ ys.map j = xs := by
  let k : {x : D // x ∈ xs} → E := fun x => Classical.choose (hcomplete x.val x.property)
  have hk : ∀ x, j (k x) = x.val := fun x => Classical.choose_spec (hcomplete x.val x.property)
  let ys := xs.attach.map k
  have he : ys.map j = xs := by
    dsimp only [ys]
    rw [List.map_map]
    have hc : j ∘ k = Subtype.val := funext hk
    rw [hc,List.attach_map_subtype_val]
  refine ⟨ys,⟨?_,?_⟩,he⟩
  · exact List.Nodup.of_map j (he ▸ h.nodup)
  · intro y hy
    have hx : j y ∈ xs := he ▸ List.mem_map_of_mem hy
    apply hj
    rw [hface y hx,h.turn _ hx,← he,formPerm_map_apply j hj]

namespace WalkPicture
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A] {T : WalkCellTarget S C W L V A}
  {P Q : WalkPicture.{u} T} {keep : S → Prop}

/-- Protected-boundary normalization retains the EXACT enumerated word, not
merely its conjugacy class or its image in the presented group. -/
theorem Preserves.boundary (hPQ : P.Preserves keep Q)
    (hk : ∀ s, keep s → T.free (T.kind s) = false)
    (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hs : ∀ x, keep (P.index x) ↔ x ∈ xs) :
    ∃ ys : List Q.Dart, IsBoundary Q.pairing.face ys ∧
      ys.map hPQ.map = xs ∧
      ys.map (T.label ∘ Q.index) = xs.map (T.label ∘ P.index) ∧
      ∀ y, keep (Q.index y) ↔ y ∈ ys := by
  obtain ⟨ys,hy,he⟩ := hx.pullback_surviving hPQ.map hPQ.injective
    (fun x hx => hPQ.complete x ((hs x).mpr hx)) (by
      intro y hy
      apply hPQ.face
      rw [hPQ.index]
      exact hk _ ((hs _).mpr hy))
  refine ⟨ys,hy,he,?_,?_⟩
  · rw [← he,List.map_map]
    apply List.map_congr_left
    intro y _
    exact congrArg T.label (hPQ.index y)
  · intro y
    rw [hPQ.index,hs,← he]
    exact List.mem_map_of_injective hPQ.injective

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedBoundaryPullback
section
namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S : Type*} [DecidableEq D] [DecidableEq S]

/-- An indexed face map pulls back a complete target polygon to exactly one
source face, without any injectivity assumption on target letter labels. -/
theorem IndexedFaceMap.pullback_boundary {f : Perm D} {t : Perm S} {j : D → S}
    (h : IndexedFaceMap f t j) (a : D) {ys : List S}
    (ht : IsBoundary t ys) (ha : j a ∈ ys) :
    ∃ xs : List D, IsBoundary f xs ∧ a ∈ xs ∧ xs.map j = ys := by
  let p : D → Prop := fun x => f.SameCycle a x
  have hp : ∀ x, p (f x) ↔ p x := by
    intro x
    exact ⟨fun h => h.trans SameCycle.rfl.apply_right.symm,
      fun h => h.trans SameCycle.rfl.apply_right⟩
  let q := f.subtypePerm hp
  let jj : {x // p x} → S := fun x => j x.val
  have hj : Function.Injective jj := by
    intro x y he
    apply Subtype.ext
    exact h.injective (x.property.symm.trans y.property) he
  obtain ⟨zs,hzs,hzm⟩ := ht.pullback_surviving jj hj (by
    intro s hs
    obtain ⟨x,hx,he⟩ := h.orbit_surjective a (ht.sameCycle ha hs)
    exact ⟨⟨x,hx⟩,he⟩) (q := q) (by intro x _; exact h.commute x.val)
  refine ⟨zs.map Subtype.val,?_,?_,?_⟩
  · exact hzs.map Subtype.val Subtype.val_injective (fun _ => rfl)
  · have hm : j a ∈ zs.map jj := hzm.symm ▸ ha
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have hxa : x.val = a := h.injective x.property.symm he
    exact hxa ▸ List.mem_map_of_mem (f := Subtype.val) hx
  · simpa only [List.map_map,jj,Function.comp_def] using hzm

end HyperbolicObstruction.PictureSwitch
end

end OAI
end
