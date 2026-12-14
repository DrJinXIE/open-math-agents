-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0172
import Mathlib.Data.Finset.Preimage
import OAI.Fused.B0035a

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsEncoding
section
/-! # The bounded numeric alphabet of simultaneous map records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

/-- A zero parent field at the root and the one-based parent port elsewhere. -/
def parentField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective ht.distances v h) + 1

/-- The exact eight coordinates recorded once at each vertex. -/
def vertexField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : VertexField → ℕ
  | .distance => c.distance v
  | .parentPort => M.parentField ht v
  | .subtreeSize => c.size v
  | .preorderName => c.name v
  | .subtreeEdges => c.edges v
  | .subtreeFaces => c.faces v
  | .removalRound => (c.patch v).1
  | .patchName => (c.patch v).2

/-- The three fields at a slot, with the all-zero report on unused positions. -/
def portField (v : V) (i : Fin 4) : PortField → ℕ :=
  let z := slotFace M.graph M.slots c.name c.face v i
  fun f => match f with
    | .minimumVertex => z.1
    | .minimumPort => z.2.1
    | .forwardDistance => z.2.2

theorem vertexField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : VertexField) :
    M.vertexField h.tree v i ≤ 4*N := by
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  have hkey (w : V) : c.name w ≤ N := (h.tree.name_le_card w).trans hcard
  have hpatch := patchRecord_le ⟨c.name,h.tree.name_injective⟩ _ hkey h.patches (Finset.mem_univ v)
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  cases i with
  | distance => exact (h.tree.distance_lt_card M.connected v).le.trans (by omega)
  | parentPort =>
    change M.parentField h.tree v ≤ _
    unfold parentField
    split
    · omega
    · rename_i hn
      have hslot := (M.num v (canonicalParentPort M.graph M.slotNat M.slotNat_injective h.tree.distances v hn)).isLt
      change (M.num v _).val + 1 ≤ _
      have := M.degree v
      omega
  | subtreeSize => exact (subtreeSize_le_card hd h.tree.sizes v).trans (by omega)
  | preorderName => exact (hkey v).trans (by omega)
  | subtreeEdges =>
    exact (edgeTotal_le_card M.graph hd h.edges v).trans
        ((card_edges_le M.graph hcard M.degree).trans (by omega))
  | subtreeFaces =>
    exact (rawFaceTotal_le_card M.graph _ hd h.faces v).trans
        (card_ports_le M.graph hcard M.degree)
  | removalRound => exact hpatch.1.trans (by omega)
  | patchName => exact hpatch.2.trans (by omega)

theorem portField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : Fin 4)
    (j : PortField) : M.portField (c := c) v i j ≤ 4*N := by
  classical
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
    cases j with
    | minimumVertex =>
      simp only [portField, slotFace_port, dartCode]
      exact (h.tree.name_le_card _).trans (by omega)
    | minimumPort =>
      simp only [portField, slotFace_port, dartCode]
      have := (M.slots _ ⟨(c.face p.val).1,rfl⟩).isLt
      omega
    | forwardDistance =>
      simp only [portField, slotFace_port]
      exact faceDistance_le _ hcard M.degree _ h.face _
  · cases j <;> simp [portField, slotFace_none _ _ _ _ _ _ hi]

/-- The type is copied at each walk endpoint. Vacant slots carry no direction. -/
def paddedDirection (θ : MapType) (i : Fin 4) : Option Bool :=
  if h : i.val < θ.degree.val then some (θ.direction ⟨i.val,h⟩) else none

/-- Pack the record into the single polynomial-size alphabet used at all maps. -/
def encodeBase (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) : BaseAlphabet N :=
  ((M.typeAt v).root, paddedDirection (M.typeAt v), fun f => match f with
    | .inl s => ⟨M.vertexField h.tree v s, Nat.lt_succ_of_le (M.vertexField_le hN h v s)⟩
    | .inr (i,j) => ⟨M.portField (c := c) v i j, Nat.lt_succ_of_le (M.portField_le hN h v i j)⟩)

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsViews
section
/-! # Uniform type and edge tables for port-walk certificates

At each vertex a test reads its complete claimed view. Every occupied slot
compares its suffix with the truncated view at its opposite endpoint.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph
open PlanarCertSize
open RootedMap (paddedDirection)

namespace MapLabels

variable {N : ℕ}

def vertexVal (b : BaseAlphabet N) (f : VertexField) : ℕ := (b.2.2 (.inl f)).val
def portVal (b : BaseAlphabet N) (i : Fin 4) (f : PortField) : ℕ := (b.2.2 (.inr (i,f))).val

end MapLabels

namespace PortView

def center {A : Type*} : (r : ℕ) → PortView A r → A
  | 0, z => z
  | _+1, z => z.1

def shorten {A : Type*} : {r s : ℕ} → (s ≤ r) → PortView A r → PortView A s
  | 0, 0, _, z => z
  | r+1, s, h, z => if h' : s ≤ r then shorten h' (truncate r z)
      else cast (congrArg (PortView A) (by omega : r+1 = s)) z

variable {A : Type*}
variable {V E : Type*} {G : PortGraph V E} (num : G.FourPortNumbering) (b : V → A)

theorem center_actual (r : ℕ) (v : V) : center r (actual num b r v) = b v := by
  cases r <;> rfl

theorem shorten_actual {r s : ℕ} (h : s ≤ r) (v : V) :
    shorten h (actual num b r v) = actual num b s v := by
  induction r generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ r ih =>
    unfold shorten
    split
    · rename_i hs
      have trunc : ∀ (n : ℕ) (x : V), truncate n (actual num b (n+1) x) = actual num b n x := by
        intro n
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih' =>
          intro x
          apply Prod.ext
          · rfl
          funext i
          simp only [actual, truncate, Option.map_map]
          cases G.portStep num x i with
          | none => rfl
          | some w => exact congrArg (fun t => some (w.2,t)) (ih' w.1)
      rw [trunc, ih hs]
    · obtain rfl : s = r + 1 := by omega
      rfl

end PortView

/-- A local verifier is one vertex predicate and one predicate per ordered
pair of port positions, independent of the underlying map. -/
structure MapLabelTests (A : Type*) where
  vertex : MapType → A → Prop
  edge : Fin 4 → Fin 4 → A → A → Prop

namespace MapLabelTests

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (T : MapLabelTests A) (M : RootedMap V E)

/-- Evaluate the same two tables on a presentation of a rooted map. -/
def Pass (z : V → A) : Prop :=
  (∀ v, T.vertex (M.typeAt v) (z v)) ∧
    ∀ e, T.edge (M.slots _ ⟨(e,false),rfl⟩) (M.slots _ ⟨(e,true),rfl⟩)
      (z (M.graph.tail e)) (z (M.graph.head e))

/-- Adjoin the exact local consistency checks for a view of positive radius. -/
def views {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop) :
    MapLabelTests (PortView (BaseAlphabet N) (r+1)) where
  vertex θ z := valid z ∧ z.1.1 = θ.root ∧ z.1.2.1 = paddedDirection θ ∧
    ∀ i : Fin 4, θ.degree.val ≤ i.val → z.2 i = none
  edge i j z w := z.2 i = some (j, PortView.truncate r w) ∧
    w.2 j = some (i, PortView.truncate r z)

private theorem slot_exists (v : V) (i : Fin 4) :
    (∃ p, M.slots v p = i) ↔ i.val < (M.typeAt v).degree.val := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (M.num v p).isLt
  · intro h
    refine ⟨(M.num v).symm ⟨i.val,h⟩, Fin.ext ?_⟩
    change ((M.num v) ((M.num v).symm _) : ℕ) = _
    simp

/-- Passing the two finite tables forces every label to be the true walk view
of its own base fields. Conversely genuine views pass exactly when their types
and local predicates do. -/
theorem pass_views_iff {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop)
    (z : V → PortView (BaseAlphabet N) (r+1)) :
    (views r valid).Pass M z ↔
      z = PortView.actual M.slots (fun v => (z v).1) (r+1) ∧
      ∀ v, valid (z v) ∧ (z v).1.1 = (M.typeAt v).root ∧
        (z v).1.2.1 = paddedDirection (M.typeAt v) := by
  let b := fun v => (z v).1
  have loc := PortView.localTests_iff_vertex_edge M.slots b (r+1) z
  rw [← PortView.localTests_iff, loc]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨⟨fun v => ⟨rfl,fun i hi => (hv v).2.2.2 i
      (Nat.le_of_not_gt (fun h => hi ((slot_exists M v i).mpr h)))⟩, he⟩,
      fun v => ⟨(hv v).1,(hv v).2.1,(hv v).2.2.1⟩⟩
  · rintro ⟨⟨hv,he⟩,ht⟩
    refine ⟨fun v => ⟨(ht v).1,(ht v).2.1,(ht v).2.2,fun i hi => ?_⟩,he⟩
    exact (hv v).2 i (fun h => (Nat.not_lt_of_ge hi) ((slot_exists M v i).mp h))

end MapLabelTests
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsTreeDistance
section
/-! # Radius-one distance and parent-port tests -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- An occupied departure slot leads to a closer reported distance. -/
def closerSlot (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Prop :=
  ∃ j a, z.2 i = some (j,a) ∧ vertexVal a .distance < vertexVal z.1 .distance

def distanceParentTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (vertexVal z.1 .distance = 0 ↔ z.1.1 = true) ∧
  (∀ i j a, z.2 i = some (j,a) → vertexVal z.1 .distance ≤ vertexVal a .distance + 1) ∧
  (if z.1.1 then vertexVal z.1 .parentPort = 0 else
    ∃ i, closerSlot z i ∧ vertexVal z.1 .parentPort = i.val + 1 ∧
      ∀ k, closerSlot z k → i ≤ k)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) (b : V → BaseAlphabet N)

theorem treeView_port {v : V} (p : M.graph.Port v) :
    (PortView.actual M.slots b 1 v).2 (M.slots v p) =
      some (M.slots _ (reversePort M.graph p), b (otherEnd M.graph p)) := by
  simp only [PortView.actual, portStep_port, Option.map_some]
  rfl

theorem treeView_slot {v : V} {i j : Fin 4} {a : BaseAlphabet N}
    (h : (PortView.actual M.slots b 1 v).2 i = some (j,a)) :
    ∃ p : M.graph.Port v, M.slots v p = i ∧ M.slots _ (reversePort M.graph p) = j ∧
      b (otherEnd M.graph p) = a := by
  classical
  by_cases hi : ∃ p : M.graph.Port v, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    rw [treeView_port] at h
    exact ⟨p,rfl, congrArg Prod.fst (Option.some.inj h), congrArg Prod.snd (Option.some.inj h)⟩
  · simp [PortView.actual, portStep_missing _ _ _ _ hi] at h

private theorem closerSlot_port {v : V} (p : M.graph.Port v) :
    closerSlot (PortView.actual M.slots b 1 v) (M.slots v p) ↔
      vertexVal (b (otherEnd M.graph p)) .distance < vertexVal (b v) .distance := by
  constructor
  · rintro ⟨j,a,h,ha⟩
    rw [treeView_port] at h
    obtain rfl : b (otherEnd M.graph p) = a := congrArg Prod.snd (Option.some.inj h)
    exact ha
  · exact fun h => ⟨_,_,treeView_port M b p,h⟩

private theorem port_of_adjacency {v w : V} (h : (underlying M.graph.tail M.graph.head).Adj v w) :
    ∃ p : M.graph.Port v, otherEnd M.graph p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e,false),ht⟩,hh⟩
  · exact ⟨⟨(e,true),ht⟩,hh⟩

private theorem adjacency_of_port {v : V} (p : M.graph.Port v) (hne : v ≠ otherEnd M.graph p) :
    (underlying M.graph.tail M.graph.head).Adj v (otherEnd M.graph p) := by
  obtain ⟨⟨e, s⟩, rfl⟩ := p
  exact ⟨hne,e,by cases s <;> simp [otherEnd, PortGraph.vertex]⟩

@[reducible] def parentCode (d : V → ℕ)
    (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h) + 1

theorem distanceParentTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, distanceParentTest (PortView.actual M.slots b 1 v)) ↔
      ∃ hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root
        (fun v => vertexVal (b v) .distance),
        ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v := by
  classical
  have hr (v : V) : (b v).1 = decide (v = M.root) := hroot v
  let d := fun v => vertexVal (b v) .distance
  constructor
  · intro h
    have zero (v : V) : d v = 0 ↔ v = M.root := by
      simpa [d,hr] using (show vertexVal (b v) .distance = 0 ↔ (b v).1 = true from (h v).1)
    have step {v w : V} (adj : (underlying M.graph.tail M.graph.head).Adj v w) : d v ≤ d w + 1 := by
      obtain ⟨p,rfl⟩ := port_of_adjacency M adj
      exact (h v).2.1 _ _ _ (treeView_port M b p)
    have select (v : V) (hv : v ≠ M.root) : ∃ p : M.graph.Port v,
        IsParentPort M.graph M.slotNat d v p ∧ vertexVal (b v) .parentPort = M.slotNat v p + 1 := by
      have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      rw [hr,decide_eq_false hv] at hc
      obtain ⟨i,⟨j,a,hij,hlt⟩, hcode, hmin⟩ := hc
      obtain ⟨p,rfl,-,rfl⟩ := treeView_slot M b hij
      exact ⟨p,⟨hlt,fun q hq => hmin _ ((closerSlot_port M b q).mpr hq)⟩, hcode⟩
    have hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d :=
      ⟨zero,fun ⦃_ _⦄ h => step h,fun v hv => by
        obtain ⟨p,⟨hlt,-⟩,-⟩ := select v hv
        exact ⟨_,adjacency_of_port M p (fun e => (ne_of_lt hlt) (congrArg d e.symm)),hlt⟩⟩
    refine ⟨hd, fun v => ?_⟩
    by_cases hv : v = M.root
    · have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      simpa [parentCode,hr,hv,PortView.actual] using hc
    · obtain ⟨p,hp,hc⟩ := select v hv
      rw [eq_canonicalParentPort _ _ _ hd _ hv p hp] at hc
      simpa [parentCode,hv] using hc
  · rintro ⟨hd,hp⟩ v
    refine ⟨?_,?_,?_⟩
    · change vertexVal (b v) .distance = 0 ↔ (b v).1 = true
      simpa [hr] using hd.zero v
    · intro i j a hij
      obtain ⟨p,-,-,rfl⟩ := treeView_slot M b hij
      by_cases he : v = otherEnd M.graph p
      · change d v ≤ d (otherEnd M.graph p) + 1
        rw [← he]
        omega
      · exact hd.step (adjacency_of_port M p he)
    · change (if (b v).1 then _ else _)
      rw [hr]
      split
      · rename_i hv
        have he : v = M.root := of_decide_eq_true hv
        simpa [parentCode,he,PortView.actual] using hp v
      · rename_i hv
        have he : v ≠ M.root := by simpa using hv
        let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v he
        have hs := canonicalParentPort_spec M.graph M.slotNat M.slotNat_injective hd v he
        refine ⟨M.slots v p,(closerSlot_port M b p).mpr hs.1,?_,?_⟩
        · change vertexVal (b v) .parentPort = M.slotNat v p + 1
          simpa [parentCode,he,p] using hp v
        · rintro k ⟨j,a,hka,hlt⟩
          obtain ⟨q,rfl,-,rfl⟩ := treeView_slot M b hka
          exact hs.2 q hlt

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsTreeChildren
section
/-! # Reading children from the two port numbers on a wire -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize PortView
open scoped Classical

/-- The arrival slot belongs to a tree child precisely when the child designates it as its parent. -/
def childAt {N : ℕ} (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Option (BaseAlphabet N) :=
  (z.2 i).bind fun (j,w) => if vertexVal w .parentPort = j.val+1 then some w else none

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

theorem portStep_reverse {v w : V} {i j : Fin 4}
    (h : M.graph.portStep M.slots v i = some (w,j)) : M.graph.portStep M.slots w j = some (v,i) := by
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hi
    rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    cases s <;> exact M.graph.portStep_port M.slots _
  · rw [portStep_missing _ _ _ _ hi] at h
    contradiction

variable {N : ℕ} (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (fun v => vertexVal (b v) .distance))
  (hp : ∀ v, vertexVal (b v) .parentPort = if h : v=M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h)+1)

private theorem childAt_iff_step (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧ vertexVal (b w) .parentPort = j.val+1 ∧ b w=a := by
  cases he : M.graph.portStep M.slots v i with
  | none => simp [childAt, actual, he]
  | some p =>
    rcases p with ⟨w,j⟩
    by_cases eq : vertexVal (b w) .parentPort = j.val + 1 <;> simp [childAt, actual, he, eq]

include hp in
/-- Slots accepted by the local parent test recover exactly the children in the canonical
tree, retaining their parent's port order. -/
theorem childAt_actual_iff (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w ∈ treeChildren M.root (canonicalParent M.graph M.slotNat M.slotNat_injective hd) v,
        canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd w = i.val ∧ b w = a := by
  rw [childAt_iff_step]
  constructor
  · rintro ⟨w,j,he,hj,rfl⟩
    have hn : w ≠ M.root := by
      rintro rfl
      simp [hp] at hj
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hj' : M.slots w p = j := Fin.ext (by
      rw [hp, dite_eq_right hn] at hj
      exact Nat.add_right_cancel hj)
    have hrev := portStep_reverse M he
    rw [← hj', portStep_port, Option.some.injEq, Prod.mk.injEq] at hrev
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn,
      (canonicalParent_eq_otherEnd _ _ _ hd w hn).trans hrev.1⟩,
      (canonicalSiblingSlot_eq _ _ _ hd w hn).trans (congrArg Fin.val hrev.2), rfl⟩
  · rintro ⟨w,hw,hs,rfl⟩
    obtain ⟨hn, hv⟩ := (Finset.mem_filter.mp hw).2
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hdst : otherEnd M.graph p = v := (canonicalParent_eq_otherEnd _ _ _ hd w hn).symm.trans hv
    have hslot : M.slots _ (reversePort M.graph p) = i :=
      Fin.ext ((canonicalSiblingSlot_eq _ _ _ hd w hn).symm.trans hs)
    have he := M.graph.portStep_port M.slots p
    change M.graph.portStep M.slots w (M.slots w p) =
      some (otherEnd M.graph p, M.slots _ (reversePort M.graph p)) at he
    rw [hslot, hdst] at he
    exact ⟨w, M.slots w p, portStep_reverse M he, (hp w).trans (dite_eq_right hn), rfl⟩

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsFace
section
/-! # Uniform one-edge tests for the face records

The proposed minimum is a pair of integers. Descent of the stated distance
forces it to be the code of an actual dart even on a malformed input.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize

variable {N : ℕ} {A D : Type*}

abbrev FaceKey := ℕ ×ₗ ℕ

/-- Current and reported dart identifiers are compared in lexicographic order. -/
def selfKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (vertexVal b .preorderName, i.val + 1)

def faceKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (portVal b i .minimumVertex, portVal b i .minimumPort)

def baseDegree (b : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i => (b.2.1 i).isSome)).card

/-- Cyclically turn at the arrival end, using the type carried by that vertex. -/
def nextSlot (degree : ℕ) (i : Fin 4) : Fin 4 :=
  if h : i.val < degree ∧ degree ≤ 4 then
    Fin.castLE h.2 (finRotate degree ⟨i.val,h.1⟩) else 0

/-- Face equations at one port and at the successor at the opposite vertex. -/
def faceStep (b : BaseAlphabet N) (i : Fin 4) (w : BaseAlphabet N) (j : Fin 4) : Prop :=
  faceKey w j = faceKey b i ∧ faceKey b i ≤ selfKey b i ∧
    (faceKey b i = selfKey b i → portVal b i .forwardDistance = 0) ∧
    (faceKey b i ≠ selfKey b i →
      portVal b i .forwardDistance = portVal w j .forwardDistance + 1)

/-- At vacant slots all three face fields are zero. -/
def faceTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  ∀ i : Fin 4, match z.2 i with
    | none => ∀ f, portVal z.1 i f = 0
    | some (j,w) => faceStep z.1 i w (nextSlot (baseDegree w) j)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

/-- Dart codes read relative to a tentative base labeling. -/
def atDart (g : BaseAlphabet N → Fin 4 → A) (p : E × Bool) : A :=
  g (b (M.graph.vertex p.1 p.2)) (M.slots _ ⟨p,rfl⟩)

theorem baseDegree_eq (x : BaseAlphabet N) (θ : MapType)
    (hx : x.2.1 = RootedMap.paddedDirection θ) : baseDegree x = θ.degree.val := by
  unfold baseDegree
  rw [hx]
  let u : Fin θ.degree.val ↪ Fin 4 := Fin.castLEEmb (Nat.le_of_lt_succ θ.degree.isLt)
  have he : Finset.univ.filter (fun i => (RootedMap.paddedDirection θ i).isSome) =
      Finset.univ.map u := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    by_cases hi : i.val < θ.degree.val
    · exact ⟨fun _ => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,
        fun _ => by simp [RootedMap.paddedDirection, hi]⟩
    · simp only [RootedMap.paddedDirection, hi, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists]
      intro j hj
      exact hi (hj ▸ j.isLt)
  rw [he]
  simp

theorem nextSlot_port {v : V} (p : M.graph.Port v) :
    nextSlot (M.typeAt v).degree.val (M.slots v p) = M.slots v (M.num.successor v p) := by
  have h : (M.slots v p).val < (M.typeAt v).degree.val ∧ (M.typeAt v).degree.val ≤ 4 :=
    ⟨(M.num v p).isLt, M.degree v⟩
  apply Fin.ext
  simp only [nextSlot, dite_eq_left h, Fin.val_castLE]
  change _ = ((M.num v) ((M.num v).symm (finRotate _ ((M.num v) p)))).val
  simp
  rfl

theorem atDart_val {v : V} (p : M.graph.Port v) (g : BaseAlphabet N → Fin 4 → A) :
    atDart M b g p.val = g (b v) (M.slots v p) := by
  rcases p with ⟨p,rfl⟩
  rfl

/-- The coordinate form of the face recurrence; the comparison is between codes. -/
def CodedFaceEquations (φ : Equiv.Perm D) (own claim : D → FaceKey) (dist : D → ℕ) : Prop :=
  ∀ d, claim (φ d) = claim d ∧ claim d ≤ own d ∧
    (claim d = own d → dist d = 0) ∧ (claim d ≠ own d → dist d = dist (φ d) + 1)

theorem faceTest_iff (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)) :
    (∀ v, faceTest (PortView.actual M.slots b 1 v)) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) ∧
      ∀ v i, (¬∃ p, M.slots v p = i) → ∀ f, portVal (b v) i f = 0 := by
  let check (v : V) (p : M.graph.Port v) :=
    faceStep (b v) (M.slots v p) (b (M.graph.vertex p.val.1 (!p.val.2))) (M.slots _ (M.num.successor _ (M.graph.pairedPort p)))
  have hact (v : V) (p : M.graph.Port v) :
      (PortView.actual M.slots b 1 v).2 (M.slots v p) =
        some (M.slots _ (M.graph.pairedPort p), b (M.graph.vertex p.val.1 (!p.val.2))) := by
    simp [PortView.actual]
    rfl
  have hn (v : V) (i : Fin 4) (hi : ¬∃ p, M.slots v p = i) :
      (PortView.actual M.slots b 1 v).2 i = none := by simp [PortView.actual, hi]
  have hc : (∀ v (p : M.graph.Port v), check v p) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) := by
    have hφ {v : V} (p : M.graph.Port v) :
        M.num.rotation.picture.face p.val = (M.num.successor _ (M.graph.pairedPort p)).val :=
      M.num.turn_port (M.graph.pairedPort p)
    let eqn := fun d => atDart M b faceKey (M.num.rotation.picture.face d) = atDart M b faceKey d ∧
      atDart M b faceKey d ≤ atDart M b selfKey d ∧
      (atDart M b faceKey d = atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d = 0) ∧
      (atDart M b faceKey d ≠ atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d =
        atDart M b (fun x i => portVal x i .forwardDistance) (M.num.rotation.picture.face d) + 1)
    have iff_at {v : V} (p : M.graph.Port v) : eqn p.val ↔ check v p := by
      simp only [eqn, hφ, atDart_val, check, faceStep]
    exact ⟨fun hh d => (iff_at (⟨d,rfl⟩ : M.graph.Port _)).mpr (hh _ _),
      fun hh v p => (iff_at p).mp (hh p.val)⟩
  rw [← hc]
  constructor
  · intro h
    refine ⟨fun v p => ?_, fun v i hi => ?_⟩
    · have hp := h v (M.slots v p)
      rw [hact] at hp
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using hp
    · have hp := h v i
      rwa [hn _ _ hi] at hp
  · rintro ⟨h,hnone⟩ v i
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rw [hact]
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using h v p
    · rw [hn _ _ hi]
      exact hnone v i hi

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatchObservation
section
/-! # One-step records throughout the ball observed by a map label -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

/-- Adjacency of distinct vertices is witnessed by a departure and an arrival slot. -/
theorem adj_iff_step {v w : V} :
    (underlying M.graph.tail M.graph.head).Adj v w ↔
      v ≠ w ∧ ∃ i j, M.graph.portStep M.slots v i = some (w,j) := by
  constructor
  · rintro ⟨hne,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.tail e) ⟨(e,false),rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.head e) ⟨(e,true),rfl⟩⟩
  · rintro ⟨hne,i,j,h⟩
    by_cases hp : ∃ p, M.slots v p = i
    · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hp
      rw [portStep_port] at h
      have hh := congrArg Prod.fst (Option.some.inj h)
      cases s
      · exact ⟨hne, e, Or.inl ⟨rfl,hh⟩⟩
      · exact ⟨hne, e, Or.inr ⟨hh,rfl⟩⟩
    · rw [portStep_missing _ _ _ _ hp] at h
      contradiction

variable {A : Type*}

/-- Keep the centered one-step view of every vertex reached in at most `r` steps. -/
def patchRows : (r : ℕ) → PortView A (r+1) → Finset (PortView A 1)
  | 0, z => {z}
  | r+1, z => by
      classical
      exact insert (PortView.shorten (show 1 ≤ r+1+1 by omega) z)
        (Finset.univ.biUnion fun i : Fin 4 =>
          match z.2 i with
          | none => ∅
          | some (_,s) => patchRows r s)

theorem patchRows_actual (b : V → A) (r : ℕ) (v : V) (s : PortView A 1) :
    s ∈ patchRows r (PortView.actual M.slots b (r+1) v) ↔
      ∃ w, (underlying M.graph.tail M.graph.head).edist v w ≤ r ∧
        PortView.actual M.slots b 1 w = s := by
  classical
  let G := underlying M.graph.tail M.graph.head
  induction r generalizing v with
  | zero =>
    simp [patchRows, eq_comm (a := s)]
  | succ r ih =>
    have mem : s ∈ patchRows (r+1) (PortView.actual M.slots b (r+1+1) v) ↔
        PortView.actual M.slots b 1 v = s ∨
          ∃ w i j, M.graph.portStep M.slots v i = some (w,j) ∧
            s ∈ patchRows r (PortView.actual M.slots b (r+1) w) := by
      rw [patchRows, Finset.mem_insert, PortView.shorten_actual]
      apply or_congr eq_comm
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        change s ∈ (match (M.graph.portStep M.slots v i).map (fun a => (a.2, PortView.actual M.slots b (r+1) a.1)) with
          | none => ∅ | some (_,z) => patchRows r z) at hi
        cases h : M.graph.portStep M.slots v i with
        | none => simp [h] at hi
        | some p => exact ⟨p.1, i, p.2, h, by simpa [h] using hi⟩
      · rintro ⟨w,i,j,h,hs⟩
        exact ⟨i, by simpa [PortView.actual,h] using hs⟩
    rw [mem]
    constructor
    · rintro (hc | ⟨w,i,j,h,hw⟩)
      · exact ⟨v, by simp, hc⟩
      · obtain ⟨y,hy,hys⟩ := (ih w).mp hw
        have hd : G.edist v w ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| by
          by_cases hv : v = w
          · exact Or.inr hv
          · exact Or.inl ((adj_iff_step M).mpr ⟨hv,i,j,h⟩)
        exact ⟨y, SimpleGraph.edist_triangle.trans
          (by simpa [add_comm] using add_le_add hd hy), hys⟩
    · rintro ⟨y,hy,hys⟩
      have hc : G.Connected := underlying_connected_of_connectedFrom _ _ M.connected
      obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_edist v y
      have hp' : p.length ≤ r+1 := by exact_mod_cast hp.trans_le hy
      cases p with
      | nil => exact Or.inl hys
      | @cons _ w _ a p =>
        obtain ⟨_, i,j,hs⟩ := (adj_iff_step M).mp a
        refine Or.inr ⟨w,i,j,hs,(ih w).mpr ⟨y,p.edist_le.trans ?_,hys⟩⟩
        exact_mod_cast Nat.le_of_succ_le_succ hp'

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatchBoundary
section
/-! # Counting the distinct boundary wires from local numbered slots -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

private theorem local_card (R P : Finset V) (v : V) :
    (univ.filter (fun p : M.graph.Port v => otherEnd M.graph p ∈ R \ P)).card =
    (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
      w ∈ R ∧ w ∉ P)).card := by
  apply card_nbij (M.slots v)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, _, _, M.graph.portStep_port M.slots p,
      mem_sdiff.mp (mem_filter.mp hp).2⟩
  · exact (M.slots v).injective.injOn
  · intro i hi
    obtain ⟨w,j,hs,hw⟩ := (mem_filter.mp hi).2
    by_cases h : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := h
      rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1] at hw
      exact ⟨p, mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr hw⟩, rfl⟩
    · rw [portStep_missing _ _ _ _ h] at hs
      contradiction

/-- The boundary counts wire identifiers. Each boundary wire has exactly one numbered
slot in the patch leading to another vertex of the remaining set outside the patch. -/
theorem boundary_card_eq_slots (R P : Finset V) :
    (boundary M.graph.tail M.graph.head R P).card = ∑ v ∈ P,
      (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
        w ∈ R ∧ w ∉ P)).card := by
  classical
  let f (d : E × Bool) : ℕ := if M.graph.vertex d.1 d.2 ∈ P ∧
    M.graph.vertex d.1 (!d.2) ∈ R \ P then 1 else 0
  let e := Equiv.sigmaFiberEquiv (fun d : E × Bool => M.graph.vertex d.1 d.2)
  calc
    _ = ∑ d : E × Bool, f d := by
      rw [boundary, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro d _
      rw [Fintype.sum_bool]
      by_cases ht : M.graph.tail d ∈ P <;> by_cases hh : M.graph.head d ∈ P <;>
        simp [f, vertex, ht, hh]
    _ = ∑ v, ∑ p : M.graph.Port v, f p.val := by
      rw [← e.sum_comp f]
      exact Fintype.sum_sigma _
    _ = ∑ v, if v ∈ P then (univ.filter (fun p : M.graph.Port v =>
        otherEnd M.graph p ∈ R \ P)).card else 0 := by
      apply sum_congr rfl
      intro v _
      have src (p : M.graph.Port v) : M.graph.vertex p.val.1 p.val.2 = v := p.property
      simp only [f, src, otherEnd]
      by_cases hv : v ∈ P <;> simp [hv]
    _ = _ := by
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl (fun v _ => local_card M R P v)

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldMap
section
/-! # Expanding local patch records to a certified old map

The saved slots on the records give a consecutive numbering on the expanded
graph. A passing exterior edge reads the named stubs at both endpoints.
Together with the internal checks in each record these are exactly the old
map verifier on the glued graph, including both ends of internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

abbrev pieces (j : J) := (R j).toPiece
abbrev vertices := StubPairing.Vertex (pieces R)
abbrev graph := C.assemble (pieces R)

private def reassoc :
    (Σ j, (R j).shape.Dart) ≃ Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val where
  toFun q := ⟨⟨q.1,q.2.1⟩, q.2.2⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At an assembled dart, read its old occurrence, old vertex and numbered
port. Every original numbered port occurs once. -/
def namedDarts : C.Edge (pieces R) × Bool ≃
    Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((C.dartEquiv (pieces R)).trans (Equiv.sigmaCongrRight (fun j => (R j).shape.endEquiv))).trans (reassoc R)

theorem namedDarts_owner (q : C.Edge (pieces R) × Bool) :
    (namedDarts R C q).1 = (graph R C).vertex q.1 q.2 := by
  rcases q with ⟨(e | ⟨j,d⟩),(_|_)⟩ <;> rfl

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)

include orient in
theorem namedDarts_side (q : C.Edge (pieces R) × Bool) :
    ((R (namedDarts R C q).1.1).shape.typeAt (namedDarts R C q).1.2).direction
      (namedDarts R C q).2 = q.2 := by
  rcases q with ⟨e | ⟨j,d⟩,b⟩
  · exact orient e b
  · exact (R j).shape.read_internal_side d b

private def fiberSlot {V : Type} {F : V → Type} (v : V) :
    {q : Σ v, F v // q.1 = v} ≃ F v where
  toFun := fun ⟨⟨_,i⟩,h⟩ => h ▸ i
  invFun i := ⟨⟨v,i⟩, rfl⟩
  left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
  right_inv _ := rfl

private theorem fiberSlot_val {V : Type} {F : V → ℕ} (v : V)
    (q : {q : Σ v, Fin (F v) // q.1 = v}) : (fiberSlot v q).val = q.val.2.val := by
  rcases q with ⟨⟨_,i⟩,rfl⟩
  rfl

/-- The actual ports at an old vertex are exactly the slots listed for it in
its record. -/
def slotEquiv (v : vertices R) :
    (graph R C).Port v ≃ Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((namedDarts R C).subtypeEquiv (fun q => by rw [namedDarts_owner])).trans (fiberSlot v)

theorem slotEquiv_val {v : vertices R} (d : (graph R C).Port v) :
    (slotEquiv R C v d).val = (namedDarts R C d.val).2.val := by
  let a := namedDarts R C d.val
  have h : a.1 = v := (namedDarts_owner R C d.val).trans d.property
  change (fiberSlot v ⟨a,h⟩).val = a.2.val
  exact fiberSlot_val v _

private theorem card_ports [Fintype J] (v : vertices R) :
    Fintype.card ((graph R C).Port v) = ((R v.1).shape.typeAt v.2).degree.val := by
  rw [Fintype.card_congr (slotEquiv R C v), Fintype.card_fin]

variable [Fintype J] (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed rooted numbered graph carries exactly the port orders
advertised in its records. -/
def asMap : RootedMap (vertices R) (C.Edge (pieces R)) where
  graph := graph R C
  root := r
  connected := hc
  num v := (slotEquiv R C v).trans (finCongr (card_ports R C v).symm)
  degree v := (card_ports R C v).le.trans (Nat.le_of_lt_succ ((R v.1).shape.typeAt v.2).degree.isLt)

theorem asMap_portNumber (e : C.Edge (pieces R)) (b : Bool) :
    (asMap R C r hc).portNumber e b = (namedDarts R C (e,b)).2.val :=
  slotEquiv_val R C _

variable (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- Directions, root flag, and degree all coincide with the listed old type. -/
theorem asMap_typeAt (v : vertices R) : (asMap R C r hc).typeAt v = (R v.1).shape.typeAt v.2 := by
  have map_ext {t s : MapType} (hd : t.degree.val = s.degree.val) (hf : t.root = s.root)
      (ha : ∀ a b, a.val = b.val → t.direction a = s.direction b) : t = s := by
    obtain ⟨d,f,i⟩ := t
    obtain ⟨d',f',i'⟩ := s
    obtain rfl : d = d' := Fin.ext hd
    obtain rfl : f = f' := hf
    exact congrArg (MapType.mk d f) (funext fun a => ha a a rfl)
  apply map_ext (card_ports R C v) (hr v).symm
  intro a b hab
  let p := ((asMap R C r hc).num v).symm a
  have hp : (slotEquiv R C v p).val = b.val := by
    exact (congrArg Fin.val (((asMap R C r hc).num v).apply_symm_apply a)).trans hab
  have hd := namedDarts_side R C orient p.val
  have ho : (namedDarts R C p.val).1 = v := (namedDarts_owner R C p.val).trans p.property
  have hn : (namedDarts R C p.val).2.val = b.val := (slotEquiv_val R C p).symm.trans hp
  change p.val.2 = _
  generalize namedDarts R C p.val = x at ho hn hd
  obtain ⟨y,i⟩ := x
  dsimp only at ho hn hd
  subst y
  rw [Fin.ext hn] at hd
  exact hd.symm

/-- Old certificate fields on expanded vertices are read unchanged. -/
def labels (v : vertices R) := (R v.1).label v.2

/-- Test the numbered old ports and their full certificates at a pair of stubs. -/
def stubTest (T : MapLabelTests A) (d t : Σ j, (R j).shape.Stub) : Prop :=
  let p := d.2.val
  let q := t.2.val
  T.edge (p.2.castLE (Nat.le_of_lt_succ ((R d.1).shape.typeAt p.1).degree.isLt))
    (q.2.castLE (Nat.le_of_lt_succ ((R t.1).shape.typeAt q.1).degree.isLt))
    ((R d.1).label p.1) ((R t.1).label q.1)

include orient hr in
/-- Each old vertex test and each old edge test passes on the single expanded
map, verifying the hypotheses of the old map-label theorem. -/
theorem asMap_pass {I : Type*} (T : MapLabelTests A) (name : A → ℕ) (id : A → I)
    (valid : ∀ j, (R j).Valid name id T.vertex T.edge)
    (external : ∀ e, stubTest R T (C.ends (e,false)) (C.ends (e,true))) :
    T.Pass (asMap R C r hc) (labels R) := by
  constructor
  · intro v
    rw [asMap_typeAt R C orient r hc hr]
    exact (valid v.1).vertexTests v.2
  · have hs (e : C.Edge (pieces R)) (b : Bool) :
        (asMap R C r hc).slots _ ⟨(e,b),rfl⟩ =
        (namedDarts R C (e,b)).2.castLE (Nat.le_of_lt_succ
          ((R (namedDarts R C (e,b)).1.1).shape.typeAt (namedDarts R C (e,b)).1.2).degree.isLt) :=
      Fin.ext (asMap_portNumber R C r hc e b)
    rintro (e | ⟨j,e⟩)
    · rw [hs, hs]
      exact external e
    · rw [hs, hs]
      exact (valid j).edgeTests e

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsTree
section
/-! # Local verification of subtree sums and preorder names

At a parent, the one-based port reported by each neighbor identifies the child
slots. A prefix sum over these slots gives the preorder offset for each child.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open scoped Classical BigOperators

variable {N : ℕ}

/-- Read the three fields determining the named spanning tree. -/
def treeRecord {V : Type*} (b : V → BaseAlphabet N) : TreeNameRecord V where
  distance v := vertexVal (b v) .distance
  size v := vertexVal (b v) .subtreeSize
  name v := vertexVal (b v) .preorderName

def childSum (z : PortView (BaseAlphabet N) 1) (keep : ℕ → Bool) (f : VertexField) : ℕ :=
  ∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)

def subtreeTest (f : VertexField) (weight : ℕ) (z : PortView (BaseAlphabet N) 1) : Prop :=
  vertexVal z.1 f = weight + childSum z (fun _ => true) f

def namesTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (z.1.1 = true → vertexVal z.1 .preorderName = 1) ∧
  ∀ i a, childAt z i = some a →
    vertexVal a .preorderName = vertexVal z.1 .preorderName + 1 +
      childSum z (fun j => decide (j < i.val)) .subtreeSize

def treeTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  distanceParentTest z ∧ subtreeTest .subtreeSize 1 z ∧ namesTest z ∧
    (z.1.1 = true → vertexVal z.1 .subtreeSize ≤ N)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (treeRecord b).distance)
  (hp : ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v)

local notation "P" => canonicalParent M.graph M.slotNat M.slotNat_injective hd
local notation "S" => canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd

private theorem childSlot_lt {w : V} (hw : w ≠ M.root) : S w < 4 := by
  rw [canonicalSiblingSlot_eq _ _ _ hd _ hw]
  exact (M.slots _ _).isLt

include hp in
private theorem childSum_actual (v : V) (keep : ℕ → Bool) (f : VertexField) :
    childSum (PortView.actual M.slots b 1 v) keep f =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => keep (S w)), vertexVal (b w) f := by
  let kids := treeChildren M.root P v
  let value (w : V) := vertexVal (b w) f
  let z := PortView.actual M.slots b 1 v
  have oneSlot (i : Fin 4) : (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0) =
      ∑ w ∈ kids, if S w = i.val then (if keep i.val then value w else 0) else 0 := by
    cases hc : childAt z i with
    | none =>
      symm
      apply Finset.sum_eq_zero
      intro w hw
      have hne : S w ≠ i.val := fun eq => by
        have := (childAt_actual_iff M b hd hp v i (b w)).mpr ⟨w,hw,eq,rfl⟩
        rw [hc] at this
        contradiction
      simp [hne]
    | some a =>
      obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      change S w = i.val at hs
      change w ∈ kids at hw
      rw [Finset.sum_eq_single w]
      · rw [ite_eq_left hs]
        rfl
      · intro u hu hne
        have hnu : S u ≠ i.val := by
          intro he
          obtain ⟨hu',hpu⟩ := (Finset.mem_filter.mp hu).2
          obtain ⟨hw',hpw⟩ := (Finset.mem_filter.mp hw).2
          exact hne (canonicalSiblingSlot_injective _ _ _ hd hu' hw' (hpu.trans hpw.symm) (he.trans hs.symm))
        simp [hnu]
      · exact fun h => False.elim (h hw)
  change (∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)) = _
  simp_rw [oneSlot]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  let i : Fin 4 := ⟨S w,childSlot_lt M b hd (Finset.mem_filter.mp hw).2.1⟩
  rw [Finset.sum_eq_single i]
  · simp [i,value]
  · intro j _ hj
    have hn : S w ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hn]
  · simp

include hp in
theorem subtreeTest_iff (f : VertexField) (weight : V → ℕ) :
    (∀ v, subtreeTest f (weight v) (PortView.actual M.slots b 1 v)) ↔
      SubtreeTotals M.root P weight (fun v => vertexVal (b v) f) := by
  simp only [subtreeTest, childSum_actual M b hd hp, SubtreeTotals]
  simp [PortView.actual]

include hp in
private theorem namesTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, namesTest (PortView.actual M.slots b 1 v)) ↔
      PreorderNames M.root P S (treeRecord b).size (treeRecord b).name := by
  have hr (v : V) : (b v).1 = true ↔ v = M.root := by
    rw [hroot]
    exact decide_eq_true_iff
  have he (v : V) (i : Fin 4) :
      childSum (PortView.actual M.slots b 1 v) (fun j => decide (j < i.val)) .subtreeSize =
      ∑ w ∈ (treeChildren M.root P v).filter (fun w => S w < i.val), (treeRecord b).size w := by
    rw [childSum_actual M b hd hp]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp
  constructor
  · intro h
    refine ⟨(h _).1 ((hr _).mpr rfl),fun w hw => ?_⟩
    let i : Fin 4 := ⟨S w,childSlot_lt M b hd hw⟩
    have hc := (childAt_actual_iff M b hd hp (P w) i (b w)).mpr
      ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,rfl⟩,rfl,rfl⟩
    have hn := (h _).2 i _ hc
    rw [he] at hn
    exact hn
  · intro h v
    refine ⟨fun hv => ?_,fun i a hc => ?_⟩
    · obtain rfl := (hr _).mp hv
      exact h.1
    · obtain ⟨w,hw,hs,rfl⟩ := (childAt_actual_iff M b hd hp v i a).mp hc
      obtain ⟨hn,rfl⟩ := (Finset.mem_filter.mp hw).2
      rw [he,← hs]
      exact h.2 w hn

omit hd hp in
theorem treeTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, treeTest (PortView.actual M.slots b 1 v)) ↔
      ∃ ht : M.NameChecks (treeRecord b),
        (∀ v, vertexVal (b v) .parentPort = parentCode M _ ht.distances v) ∧
        (treeRecord b).size M.root ≤ N := by
  constructor
  · intro h
    obtain ⟨hd,hp⟩ := (distanceParentTest_iff M b hroot).mp (fun v => (h v).1)
    have hs := (subtreeTest_iff M b hd hp .subtreeSize (fun _ => 1)).mp (fun v => (h v).2.1)
    have hn := (namesTest_iff M b hd hp hroot).mp (fun v => (h v).2.2.1)
    have hr : (b M.root).1 = true := by simp [hroot,RootedMap.typeAt]
    exact ⟨⟨hd,hs,hn⟩,hp,(h M.root).2.2.2 hr⟩
  · rintro ⟨ht,hp,hcap⟩
    have hdist := (distanceParentTest_iff M b hroot).mpr ⟨ht.distances,hp⟩
    have hs := (subtreeTest_iff M b ht.distances hp .subtreeSize (fun _ => 1)).mpr ht.sizes
    have hn := (namesTest_iff M b ht.distances hp hroot).mpr ht.names
    refine fun v => ⟨hdist v,hs v,hn v,fun hv => ?_⟩
    change (b v).1 = true at hv
    obtain rfl : v = M.root := by simpa [hroot,RootedMap.typeAt] using hv
    exact hcap

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsDecode
section
/-! # Decoding the minimum on each face from the one-edge equations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize Equiv.Perm

variable {N : ℕ}

variable {D : Type*} (φ : Equiv.Perm D) (own claim : D → FaceKey) (dist : D → ℕ)

/-- Decode by actually walking forward the reported number of steps. -/
def decodeFace (d : D) : D × ℕ := ((φ ^ dist d) d, dist d)

theorem CodedFaceEquations.hit (h : CodedFaceEquations φ own claim dist) (d : D) :
    own ((φ ^ dist d) d) = claim d := by
  induction d using (measure dist).wf.induction with
  | h d ih =>
    by_cases he : claim d = own d
    · rw [(h d).2.2.1 he, pow_zero, one_apply, he]
    · have hs := (h d).2.2.2 he
      have hh := ih (φ d) (by change dist (φ d) < dist d; omega)
      rw [hs, pow_succ, mul_apply, hh, (h d).1]

theorem decodeFace_valid [LinearOrder D] (ho : StrictMono own)
    (h : CodedFaceEquations φ own claim dist) : PlanarFace.Valid φ (decodeFace φ dist) where
  constant d := ho.injective (by
    change own ((φ ^ dist (φ d)) (φ d)) = own ((φ ^ dist d) d)
    rw [h.hit, h.hit, (h d).1])
  lower d := ho.le_iff_le.mp (by
    change own ((φ ^ dist d) d) ≤ own d
    rw [h.hit]
    exact (h d).2.1)
  zero d hd := (h d).2.2.1 ((h.hit φ own claim dist d).symm.trans (congrArg own hd))
  step d hd := (h d).2.2.2 (fun he => hd (ho.injective ((h.hit φ own claim dist d).trans he)))

theorem codedFaceEquations_of_valid [LinearOrder D] (ho : StrictMono own)
    {f : D → D × ℕ} (hf : PlanarFace.Valid φ f) :
    CodedFaceEquations φ own (fun d => own (f d).1) (fun d => (f d).2) :=
  fun d => ⟨congrArg own (hf.constant d), ho.monotone (hf.lower d),
    fun he => hf.zero d (ho.injective he), fun he => hf.step d (fun hh => he (congrArg own hh))⟩

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

/-- The dart order is the lexicographic order on the two encoded coordinates. -/
theorem selfKey_strictMono (hinj : Function.Injective (fun v => vertexVal (b v) .preorderName)) :
    letI := M.graph.namedPortOrder ⟨_,hinj⟩ M.slots
    StrictMono (atDart M b selfKey) := by
  let key : V ↪ ℕ := ⟨_,hinj⟩
  let := M.graph.namedPortOrder key M.slots
  intro a d h
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (M.graph.namedPortOrder_lt key M.slots a d).mp h with hl | ⟨he,hl⟩
  · exact Or.inl hl
  · exact Or.inr ⟨he, Nat.succ_lt_succ hl⟩

/-- The marked-port weight, computed solely from the four labels. -/
def markedCount (x : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => (x.2.1 i).isSome ∧ faceKey x i = selfKey x i)).card

/-- The edge weight is the number of outgoing slots, including the outgoing
end of a loop. -/
def tailCount (x : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => x.2.1 i = some false)).card

theorem card_slots_filter (v : V) (P : Fin 4 → Prop) [DecidablePred P]
    (hP : ∀ i, P i → ∃ p, M.slots v p = i) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun p : M.graph.Port v => P (M.slots v p))).card := by
  symm
  apply Finset.card_bij (fun p _ => M.slots v p)
  · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  · exact fun _ _ _ _ he => (M.slots v).injective he
  · intro i hi
    obtain ⟨p,rfl⟩ := hP i (Finset.mem_filter.mp hi).2
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,rfl⟩

theorem padded_at_port {v : V} (p : M.graph.Port v) :
    RootedMap.paddedDirection (M.typeAt v) (M.slots v p) = some p.val.2 := by
  unfold RootedMap.paddedDirection
  have hi : (M.slots v p).val < (M.typeAt v).degree.val := (M.num v p).isLt
  rw [dite_eq_left hi]
  change some (((M.num v).symm (M.num v p)).val.2) = _
  simp

theorem exists_port_of_padded {v : V} (i : Fin 4)
    (hi : (RootedMap.paddedDirection (M.typeAt v) i).isSome) : ∃ p, M.slots v p = i := by
  unfold RootedMap.paddedDirection at hi
  split at hi
  · rename_i h
    exact ⟨(M.num v).symm ⟨i.val,h⟩, Fin.ext (by simp [RootedMap.slots])⟩
  · cases hi

theorem tailCount_eq (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)) (v : V) :
    tailCount (b v) = PlanarPatch.edgeWeight M.graph v := by
  classical
  unfold tailCount
  rw [card_slots_filter M v _ (fun i hi => exists_port_of_padded M i (by rw [← ht v, hi]; rfl))]
  simp [PlanarPatch.edgeWeight, ht, padded_at_port]

theorem markedCount_eq (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v))
    {f : E × Bool → (E × Bool) × ℕ} [LinearOrder (E × Bool)]
    (hinj : Function.Injective (atDart M b selfKey))
    (hf : ∀ p, atDart M b faceKey p = atDart M b selfKey (f p).1) (v : V) :
    markedCount (b v) = PlanarPatch.faceWeight M.graph f v := by
  classical
  unfold markedCount
  rw [card_slots_filter M v _ (fun i hi => exists_port_of_padded M i (by rw [← ht v]; exact hi.1))]
  unfold PlanarPatch.faceWeight
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, padded_at_port,
    Option.isSome_some, eq_self, true_and]
  rw [← atDart_val M b p faceKey, ← atDart_val M b p selfKey, hf, hinj.eq_iff]

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatchCandidates
section
/-! # Reconstructing the candidate tests on the named vertices of a port view -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

abbrev PatchRow (N : ℕ) := PortView (BaseAlphabet N) 1

variable {N : ℕ}

def rowName (s : PatchRow N) := vertexVal s.1 .preorderName
def rowRound (s : PatchRow N) := vertexVal s.1 .removalRound

def rowTarget (s : PatchRow N) (i : Fin 4) : Option ℕ :=
  (s.2 i).map fun p => vertexVal p.2 .preorderName

def namedStep (rows : Finset (PatchRow N)) (x : ℕ) (i : Fin 4) (y : ℕ) : Prop :=
  ∃ s ∈ rows, rowName s = x ∧ rowTarget s i = some y

def namedGraph (rows : Finset (PatchRow N)) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ ((∃ i, namedStep rows x i y) ∨ (∃ i, namedStep rows y i x))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def namedRemaining (rows : Finset (PatchRow N)) (t : ℕ) : Finset ℕ :=
  (rows.filter fun s => t < rowRound s).image rowName

def namedBoundary (rows : Finset (PatchRow N)) (R P : Finset ℕ) : ℕ := by
  classical
  exact ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 => ∃ y ∈ R \ P, namedStep rows x i y)).card

def namedCandidates (rows : Finset (PatchRow N)) (K : ℕ) (ε : ℝ) (R : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact R.powerset.filter fun P => P.Nonempty ∧ ((namedGraph rows).induce (P : Set ℕ)).Connected ∧
    P.card ≤ K ∧ (namedBoundary rows R P : ℝ) ≤ ε * P.card

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)
variable (r : ℕ) (v : V)

abbrev observedRows := patchRows r (PortView.actual M.slots b (r+1) v)

def reportedBall (t : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun w =>
    t < vertexVal (b w) .removalRound ∧ (underlying M.graph.tail M.graph.head).edist v w ≤ r

include hk in
theorem namedRemaining_actual (t : ℕ) :
    namedRemaining (observedRows M b r v) t = (reportedBall M b r v t).map key := by
  classical
  ext x
  simp only [namedRemaining, Finset.mem_image, Finset.mem_filter, observedRows, patchRows_actual,
    Finset.mem_map, reportedBall, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s,⟨⟨w,hw,rfl⟩,ht⟩,rfl⟩
    exact ⟨w,⟨ht,hw⟩,(hk w).symm⟩
  · rintro ⟨w,⟨ht,hw⟩,rfl⟩
    exact ⟨_,⟨⟨w,hw,rfl⟩,ht⟩,hk w⟩

include hk in
theorem namedStep_actual {x y : V} (i : Fin 4)
    (hx : (underlying M.graph.tail M.graph.head).edist v x ≤ r) :
    namedStep (observedRows M b r v) (key x) i (key y) ↔
      ∃ j, M.graph.portStep M.slots x i = some (y,j) := by
  classical
  have target (a : V) : rowTarget (PortView.actual M.slots b 1 a) i =
      (M.graph.portStep M.slots a i).map (fun p => key p.1) := by
    cases h : M.graph.portStep M.slots a i <;> simp [rowTarget,PortView.actual,h,hk]
  constructor
  · rintro ⟨s,hs,hn,ht⟩
    obtain ⟨a,_,rfl⟩ := (patchRows_actual M b r v s).mp hs
    obtain rfl : a = x := key.injective ((hk a).symm.trans hn)
    rw [target] at ht
    cases h : M.graph.portStep M.slots a i with
    | none => simp [h] at ht
    | some p =>
      have he : p.1 = y := key.injective (by simpa [h] using ht)
      exact ⟨p.2, by simp [← he]⟩
  · rintro ⟨j,h⟩
    refine ⟨_, (patchRows_actual M b r v _).mpr ⟨x,hx,rfl⟩,hk x,?_⟩
    rw [target,h]
    rfl

include hk in
theorem namedConnected_actual {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    ((namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ)).Connected ↔
      Connected M.graph.tail M.graph.head P := by
  classical
  have hball {x : V} (hx : x ∈ P) :=
    (Finset.mem_filter.mp (hP hx)).2.2
  let iso : (underlying M.graph.tail M.graph.head).induce (P : Set V) ≃g
      (namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ) :=
    { toEquiv := Finset.equivMap key P
      map_rel_iff' := by
        intro x y
        change (key x.val ≠ key y.val ∧ _) ↔ (underlying M.graph.tail M.graph.head).Adj x y
        simp only [ne_eq, key.injective.eq_iff]
        constructor
        · rintro ⟨hne,⟨i,hs⟩ | ⟨i,hs⟩⟩
          · exact (adj_iff_step M).mpr ⟨hne,i,(namedStep_actual M b key hk r v i (hball x.property)).mp hs⟩
          · exact ((adj_iff_step M).mpr ⟨Ne.symm hne,i,(namedStep_actual M b key hk r v i (hball y.property)).mp hs⟩).symm
        · intro h
          obtain ⟨hne,i,hs⟩ := (adj_iff_step M).mp h
          exact ⟨hne, Or.inl ⟨i, (namedStep_actual M b key hk r v i (hball x.property)).mpr hs⟩⟩ }
  exact iso.connected_iff.symm

include hk in
theorem namedBoundary_actual_slots {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    namedBoundary (observedRows M b r v) ((reportedBall M b r v t).map key) (P.map key) =
      ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 =>
        ∃ y j, M.graph.portStep M.slots x i = some (y,j) ∧ y ∈ reportedBall M b r v t ∧ y ∉ P)).card := by
  classical
  rw [namedBoundary, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hball := (Finset.mem_filter.mp (hP hx)).2.2
  constructor
  · rintro ⟨a,⟨ha,hp⟩,hs⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj⟩ := (namedStep_actual M b key hk r v i hball).mp hs
    exact ⟨y,j,hj,hy,fun h => hp (Finset.mem_map_of_mem _ h)⟩
  · rintro ⟨y,j,hj,hy,hp⟩
    exact ⟨key y,⟨Finset.mem_map_of_mem _ hy, fun h => hp ((Finset.mem_map' _).mp h)⟩,
      (namedStep_actual M b key hk r v i hball).mpr ⟨j,hj⟩⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatch
section
/-! # The removal-round test on a single labeled port view

The last layer supplies all boundary incidences of the named vertices in the
closed ball of radius `2*K+1`. Selection there agrees with selection in the
full remainder for each candidate containing the center.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- The same bounded-view test is used on every rooted map. -/
def patchValid (K : ℕ) (ε : ℝ) (z : PortView (BaseAlphabet N) (2*K+2)) : Prop :=
  let rows := patchRows (2*K+1) z
  let d := vertexVal z.1 .removalRound
  let x := vertexVal z.1 .preorderName
  0 < d ∧ d ≤ N ∧ ∀ t < d,
    let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
    (d = t+1 ↔ ∃ P ∈ B, x ∈ P) ∧
      ∀ P ∈ B, x ∈ P → vertexVal z.1 .patchName = leastName (Function.Embedding.refl ℕ) P

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)

include hk in
private theorem namedCandidates_actual (K r t : ℕ) (ε : ℝ) (v : V) :
    namedCandidates (observedRows M b r v) K ε (namedRemaining (observedRows M b r v) t) =
      (candidatesOn M.graph.tail M.graph.head K ε (reportedBall M b r v t)).image (Finset.map key) := by
  classical
  let R := reportedBall M b r v t
  let rows := observedRows M b r v
  have hc (P : Finset V) (hP : P ⊆ R) :
      P.map key ∈ namedCandidates rows K ε (R.map key) ↔ Candidate M.graph.tail M.graph.head K ε R P := by
    have hb : namedBoundary rows (R.map key) (P.map key) = (boundary M.graph.tail M.graph.head R P).card := by
      refine (namedBoundary_actual_slots M b key hk r v hP).trans ?_
      convert! (boundary_card_eq_slots M R P).symm using 3
    have hconn : ((namedGraph rows).induce (P.map key : Set ℕ)).Connected ↔
        Connected M.graph.tail M.graph.head P := namedConnected_actual M b key hk r v hP
    simp only [namedCandidates, Finset.mem_filter, Finset.mem_powerset, Finset.map_subset_map,
      Finset.map_nonempty, Finset.card_map, hconn, hb, Candidate]
    tauto
  rw [namedRemaining_actual M b key hk r v]
  ext Q
  constructor
  · intro h
    have hQ := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
    obtain ⟨P,hP,rfl⟩ := Finset.subset_map_iff.mp hQ
    exact Finset.mem_image.mpr ⟨P,mem_candidatesOn.mpr ((hc P hP).mp h),rfl⟩
  · intro h
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp h
    have hm := mem_candidatesOn.mp hP
    exact (hc P hm.2.1).mpr hm

def patchRecord (v : V) : ℕ × ℕ := (vertexVal (b v) .removalRound, vertexVal (b v) .patchName)

include hk in
private theorem centeredSelected_actual (K t : ℕ) (ε : ℝ) (v : V) (Q : Finset ℕ) :
    let rows := observedRows M b (2*K+1) v
    let C := candidatesOn M.graph.tail M.graph.head K ε
    let R := reportedRemaining Finset.univ (patchRecord b) t
    (Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t)) ∧ key v ∈ Q) ↔
      ∃ P ∈ roundSelected key C R, v ∈ P ∧ P.map key = Q := by
  classical
  dsimp only
  rw [namedCandidates_actual M b key hk]
  have restrict (P : Finset V) (hv : v ∈ P) :
      P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedBall M b (2*K+1) v t) ↔
        P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedRemaining Finset.univ (patchRecord b) t) := by
    apply roundSelected_congr_of_agreeOnBall key hv
    intro u hu
    change (u ∈ Finset.univ.filter fun w => _ ∧ _) ↔ u ∈ Finset.univ.filter _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_left hu
  constructor
  · rintro ⟨hs,hv⟩
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ((mem_selected _).mp hs).1
    have hv' := (Finset.mem_map' key).mp hv
    exact ⟨P,(restrict P hv').mp ((mem_selected_map_iff key).mp hs),hv',rfl⟩
  · rintro ⟨P,hP,hv,rfl⟩
    exact ⟨(mem_selected_map_iff key).mpr ((restrict P hv).mpr hP), Finset.mem_map_of_mem _ hv⟩

/-- Under the injective preorder names enforced by the tree checks, the true
views pass the patch tables precisely for the valid reported rounds and names. -/
theorem patchValid_actual_iff (hk' : Function.Injective (fun v => vertexVal (b v) .preorderName))
    (K : ℕ) (ε : ℝ) :
    (∀ v, patchValid K ε (PortView.actual M.slots b (2*K+2) v)) ↔
      RecordsValid ⟨_,hk'⟩ (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N (patchRecord b) := by
  classical
  let key : V ↪ ℕ := ⟨_,hk'⟩
  let C := candidatesOn M.graph.tail M.graph.head K ε
  let R := fun t => reportedRemaining Finset.univ (patchRecord b) t
  have checks (v : V) (t : ℕ) :
      let rows := observedRows M b (2*K+1) v
      let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
      (((patchRecord b v).1 = t+1 ↔ ∃ Q ∈ B, key v ∈ Q) ∧
        ∀ Q ∈ B, key v ∈ Q → (patchRecord b v).2 = leastName (Function.Embedding.refl ℕ) Q) ↔
      (((patchRecord b v).1 = t+1 ↔ ∃ P ∈ roundSelected key C (R t), v ∈ P) ∧
        ∀ P ∈ roundSelected key C (R t), v ∈ P → (patchRecord b v).2 = leastName key P) := by
    dsimp only
    have equiv := centeredSelected_actual M b key (fun _ => rfl) K t ε v
    have hex :
        (∃ Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates (observedRows M b (2*K+1) v) K ε (namedRemaining (observedRows M b (2*K+1) v) t)), key v ∈ Q) ↔
        ∃ P ∈ roundSelected key C (R t), v ∈ P := by
      constructor
      · rintro ⟨Q,hQ,hv⟩
        obtain ⟨P,hP,hv',_⟩ := (equiv Q).mp ⟨hQ,hv⟩
        exact ⟨P,hP,hv'⟩
      · rintro ⟨P,hP,hv⟩
        have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
        exact ⟨_,hh.1,hh.2⟩
    rw [hex]
    apply and_congr_right
    intro _
    constructor
    · intro h P hP hv
      have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
      simpa only [leastName_map] using h _ hh.1 hh.2
    · intro h Q hQ hv
      obtain ⟨P,hP,hv',rfl⟩ := (equiv Q).mp ⟨hQ,hv⟩
      simpa only [leastName_map] using h _ hP hv'
  constructor
  · intro h
    exact ⟨fun v _ => ⟨(h v).1,(h v).2.1⟩, fun v _ t ht => (checks v t).mp ((h v).2.2 t ht)⟩
  · intro h v
    have hv := h.1 v (Finset.mem_univ _)
    exact ⟨hv.1,hv.2,fun t ht => (checks v t).mpr (h.2 v (Finset.mem_univ _) t ht)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsStar
section
/-! # The tree and Euler part of the uniform vertex table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open RootedMap (Certificate)

variable {N : ℕ}

/-- Euler's integer equation, read on the root label. The one-vertex map has
one exterior face. -/
def eulerTest (x : BaseAlphabet N) : Prop :=
  x.1 = true → (vertexVal x .subtreeSize : ℤ) - vertexVal x .subtreeEdges +
    (if baseDegree x = 0 then 1 else vertexVal x .subtreeFaces : ℕ) = 2

/-- The tests which use only the centered one-step view. -/
def starTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  treeTest z ∧ faceTest z ∧ subtreeTest .subtreeEdges (tailCount z.1) z ∧
    subtreeTest .subtreeFaces (markedCount z.1) z ∧ eulerTest z.1

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {K : ℕ} {ε : ℝ} (b : V → BaseAlphabet N)

/-- Unpack all numerical fields. Walking to a claimed minimum is defined for
any input, and the face tests ensure that it reaches the claimed coordinates. -/
def unpack : Certificate V E where
  toTreeNameRecord := treeRecord b
  face := decodeFace M.num.rotation.picture.face (atDart M b (fun x i => portVal x i .forwardDistance))
  edges v := vertexVal (b v) .subtreeEdges
  faces v := vertexVal (b v) .subtreeFaces
  patch v := (vertexVal (b v) .removalRound,vertexVal (b v) .patchName)

def TypesAgree : Prop :=
  ∀ v, (b v).1 = (M.typeAt v).root ∧ (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)

/-- Decoding valid star records leaves only the bounded-neighborhood patch
predicate to complete the certificate. -/
theorem unpack_checked (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v)) :
    ∃ hn : M.NameChecks (treeRecord b),
      ∀ K ε, RecordsValid ⟨_,hn.name_injective⟩ (candidatesOn M.graph.tail M.graph.head K ε)
        Finset.univ N (unpack M b).patch → M.CertificateChecks N K ε (unpack M b) := by
  obtain ⟨hn,hp,hcap⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  refine ⟨hn, fun K ε patch => ?_⟩
  obtain ⟨hf,-⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  let := M.graph.namedPortOrder ⟨_,hn.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have valid := decodeFace_valid _ _ _ _ ho hf
  have he (v : V) := tailCount_eq M b (fun w => (ht w).2) v
  have hm (v : V) := markedCount_eq M b (fun w => (ht w).2) ho.injective
    (f := (unpack M b).face) (fun p => (hf.hit _ _ _ _ p).symm) v
  have hE := (subtreeTest_iff M b hn.distances hp .subtreeEdges _).mp (fun v => (hs v).2.2.1)
  have hF := (subtreeTest_iff M b hn.distances hp .subtreeFaces _).mp (fun v => (hs v).2.2.2.1)
  have hr : (b M.root).1 = true := by rw [(ht _).1]; simp [RootedMap.typeAt]
  have heu := (hs M.root).2.2.2.2 hr
  refine ⟨hn,hcap,valid,?_,?_,?_,patch⟩
  · intro v
    simpa only [PortView.actual,he,unpack] using hE v
  · intro v
    simpa only [PortView.actual,hm,unpack] using hF v
  · change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if Fintype.card (M.graph.Port M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2
    change (vertexVal (b M.root) .subtreeSize : ℤ) - vertexVal (b M.root) .subtreeEdges +
      (if baseDegree (b M.root) = 0 then 1 else vertexVal (b M.root) .subtreeFaces : ℕ) = 2 at heu
    rwa [baseDegree_eq _ _ (ht _).2] at heu

/-- Packing after a successful decode reproduces every field, including the
three padded zeros at each vacant slot. -/
theorem encode_unpack_eq (hN : 1 ≤ N) (ht : TypesAgree M b)
    (hs : ∀ v, starTest (PortView.actual M.slots b 1 v))
    (h : M.CertificateChecks N K ε (unpack M b)) : M.encodeBase hN h = b := by
  obtain ⟨_,hp,_⟩ := (treeTest_iff M b (fun v => (ht v).1)).mp (fun v => (hs v).1)
  obtain ⟨hf,hvac⟩ := (faceTest_iff M b (fun v => (ht v).2)).mp (fun v => (hs v).2.1)
  funext v
  apply Prod.ext (ht v).1.symm
  apply Prod.ext (ht v).2.symm
  funext f
  apply Fin.ext
  cases f with
  | inl s =>
    cases s with
    | parentPort => exact (hp v).symm
    | _ => rfl
  | inr s =>
    rcases s with ⟨i,j⟩
    change M.portField (c := unpack M b) v i j = portVal (b v) i j
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rcases p with ⟨d,rfl⟩
      have he := hf.hit _ _ _ _ d
      cases j with
      | minimumVertex =>
        simpa [RootedMap.portField, slotFace_port, dartCode, unpack, decodeFace,
          atDart, selfKey, faceKey, treeRecord] using congrArg (fun k : FaceKey => (ofLex k).1) he
      | minimumPort =>
        simp only [RootedMap.portField, slotFace_port]
        exact congrArg (fun k : FaceKey => (ofLex k).2) he
      | forwardDistance =>
        simp only [RootedMap.portField, slotFace_port, unpack, decodeFace]
        rfl
    · cases j <;> simp [RootedMap.portField, slotFace_none _ _ _ _ _ _ hi, hvac _ _ hi]

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsStarEncoding
section
/-! # Completeness of the tree, face, and Euler checks on encoded records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {N K : ℕ} {ε : ℝ} {c : RootedMap.Certificate V E}

/-- A simultaneous certificate satisfies every one-step vertex test after its
named darts and tree fields have been packed in the common bounded alphabet. -/
theorem encode_starTest (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) :
    starTest (PortView.actual M.slots (M.encodeBase hN h) 1 v) := by
  let b := M.encodeBase hN h
  have ht : TypesAgree M b := fun _ => ⟨rfl,rfl⟩
  have hn : M.NameChecks (treeRecord b) := h.tree
  have hp (w : V) : vertexVal (b w) .parentPort = parentCode M _ hn.distances w := rfl
  have tree := (treeTest_iff M b (fun w => (ht w).1)).mpr ⟨hn,hp,h.cap⟩
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  have ho := selfKey_strictMono M b hn.name_injective
  have hclaim (d : E × Bool) : atDart M b faceKey d = atDart M b selfKey (c.face d).1 := by
    change toLex (M.portField (c := c) _ _ .minimumVertex, M.portField (c := c) _ _ .minimumPort) = _
    simp only [RootedMap.portField,slotFace_port]
    rfl
  have hdist (d : E × Bool) :
      atDart M b (fun x i => portVal x i .forwardDistance) d = (c.face d).2 := by
    change M.portField (c := c) _ _ .forwardDistance = _
    simp only [RootedMap.portField,slotFace_port]
  have face : ∀ w, faceTest (PortView.actual M.slots b 1 w) := by
    apply (faceTest_iff M b (fun w => (ht w).2)).mpr
    refine ⟨?_,?_⟩
    · rw [funext hclaim,funext hdist]
      exact codedFaceEquations_of_valid _ _ ho h.face
    · intro w i hi f
      change M.portField (c := c) w i f = 0
      cases f <;> simp [RootedMap.portField,slotFace_none _ _ _ _ _ _ hi]
  have edgeWeights := tailCount_eq M b (fun w => (ht w).2)
  have faceWeights := markedCount_eq M b (fun w => (ht w).2) ho.injective hclaim
  refine ⟨tree v,face v,?_,?_,?_⟩
  · change subtreeTest .subtreeEdges (tailCount (b v)) (PortView.actual M.slots b 1 v)
    rw [edgeWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeEdges (edgeWeight M.graph)).mpr h.edges v
  · change subtreeTest .subtreeFaces (markedCount (b v)) (PortView.actual M.slots b 1 v)
    rw [faceWeights]
    exact (subtreeTest_iff M b hn.distances hp .subtreeFaces (faceWeight M.graph c.face)).mpr h.faces v
  · intro hr
    have hroot : v = M.root := decide_eq_true_iff.mp hr
    subst v
    change (c.size M.root : ℤ) - c.edges M.root +
      (if baseDegree (b M.root) = 0 then 1 else c.faces M.root : ℕ) = 2
    rw [baseDegree_eq _ _ (ht _).2]
    exact h.euler

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchRoleHeader
section
/-! # Header bits and gates for the patch replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph


/-- Encode the actual dependent family of record/list-position/role triples.
The factor for the list position contributes exactly one copy of the old
width to each endpoint's header. -/
theorem card_replacement_roles {R : Type*} [Fintype R] {n w tokens c b : ℕ}
    (hn : 0 < n) (hr : Fintype.card R ≤ (2*n)^tokens)
    (L : R → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (roles : (j : (r : R) × Fin (L r)) → Type*) [∀ j, Fintype (roles j)]
    (hroles : ∀ j, Fintype.card (roles j) ≤ b) :
    Fintype.card ((j : (r : R) × Fin (L r)) × roles j) ≤
      2^(w + (tokens+c+b)*Nat.clog 2 (2*n)) := by
  let ℓ := Nat.clog 2 (2*n)
  have hℓ : 1 ≤ ℓ := Nat.clog_pos (by decide) (by omega)
  have hr' : Fintype.card R ≤ 2^(tokens*ℓ) :=
    hr.trans (by
      rw [mul_comm tokens, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hJ : Fintype.card ((r : R) × Fin (L r)) ≤ Fintype.card R * 2^(w+c) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _r : R, 2^(w+c) := Finset.sum_le_sum fun r _ => by simpa using hL r
      _ = _ := by simp
  calc
    _ = ∑ j, Fintype.card (roles j) := Fintype.card_sigma
    _ ≤ ∑ _j : (r : R) × Fin (L r), b := Finset.sum_le_sum fun j _ => hroles j
    _ = Fintype.card ((r : R) × Fin (L r)) * b := by simp
    _ ≤ (2^(tokens*ℓ) * 2^(w+c)) * 2^b :=
      Nat.mul_le_mul (hJ.trans (Nat.mul_le_mul_right _ hr')) Nat.lt_two_pow_self.le
    _ ≤ _ := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change tokens * ℓ + (w+c) + b ≤ w+(tokens+c+b)*ℓ
      nlinarith only [Nat.mul_le_mul_left c hℓ, Nat.mul_le_mul_left b hℓ]

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end
