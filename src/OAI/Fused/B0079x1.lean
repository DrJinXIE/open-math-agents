-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0035a
import OAI.Fused.B0036
import Mathlib.Combinatorics.SimpleGraph.Metric
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.Fused.B0035ba

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarTreeNames
section
/-! # Canonical rooted tree certificates for planar port graphs

This is the distance-and-naming step of the proof of the map-labels lemma.
The distance tests force the graph distance. The least port leading closer
to the root determines one parent edge, even in the presence of parallel edges.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

/-- A zero test, a unit difference bound on edges, and descent at every nonroot. -/
structure DistanceChecks (G : SimpleGraph V) (r : V) (d : V → ℕ) : Prop where
  zero : ∀ v, d v = 0 ↔ v = r
  step : ∀ ⦃v w⦄, G.Adj v w → d v ≤ d w + 1
  descend : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ d w < d v

/-- True graph distances satisfy all three local tests on a connected graph. -/
theorem distanceChecks_dist {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    DistanceChecks G r (fun v => G.dist v r) := by
  refine ⟨fun v => hG.dist_eq_zero_iff, ?_, ?_⟩
  · intro v w hvw
    simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hvw, add_comm] using
      hG.dist_triangle (u := v) (v := w) (w := r)
  · intro v hne
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons e p =>
      exact ⟨_, e, (G.dist_le p).trans_lt (by simp [← hp])⟩

/-- Local descent provides a path to the root, and successive edge bounds
bound the recorded distance by the length of every such path. -/
theorem DistanceChecks.eq_dist {G : SimpleGraph V} {r : V} {d : V → ℕ} (h : DistanceChecks G r d) :
    d = fun v => G.dist v r := by
  have path_le {v w : V} (p : G.Walk v w) : d v ≤ p.length + d w := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have := h.step e
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have descend (v : V) : ∃ p : G.Walk v r, p.length ≤ d v := by
    induction v using (measure d).wf.induction with
    | h v ih =>
      by_cases he : v = r
      · subst v; exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨w, e, hw⟩ := h.descend v he
      obtain ⟨p, hp⟩ := ih _ hw
      exact ⟨p.cons e, by simpa only [SimpleGraph.Walk.length_cons] using (by omega : p.length + 1 ≤ d v)⟩
  funext v
  obtain ⟨p,hp⟩ := descend v
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (by simpa [hq, (h.zero r).mpr rfl] using path_le q) ((G.dist_le p).trans hp)

/-- The far endpoint of a port's oriented wire. -/
def otherEnd (G : PortGraph V E) {v : V} (p : G.Port v) : V := G.vertex p.1.1 (!p.1.2)

private theorem exists_port_of_adj (G : PortGraph V E) {v w : V}
    (h : (underlying G.tail G.head).Adj v w) : ∃ p : G.Port v, otherEnd G p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e, false), ht⟩, hh⟩
  · exact ⟨⟨(e, true), ht⟩, hh⟩

/-- The selected parent port leads closer and has the least local number among
all ports doing so. -/
def IsParentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ) (d : V → ℕ)
    (v : V) (p : G.Port v) : Prop :=
  d (otherEnd G p) < d v ∧ ∀ q : G.Port v, d (otherEnd G q) < d v → portNum v p ≤ portNum v q

theorem existsUnique_parentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ)
    (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
    (hd : DistanceChecks (underlying G.tail G.head) r d) (v : V) (hne : v ≠ r) :
    ∃! p, IsParentPort G portNum d v p := by
  classical
  obtain ⟨w, h, hw⟩ := hd.descend v hne
  obtain ⟨p, hp⟩ := exists_port_of_adj G h
  let desc := fun (n : ℕ) => ∃ q : G.Port v, portNum v q = n ∧ d (otherEnd G q) < d v
  have hex : ∃ n, desc n := ⟨_, p, rfl, hp ▸ hw⟩
  obtain ⟨q, hq, hlt⟩ := Nat.find_spec hex
  have hmin : IsParentPort G portNum d v q :=
    ⟨hlt, fun q' hq' => hq ▸ Nat.find_min' hex ⟨q', rfl, hq'⟩⟩
  exact ⟨q, hmin, fun q' hq' => hinj v (le_antisymm (hq'.2 q hlt) (hmin.2 q' hq'.1))⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarTreeTotals
section
/-! # Certifying totals and preorder labels by parent and child equations

A parent map with strictly decreasing depth at every nonroot gives two
well-founded recursions. Totals are computed from the leaves upward and
preorder labels from the root downward. The root's total counts the
contribution of each vertex exactly once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Children of a vertex exclude the root regardless of its stored parent. -/
def treeChildren (r : V) (parent : V → V) (v : V) : Finset V :=
  univ.filter fun w => w ≠ r ∧ parent w = v

/-- Each reported subtree total is the local contribution plus the child totals. -/
def SubtreeTotals (r : V) (parent : V → V) (weight total : V → ℕ) : Prop :=
  ∀ v, total v = weight v + ∑ w ∈ treeChildren r parent v, total w

/-- All subtree equations have a unique simultaneous solution. Strict descent
toward the root is enough; the stored parent of the root is never consulted. -/
theorem existsUnique_subtreeTotals (r : V) (parent : V → V) (depth weight : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! total, SubtreeTotals r parent weight total := by
  let rank (v : V) := (∑ w, depth w) - depth v
  have less {v w : V} (hw : w ∈ treeChildren r parent v) : rank w < rank v := by
    obtain ⟨hne, he⟩ := (mem_filter.mp hw).2
    have hlt := hdepth w hne
    rw [he] at hlt
    have hle : depth w ≤ ∑ x, depth x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
    dsimp [rank]
    omega
  let wf := (measure rank).wf
  let total : V → ℕ := wf.fix fun v ih =>
    weight v + ∑ w : treeChildren r parent v, ih w.val (less w.property)
  have ht : SubtreeTotals r parent weight total := by
    intro v
    dsimp only [total]
    rw [WellFounded.fix_eq]
    exact congrArg (weight v + ·) (sum_coe_sort _ _)
  refine ⟨total, ht, fun t ht' => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    rw [ht' v, ht v]
    exact congrArg (weight v + ·) (sum_congr rfl (fun _ h => ih _ (less h)))

/-- Summing the equations charges every nonroot total once at its parent.
Cancellation leaves exactly the root total. -/
theorem root_total_eq_sum {r : V} {parent : V → V} {weight total : V → ℕ}
    (ht : SubtreeTotals r parent weight total) : total r = ∑ v, weight v := by
  have hchildren (v : V) : treeChildren r parent v = (univ.erase r).filter (parent · = v) := by
    ext w
    simp [treeChildren]
  have h := congrArg (fun t : V → ℕ => ∑ v, t v) (funext ht)
  change ∑ v, total v = ∑ v, (weight v + ∑ w ∈ treeChildren r parent v, total w) at h
  simp only [sum_add_distrib, hchildren, sum_fiberwise] at h
  have := sum_erase_add univ total (mem_univ r)
  omega

/-- Unit local contributions count the vertices at the root. -/
theorem root_subtreeSize_eq_card {r : V} {parent : V → V} {size : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size) : size r = Fintype.card V := by
  simpa using root_total_eq_sum hs

/-- The root is numbered one. Each child's name skips the parent and all
subtrees at earlier parent-side slots. -/
def PreorderNames (r : V) (parent : V → V) (slot size name : V → ℕ) : Prop :=
  name r = 1 ∧ ∀ w, w ≠ r → name w = name (parent w) + 1 +
    ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u

/-- The downward preorder equations have a unique solution for fixed sizes
and parent-side port order. -/
theorem existsUnique_preorderNames (r : V) (parent : V → V) (depth slot size : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! name, PreorderNames r parent slot size name := by
  let offset (w : V) := ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u
  let wf := (measure depth).wf
  let name : V → ℕ := wf.fix fun v ih =>
    if h : v = r then 1 else ih (parent v) (hdepth v h) + 1 + offset v
  have eqn (v : V) : name v = if v = r then 1 else name (parent v) + 1 + offset v := by
    dsimp only [name]
    rw [WellFounded.fix_eq]
    split <;> simp_all
  have hn : PreorderNames r parent slot size name :=
    ⟨by simpa using eqn r, fun w hw => by simpa [hw, offset] using eqn w⟩
  refine ⟨name, hn, fun f hf => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · subst v; exact hf.1.trans hn.1.symm
    rw [hf.2 v hv, hn.2 v hv, ih (parent v) (hdepth v hv)]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPortParents
section
/-! # Parent edges and child order from numbered ports

At each nonroot the least port leading closer to the root fixes the parent
edge. The port at its other end gives the child's place in the parent's
local order. Both ends retain their wire and orientation, including on
graphs with loops and parallel wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open scoped Classical

variable {V E : Type*} (G : PortGraph V E)

/-- The port of the same wire at its opposite end. -/
def reversePort {v : V} (p : G.Port v) : G.Port (otherEnd G p) :=
  ⟨(p.val.1, !p.val.2), rfl⟩

@[simp] theorem otherEnd_reversePort {v : V} (p : G.Port v) :
    otherEnd G (reversePort G p) = v := by
  simpa [otherEnd, reversePort] using p.property

variable (portNum : (v : V) → G.Port v → ℕ)
  (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
  (hd : DistanceChecks (underlying G.tail G.head) r d)

/-- The port with the least number among those leading toward the root. -/
noncomputable def canonicalParentPort (v : V) (hv : v ≠ r) : G.Port v :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose

theorem canonicalParentPort_spec (v : V) (hv : v ≠ r) :
    IsParentPort G portNum d v (canonicalParentPort G portNum hinj hd v hv) :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.1

theorem eq_canonicalParentPort (v : V) (hv : v ≠ r) (p : G.Port v)
    (hp : IsParentPort G portNum d v p) : p = canonicalParentPort G portNum hinj hd v hv :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.2 p hp

/-- Follow the canonical port toward the root; the root is its own parent. -/
noncomputable def canonicalParent (v : V) : V :=
  if hv : v ≠ r then otherEnd G (canonicalParentPort G portNum hinj hd v hv) else r

@[simp] theorem canonicalParent_root : canonicalParent G portNum hinj hd r = r := by
  simp [canonicalParent]

theorem canonicalParent_eq_otherEnd (v : V) (hv : v ≠ r) :
    canonicalParent G portNum hinj hd v =
      otherEnd G (canonicalParentPort G portNum hinj hd v hv) := by
  simp [canonicalParent, hv]

theorem canonicalParent_depth_lt (v : V) (hv : v ≠ r) :
    d (canonicalParent G portNum hinj hd v) < d v := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv]
  exact (canonicalParentPort_spec G portNum hinj hd v hv).1

/-- A child's slot is numbered at its parent. The root has no sibling order
to participate in and is assigned zero. -/
noncomputable def canonicalSiblingSlot (v : V) : ℕ :=
  if hv : v ≠ r then
    portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv))
  else 0

theorem canonicalSiblingSlot_eq (v : V) (hv : v ≠ r) :
    canonicalSiblingSlot G portNum hinj hd v =
      portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv)) := by
  simp [canonicalSiblingSlot, hv]

include hinj in
private theorem otherEnd_eq_of_number_eq {s t : V} (p : G.Port s) (q : G.Port t)
    (hst : s = t) (hn : portNum s p = portNum t q) : otherEnd G p = otherEnd G q := by
  subst t
  exact congrArg (otherEnd G) (hinj s hn)

/-- Distinct children of one parent occupy distinct positions in its port order. -/
theorem canonicalSiblingSlot_injective {v w : V} (hv : v ≠ r) (hw : w ≠ r)
    (hp : canonicalParent G portNum hinj hd v = canonicalParent G portNum hinj hd w)
    (hs : canonicalSiblingSlot G portNum hinj hd v = canonicalSiblingSlot G portNum hinj hd w) :
    v = w := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv,
    canonicalParent_eq_otherEnd G portNum hinj hd w hw] at hp
  rw [canonicalSiblingSlot_eq G portNum hinj hd v hv,
    canonicalSiblingSlot_eq G portNum hinj hd w hw] at hs
  simpa only [otherEnd_reversePort] using
    otherEnd_eq_of_number_eq G portNum hinj
      (reversePort G (canonicalParentPort G portNum hinj hd v hv))
      (reversePort G (canonicalParentPort G portNum hinj hd w hw)) hp hs

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
section
/-! # Bounds for the subtree counts in a planar map certificate

Every child contributes its entire count to its parent. At the root, summing
the local counts groups each wire by its tail and each marked dart by its
incident vertex. This keeps parallel wires and the two ports of a loop distinct.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {r : V} {parent : V → V} {depth weight total : V → ℕ}

/-- Nonnegative subtree totals increase along every parent edge. -/
theorem subtreeTotal_le_parent (ht : SubtreeTotals r parent weight total) {v : V} (hv : v ≠ r) :
    total v ≤ total (parent v) := by
  have hmem : v ∈ treeChildren r parent (parent v) := by simp [treeChildren, hv]
  calc
    total v ≤ ∑ w ∈ treeChildren r parent (parent v), total w :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ ≤ total (parent v) := by rw [ht (parent v)]; omega

/-- Following decreasing depths to the root bounds every accepted count. -/
theorem subtreeTotal_le_root (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent weight total) (v : V) : total v ≤ total r := by
  induction v using (measure depth).wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · exact hv ▸ le_rfl
    · exact (subtreeTotal_le_parent ht hv).trans (ih _ (hd v hv))

theorem subtreeSize_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun _ => 1) total) (v : V) : total v ≤ Fintype.card V :=
  (subtreeTotal_le_root hd ht v).trans_eq (root_subtreeSize_eq_card ht)

variable {A E : Type*} {s : Finset A} {owner : A → V}

/-- Assigning each object to one owner counts exactly the selected objects at the root. -/
theorem rootTotal_eq_card_fibers
    (ht : SubtreeTotals r parent (fun v => (s.filter (fun a => owner a = v)).card) total) :
    total r = s.card :=
  (root_total_eq_sum ht).trans (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

/-- Each certified subtree counts at most all the selected objects. -/
theorem subtreeTotal_le_card_fibers (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun v => (s.filter (fun a => owner a = v)).card) total)
    (v : V) : total v ≤ s.card :=
  (subtreeTotal_le_root hd ht v).trans_eq (rootTotal_eq_card_fibers ht)

variable [Fintype E] (G : PortGraph V E)

omit [Fintype V] in
/-- The local number of outgoing ports is exactly the number of wires with
this tail, even when the other endpoint is the same vertex. -/
theorem count_tail_ports (v : V) :
    (univ.filter (fun p : G.Port v => p.val.2 = false)).card =
      (univ.filter (fun e => G.tail e = v)).card := by
  apply card_bij (fun p _ => p.val.1)
  · intro p hp
    obtain ⟨⟨e, b⟩, hb⟩ := p
    have h : b = false := (mem_filter.mp hp).2
    subst b
    exact mem_filter.mpr ⟨mem_univ _, hb⟩
  · intro p hp q hq he
    exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro e he
    exact ⟨⟨(e, false), (mem_filter.mp he).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

omit [Fintype V] in
/-- Restricting a dart marking to one vertex can be read on just its incident ports. -/
theorem count_marked_ports [DecidableEq E] (marked : Finset (E × Bool)) (v : V) :
    (univ.filter (fun p : G.Port v => p.val ∈ marked)).card =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
  apply card_bij (fun p _ => p.val)
  · exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).2, p.property⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro p hp
    obtain ⟨hm, hv⟩ := mem_filter.mp hp
    exact ⟨⟨p, hv⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩

/-- Each directed wire contributes once at its tail, including a loop. -/
theorem subtreeTailTotal_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun v => (univ.filter (fun e => G.tail e = v)).card) total)
    (v : V) : total v ≤ Fintype.card E :=
  subtreeTotal_le_card_fibers hd ht v

/-- Each marked face minimum is one dart. The bound holds for any set of
marked darts, including the empty marking of a dartless map. -/
theorem subtreeFaceTotal_le_card (marked : Finset (E × Bool))
    (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent
      (fun v => (marked.filter (fun p => G.vertex p.1 p.2 = v)).card) total)
    (v : V) : total v ≤ Fintype.card (E × Bool) :=
  (subtreeTotal_le_card_fibers hd ht v).trans (card_le_univ marked)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPreorderIntervals
section
/-! # Preorder names from the local tree equations

Starting at a vertex's preorder name, the next positions run through the
consecutive intervals belonging to its children, in increasing port order.
At the root these intervals together with the root position fill the entire
range of vertex names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (root : V) (parent : V → V) (slot size name : V → ℕ)
    (hslot : ∀ v, Set.InjOn slot ↑(treeChildren root parent v))
    (hsize : ∀ v, size v = 1 + ∑ w ∈ treeChildren root parent v, size w)
    (hrootSize : size root = Fintype.card V) (hrootName : name root = 1)
    (hname : ∀ w, w ≠ root → name w = name (parent w) + 1 +
      ∑ u ∈ (treeChildren root parent (parent w)).filter (fun u => slot u < slot w), size u)

include hslot hsize hrootSize hrootName hname

/-- The names form the entire interval from one to the number of vertices. -/
theorem preorderName_image_eq :
    Finset.univ.image name = Finset.Ico 1 (1 + Fintype.card V) := by
  classical
  have cover (v : V) : ∀ k < size v, ∃ x, name x = name v + k := by
    induction v using (measure size).wf.induction with
    | h v ih =>
      intro k hk
      cases k with
      | zero => exact ⟨v, by simp⟩
      | succ k =>
        have hs := hsize v
        have hk' : k < ∑ w ∈ treeChildren root parent v, size w := by omega
        obtain ⟨w, hw, hleft, hright⟩ :=
          exists_slot_interval _ slot size (hslot v) hk'
        have hw' : w ≠ root ∧ parent w = v := (Finset.mem_filter.mp hw).2
        have hle := Finset.single_le_sum (f := size) (fun _ _ => Nat.zero_le _) hw
        have hlt : size w < size v := by omega
        let offset := ∑ u ∈ (treeChildren root parent v).filter (fun u => slot u < slot w), size u
        change offset ≤ k at hleft
        change k < offset + size w at hright
        have hn : name w = name v + 1 + offset := by simpa only [hw'.2] using hname w hw'.1
        obtain ⟨x, hx⟩ := ih w hlt (k - offset) (by omega)
        exact ⟨x, by omega⟩
  have sub : Finset.Ico 1 (1 + Fintype.card V) ⊆ Finset.univ.image name := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    obtain ⟨x, hx⟩ := cover root (j - 1) (by omega)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by omega⟩
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  simpa using (Finset.card_image_le (s := Finset.univ) (f := name))

/-- The local preorder numbering equations give an injective vertex name. -/
theorem preorderName_injective : Function.Injective name := by
  have himg := preorderName_image_eq root parent slot size name hslot hsize hrootSize hrootName hname
  have injOn := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := name)
    (by rw [himg]; simp)
  exact fun _ _ h => injOn (Finset.mem_univ _) (Finset.mem_univ _) h

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarNamingCertificates
section
/-! # Unique locally certified vertex names

These are the tree-based records in the proof of the map-labels lemma. The
numbered ports determine the parent map from reported distances alone, so
the size and preorder tests can use the children recognized at each vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} (G : PortGraph V E) (r : V)

/-- Reachability in a rooted port graph gives connectivity of its underlying
simple graph. Loop steps in a walk can be discarded. -/
theorem underlying_connected_of_connectedFrom (h : G.ConnectedFrom r) :
    (underlying G.tail G.head).Connected := by
  apply (underlying G.tail G.head).connected_iff_exists_forall_reachable.mpr
  refine ⟨r, fun v => ?_⟩
  induction h v with
  | refl => exact .rfl
  | @tail x y hxy hstep ih =>
    by_cases he : x = y
    · simpa [← he] using ih
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    apply ih.trans (SimpleGraph.Adj.reachable ?_)
    refine ⟨he, e, ?_⟩
    cases b with
    | false => exact Or.inl ⟨h₁, h₂⟩
    | true => exact Or.inr ⟨h₂, h₁⟩

variable [Fintype V] [DecidableEq V]
variable (portNum : (v : V) → G.Port v → ℕ) (hinj : ∀ v, Function.Injective (portNum v))

/-- The integers each vertex supplies to the tree tests. -/
structure TreeNameRecord (V : Type*) where
  distance : V → ℕ
  size : V → ℕ
  name : V → ℕ

/-- Check the distance locally, choose the least closer port, then check both
the subtree sizes and one-based preorder names by their local equations. -/
structure TreeNameChecks (rec : TreeNameRecord V) : Prop where
  distances : DistanceChecks (underlying G.tail G.head) r rec.distance
  sizes : SubtreeTotals r (canonicalParent G portNum hinj distances) (fun _ => 1) rec.size
  names : PreorderNames r (canonicalParent G portNum hinj distances)
    (canonicalSiblingSlot G portNum hinj distances) rec.size rec.name

/-- Every connected rooted port graph admits exactly one passing set of tree records. -/
theorem existsUnique_treeNameRecord (hconn : G.ConnectedFrom r) :
    ∃! rec, TreeNameChecks G r portNum hinj rec := by
  let d := fun v => (underlying G.tail G.head).dist v r
  have hd : DistanceChecks (underlying G.tail G.head) r d :=
    distanceChecks_dist (underlying_connected_of_connectedFrom G r hconn) r
  let parent := canonicalParent G portNum hinj hd
  let slot := canonicalSiblingSlot G portNum hinj hd
  have hdepth (v : V) (hv : v ≠ r) : d (parent v) < d v := canonicalParent_depth_lt _ _ _ _ v hv
  obtain ⟨size, hs, hsu⟩ := existsUnique_subtreeTotals r parent d (fun _ => 1) hdepth
  obtain ⟨name, hn, hnu⟩ := existsUnique_preorderNames r parent d slot size hdepth
  refine ⟨⟨d, size, name⟩, ⟨hd, hs, hn⟩, ?_⟩
  rintro ⟨d', size', name'⟩ ⟨h₁, h₂, h₃⟩
  obtain rfl : d' = d := h₁.eq_dist
  obtain rfl : size' = size := hsu _ h₂
  obtain rfl : name' = name := hnu _ h₃
  rfl

variable {G r portNum hinj} {rec : TreeNameRecord V} (h : TreeNameChecks G r portNum hinj rec)

include h in
theorem TreeNameChecks.size_root : rec.size r = Fintype.card V := root_subtreeSize_eq_card h.sizes

include h in
private theorem TreeNameChecks.slot_injOn (v : V) :
    Set.InjOn (canonicalSiblingSlot G portNum hinj h.distances)
      ↑(treeChildren r (canonicalParent G portNum hinj h.distances) v) := by
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (Finset.mem_filter.mp hb).2
  exact canonicalSiblingSlot_injective _ _ _ _ ha₁ hb₁ (ha₂.trans hb₂.symm) he

include h in
/-- The verified preorder name supplies an injective key for the patch ordering. -/
theorem TreeNameChecks.name_injective : Function.Injective rec.name :=
  preorderName_injective r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
/-- Exactly the integer names one through the vertex count occur. -/
theorem TreeNameChecks.image_names :
    Finset.univ.image rec.name = Finset.Ico 1 (1 + Fintype.card V) :=
  preorderName_image_eq r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
theorem TreeNameChecks.name_le_card (v : V) : rec.name v ≤ Fintype.card V := by
  have hv := Finset.mem_image_of_mem rec.name (Finset.mem_univ v)
  rw [h.image_names] at hv
  have := (Finset.mem_Ico.mp hv).2
  omega

include h in
theorem TreeNameChecks.distance_lt_card (hconn : G.ConnectedFrom r) (v : V) :
    rec.distance v < Fintype.card V := by
  obtain ⟨p, hp, heq⟩ :=
    (underlying_connected_of_connectedFrom G r hconn).exists_path_of_dist v r
  simpa only [h.distances.eq_dist, ← heq] using hp.length_lt

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchAveraging
section
/-! # Boundary averaging after planar separator deletions

In the proof of the map-labels lemma, the components left after deleting
vertices have total edge boundary at most four times the number of deletions.
Each boundary edge joins a unique surviving component to a deleted vertex.
Parallel edges are counted separately through their identifiers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- The edge identifiers incident to a vertex, ignoring their orientation. -/
def incidentEdges (tail head : E → V) (v : V) : Finset E :=
  univ.filter fun e => tail e = v ∨ head e = v

/-- The edge count is bounded by the port degree used in the manuscript:
a loop contributes two ports but only one edge identifier. -/
theorem card_incidentEdges_le_ports (G : PortGraph V E) (v : V) :
    (incidentEdges G.tail G.head v).card ≤ Fintype.card (G.Port v) := by
  let port (e : incidentEdges G.tail G.head v) : G.Port v :=
    if h : G.tail e = v then ⟨(e, false), h⟩
    else ⟨(e, true), ((mem_filter.mp e.property).2).resolve_left h⟩
  have hport (e : incidentEdges G.tail G.head v) : (port e).val.1 = e.val := by
    dsimp [port]
    split <;> rfl
  simpa using Fintype.card_le_of_injective port (fun e f hef =>
    Subtype.ext ((hport e).symm.trans ((congrArg (fun p : G.Port v => p.val.1) hef).trans (hport f))))

/-- Membership of a surviving block is constant across every surviving edge. -/
def EdgeClosed (tail head : E → V) (S P : Finset V) : Prop :=
  ∀ e, tail e ∈ S → head e ∈ S → (tail e ∈ P ↔ head e ∈ P)

omit [Fintype E] in
/-- A union of components of the induced simple graph is closed across the
original edges, including loops. -/
theorem edgeClosed_of_adj (tail head : E → V) (S P : Finset V)
    (hclosed : ∀ x ∈ P, ∀ y ∈ S, (underlying tail head).Adj x y → y ∈ P) :
    EdgeClosed tail head S P := by
  intro e ht hh
  by_cases he : tail e = head e
  · rw [he]
  have hadj : (underlying tail head).Adj (tail e) (head e) :=
    ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => hclosed _ h _ hh hadj, fun h => hclosed _ h _ ht hadj.symm⟩

/-- The total boundary of separated blocks is charged to edges incident to
deleted vertices. The parameter `Δ` bounds their number at each such vertex. -/
theorem sum_boundary_le_deleted (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (Δ : ℕ)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ Δ) :
    ∑ P ∈ blocks, (boundary tail head R P).card ≤ Δ * D.card := by
  classical
  have hsurv {P : Finset V} (hP : P ∈ blocks) : P ⊆ R \ D := by
    rw [← hcover]
    exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
  have hcross {P : Finset V} (hP : P ∈ blocks) {e : E} (he : e ∈ boundary tail head R P) :
      (tail e ∈ P ∧ head e ∈ D) ∨ (head e ∈ P ∧ tail e ∈ D) := by
    simp only [boundary, mem_filter, mem_univ, true_and, mem_sdiff] at he
    obtain ⟨ht, hr, hn⟩ | ⟨hh, hr, hn⟩ := he
    · refine Or.inl ⟨ht, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (hsurv hP ht) (mem_sdiff.mpr ⟨hr, hd⟩)).mp ht
    · refine Or.inr ⟨hh, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (mem_sdiff.mpr ⟨hr, hd⟩) (hsurv hP hh)).mpr hh
  have hdist : (blocks : Set (Finset V)).PairwiseDisjoint (boundary tail head R) := by
    intro P hP Q hQ hne
    have hpq := disjoint_left.mp (hdisj hP hQ hne)
    apply disjoint_left.mpr
    intro e he he'
    rcases hcross hP he with ⟨ht, hd⟩ | ⟨hh, hd⟩ <;>
      rcases hcross hQ he' with ⟨ht', hd'⟩ | ⟨hh', hd'⟩
    · exact hpq ht ht'
    · exact (mem_sdiff.mp (hsurv hQ hh')).2 hd
    · exact (mem_sdiff.mp (hsurv hQ ht')).2 hd
    · exact hpq hh hh'
  have hsub : blocks.biUnion (boundary tail head R) ⊆ D.biUnion (incidentEdges tail head) := by
    intro e he
    obtain ⟨P, hP, he'⟩ := mem_biUnion.mp he
    rcases hcross hP he' with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact mem_biUnion.mpr ⟨head e, hd, by simp [incidentEdges]⟩
    · exact mem_biUnion.mpr ⟨tail e, hd, by simp [incidentEdges]⟩
  rw [← card_biUnion hdist, Nat.mul_comm]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hdeg)

/-- If the deletion charge fits the boundary budget of the surviving vertices,
one of the nonempty connected blocks is a candidate. -/
theorem exists_candidate_of_deletions (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (K : ℕ) (ε : ℝ) (hsurv : (R \ D).Nonempty)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hblock : ∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ 4)
    (hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card) :
    ∃ P ∈ blocks, Candidate tail head K ε R P := by
  classical
  have hbound := sum_boundary_le_deleted tail head R D blocks 4 hcover hdisj hclosed hdeg
  have hsum : ∑ P ∈ blocks, P.card = (R \ D).card := by
    simpa only [id_eq, ← hcover] using (card_biUnion hdisj).symm
  have hb : blocks.Nonempty := by
    obtain ⟨v, hv⟩ := hsurv
    rw [← hcover] at hv
    obtain ⟨P, hP, _⟩ := mem_biUnion.mp hv
    exact ⟨P, hP⟩
  by_contra! hbad
  have hlarge (P : Finset V) (hP : P ∈ blocks) : ε * P.card < (boundary tail head R P).card := by
    have hsub : P ⊆ R \ D := by
      rw [← hcover]
      exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
    obtain ⟨hne, hconn, hsize⟩ := hblock P hP
    exact lt_of_not_ge fun h => hbad P hP ⟨hne, hsub.trans sdiff_subset, hconn, hsize, h⟩
  have ht := sum_lt_sum_of_nonempty hb hlarge
  rw [← mul_sum, ← Nat.cast_sum, hsum, ← Nat.cast_sum] at ht
  have hn : ((∑ P ∈ blocks, (boundary tail head R P).card : ℕ) : ℝ) ≤ 4 * D.card := by
    exact_mod_cast hbound
  exact (not_lt_of_ge (hn.trans hbudget)) ht

/-- The deletion fraction `ε / (4 + ε)` leaves at least one vertex and pays
for every component boundary at degree four. -/
theorem budget_of_deletion_fraction {R D : Finset V} {ε : ℝ}
    (hR : R.Nonempty) (hD : D ⊆ R) (hε : 0 ≤ ε)
    (hsmall : (D.card : ℝ) ≤ ε / (4 + ε) * R.card) :
    (R \ D).Nonempty ∧ 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
  have hden : 0 < 4 + ε := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hsmall
  have hcard : ((R \ D).card : ℝ) + D.card = R.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hD
  have hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
    rw [← hcard, mul_add] at hsmall
    linarith only [hsmall]
  refine ⟨?_, hbudget⟩
  by_contra he
  have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
  rw [hz, Nat.cast_zero, mul_zero] at hbudget
  have hpos : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
  rw [hz, Nat.cast_zero, zero_add] at hcard
  linarith

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchWiring
section
/-! # Placing port equality checks on triangulation edges

One separator table checks every original wire with those endpoints. This
includes parallel wires in either direction. A wire having a singleton state
space is automatically consistent.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

variable {n : ℕ} {E K : Type*} [CommSemiring K]
variable (G : PortGraph (Fin n) E) (A : E → Type*) (S : ℕ → Type*)
variable (read : (i : Fin n) → S i.val → G.State A i)

/-- Sorted integer endpoints used to assign a wire its triangulation edge. -/
def sortedEnds (e : E) : ℕ × ℕ :=
  (min (G.tail e).val (G.head e).val, max (G.tail e).val (G.head e).val)

private def checkForward (u v : ℕ) (x : S u) (y : S v) : Prop :=
  ∀ (e : E) (hu : (G.tail e).val = u) (hv : (G.head e).val = v),
    read (G.tail e) (hu.symm ▸ x) ⟨(e,false),rfl⟩ =
      read (G.head e) (hv.symm ▸ y) ⟨(e,true),rfl⟩

/-- Local equality factor at a triangulation edge. Each direction checks the
fiber of wires with the indicated tail and head. -/
def edgeFactor (u v : ℕ) (x : S u) (y : S v) : K :=
  if G.checkForward A S read u v x y ∧ G.checkForward A S read v u y x then 1 else 0

/-- At fixed vertex states, the product of the edge tables is the indicator
of compatibility of every original wire assignment. -/
theorem wiring_eq_prod_edgeFactor {lo hi : ℕ} (T : PlanarPatch.Triangulation lo hi)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges) (s : ∀ i, S i) :
    G.wiring (K := K) A (fun i ↦ read i (s i.val)) =
      ∏ uv ∈ T.edges, G.edgeFactor A S read uv.1 uv.2 (s uv.1) (s uv.2) := by
  unfold wiring edgeFactor
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro h ⟨u,v⟩ _
    constructor <;> rintro e ht hh <;> dsimp only at ht hh <;> subst u <;> subst v <;> exact h e
  · intro h e
    by_cases hs : Subsingleton (A e)
    · exact hs.elim _ _
    · have he := h (G.sortedEnds e) (hT e hs)
      by_cases ht : (G.tail e).val ≤ (G.head e).val
      · rw [show G.sortedEnds e = ((G.tail e).val,(G.head e).val) from
          Prod.ext (min_eq_left ht) (max_eq_right ht)] at he
        exact he.1 e rfl rfl
      · have hn := le_of_not_ge ht
        rw [show G.sortedEnds e = ((G.head e).val,(G.tail e).val) from
          Prod.ext (min_eq_right hn) (max_eq_left hn)] at he
        exact he.2 e rfl rfl

/-- Reindex the vertex states by local bijections. The contraction becomes the
sum of vertex-table products times their triangulation edge factors. -/
theorem contraction_eq_triangulation [Fintype E] [∀ e, Fintype (A e)] [∀ i, Fintype (S i)]
    (eqv : ∀ i : Fin n, S i.val ≃ G.State A i) (U : ∀ i, G.State A i → K)
    {lo hi : ℕ} (T : PlanarPatch.Triangulation lo hi)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges)
    (extend : ((i : Fin n) → S i.val) → (i : ℕ) → S i)
    (hext : ∀ x (i : Fin n), extend x i.val = x i) :
    G.contraction U = ∑ x : (i : Fin n) → S i.val,
      (∏ i, U i (eqv i (x i))) *
        ∏ uv ∈ T.edges, G.edgeFactor A S (fun i ↦ eqv i) uv.1 uv.2
          (extend x uv.1) (extend x uv.2) := by
  refine (G.contraction_eq_wiring A U).trans ?_
  symm
  let e : ((i : Fin n) → S i.val) ≃ ((i : Fin n) → G.State A i) := Equiv.piCongrRight eqv
  let B (x : (i : Fin n) → S i.val) := (∏ i, U i (eqv i (x i))) *
    ∏ uv ∈ T.edges, G.edgeFactor A S (fun i ↦ eqv i) uv.1 uv.2 (extend x uv.1) (extend x uv.2)
  let D (y : (i : Fin n) → G.State A i) := G.wiring A y * ∏ i,U i (y i)
  have h (x : (i : Fin n) → S i.val) : B x = D (e x) := by
    have hw := G.wiring_eq_prod_edgeFactor (K := K) A S (fun i ↦ eqv i) T hT (extend x)
    simp only [hext] at hw
    change _ = G.wiring A (fun i ↦ eqv i (x i)) * ∏ i, U i (eqv i (x i))
    rw [hw, mul_comm]
  refine (Fintype.sum_equiv e B D h).trans ?_
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentPortTree
section
/-! # Internal port graph of a pruned trivalent tensor tree

A role is the address of a trivalent table in the ordered tree. Left and
right children are encoded by appending `false` and `true`, respectively.
Each nonroot role supplies one wire directed to its parent. Boundary stubs
have no role, including the free output at the root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The addresses of all branch constructors of the pruned tree. -/
def branchAddresses : {q : ℕ} → TrivalentTree K d q → Finset (List Bool)
  | _, .port _ => ∅
  | _, .branch _ l r =>
    insert [] ((l.branchAddresses.image (List.cons false)) ∪
      (r.branchAddresses.image (List.cons true)))

@[simp] theorem nil_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) :
    [] ∈ (branch B l r).branchAddresses := Finset.mem_insert_self ..

@[simp] theorem left_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    false :: p ∈ (branch B l r).branchAddresses ↔ p ∈ l.branchAddresses := by
  simp [branchAddresses]

@[simp] theorem right_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    true :: p ∈ (branch B l r).branchAddresses ↔ p ∈ r.branchAddresses := by
  simp [branchAddresses]

theorem card_branchAddresses (t : TrivalentTree K d q) : t.branchAddresses.card = t.vertices := by
  induction t with
  | port => rfl
  | branch B l r hl hr =>
    have hd : Disjoint (l.branchAddresses.image (List.cons false))
        (r.branchAddresses.image (List.cons true)) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ h h'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
      simp at h'
    simp [branchAddresses, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ List.cons_injective, hl, hr, vertices]

/-- Deleting the last step of an internal address stays in the internal tree. -/
theorem dropLast_mem_branchAddresses (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.branchAddresses) : p.dropLast ∈ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [branchAddresses] at hp
  | branch B l r hl hr =>
    cases p with
    | nil => simp
    | cons b p =>
      by_cases h : p = []
      · subst p
        simp
      · rw [List.dropLast_cons_of_ne_nil h]
        cases b
        · exact (left_mem_branchAddresses ..).mpr (hl ((left_mem_branchAddresses ..).mp hp))
        · exact (right_mem_branchAddresses ..).mpr (hr ((right_mem_branchAddresses ..).mp hp))

/-- Each role carries one ternary table of the given tree. -/
abbrev Role (t : TrivalentTree K d q) := {p // p ∈ t.branchAddresses}

/-- Each internal wire is indexed by its child role, which differs from the root. -/
abbrev InternalWire (t : TrivalentTree K d q) := {v : t.Role // v.val ≠ []}

theorem card_role (t : TrivalentTree K d q) : Fintype.card t.Role = t.vertices :=
  (Fintype.card_coe _).trans t.card_branchAddresses

/-- The output and the labeled input stubs are external. The remaining wires
join each table to the table reached by dropping its last left/right step. -/
def internalGraph (t : TrivalentTree K d q) : PortGraph t.Role t.InternalWire where
  tail e := e.val
  head e := ⟨e.val.val.dropLast, t.dropLast_mem_branchAddresses e.val.property⟩

/-- The role at the root exists whenever pruning retains two or more input stubs. -/
theorem root_mem_of_two_labels (t : TrivalentTree K d q) (h : 2 ≤ t.labels.length) :
    [] ∈ t.branchAddresses := by
  cases t with
  | port => simp [labels] at h
  | branch => exact nil_mem_branchAddresses ..

/-- Parent wires and address lengths give the internal graph its rooted tree structure. -/
def rootedTreeData (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    PortGraph.RootedTreeData t.internalGraph (⟨[], h⟩ : t.Role) where
  edge :=
    { toFun := fun v => ⟨v.val, fun e => v.property (Subtype.ext e)⟩
      invFun := fun e => ⟨e.val, fun v => e.property (congrArg Subtype.val v)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  side _ := false
  at_child _ := rfl
  depth v := v.val.length
  toward_root v := by
    change v.val.val.dropLast.length < v.val.val.length
    have hn : v.val.val ≠ [] := fun e => v.property (Subtype.ext e)
    have hp := List.length_pos_iff.mpr hn
    rw [List.length_dropLast]
    omega

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentRoleCoefficients
section
/-! # Local tables at the internal addresses of a trivalent tree -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The local tensor with its output, ordered input dimensions, and subtrees. -/
structure BranchData (K : Type*) {V : Type*} (d : V → ℕ) where
  q : ℕ
  i : ℕ
  j : ℕ
  coeff : TriTable K q i j
  left : TrivalentTree K d i
  right : TrivalentTree K d j

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

def rootRole : (branch B l r).Role :=
  ⟨[], nil_mem_branchAddresses ..⟩

def leftRole (v : l.Role) : (branch B l r).Role :=
  ⟨false :: v.val, (left_mem_branchAddresses ..).mpr v.property⟩

def rightRole (v : r.Role) : (branch B l r).Role :=
  ⟨true :: v.val, (right_mem_branchAddresses ..).mpr v.property⟩

@[simp] theorem rootRole_val : (rootRole B l r).val = [] := rfl

@[simp] theorem leftRole_val (v : l.Role) : (leftRole B l r v).val = false :: v.val := rfl

@[simp] theorem rightRole_val (v : r.Role) : (rightRole B l r v).val = true :: v.val := rfl

/-- An internal address is the root or an internal address in exactly one child. -/
def branchRoleEquiv : (branch B l r).Role ≃ Unit ⊕ (l.Role ⊕ r.Role) where
  toFun
    | ⟨[], _⟩ => .inl ()
    | ⟨false :: p, h⟩ => .inr (.inl ⟨p, (left_mem_branchAddresses ..).mp h⟩)
    | ⟨true :: p, h⟩ => .inr (.inr ⟨p, (right_mem_branchAddresses ..).mp h⟩)
  invFun
    | .inl _ => rootRole B l r
    | .inr (.inl v) => leftRole B l r v
    | .inr (.inr v) => rightRole B l r v
  left_inv := by
    rintro ⟨_ | ⟨b,p⟩, _⟩
    · rfl
    · cases b <;> rfl
  right_inv := by
    rintro (⟨⟩ | (v | v)) <;> rfl

@[simp] theorem branchRoleEquiv_rootRole :
    branchRoleEquiv B l r (rootRole B l r) = .inl () := rfl

@[simp] theorem branchRoleEquiv_leftRole (v : l.Role) :
    branchRoleEquiv B l r (leftRole B l r v) = .inr (.inl v) := rfl

@[simp] theorem branchRoleEquiv_rightRole (v : r.Role) :
    branchRoleEquiv B l r (rightRole B l r v) = .inr (.inr v) := rfl

@[simp] theorem branchRoleEquiv_symm_root :
    (branchRoleEquiv B l r).symm (.inl ()) = rootRole B l r := rfl

@[simp] theorem branchRoleEquiv_symm_left (v : l.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inl v)) = leftRole B l r v := rfl

@[simp] theorem branchRoleEquiv_symm_right (v : r.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inr v)) = rightRole B l r v := rfl

end

/-- Recover the actual ordered coefficient tensor at an internal address. -/
def branchAt : {q : ℕ} → (t : TrivalentTree K d q) → t.Role → BranchData K d
  | _, .port _, ⟨_, h⟩ => False.elim (Finset.notMem_empty _ h)
  | _, .branch B l r, ⟨[], _⟩ => ⟨_, _, _, B, l, r⟩
  | _, .branch _ l _, ⟨false :: p, h⟩ =>
    l.branchAt ⟨p, (left_mem_branchAddresses ..).mp h⟩
  | _, .branch _ _ r, ⟨true :: p, h⟩ =>
    r.branchAt ⟨p, (right_mem_branchAddresses ..).mp h⟩

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

@[simp] theorem branchAt_rootRole :
    (branch B l r).branchAt (rootRole B l r) = ⟨q, i, j, B, l, r⟩ := rfl

@[simp] theorem branchAt_leftRole (v : l.Role) :
    (branch B l r).branchAt (leftRole B l r v) = l.branchAt v := rfl

@[simp] theorem branchAt_rightRole (v : r.Role) :
    (branch B l r).branchAt (rightRole B l r v) = r.branchAt v := rfl

end

/-- A uniform bound on the tree dimensions applies to the output at every role. -/
theorem branchAt_q_le (t : TrivalentTree K d q) {m : ℕ} (h : t.Bounded m)
    (v : t.Role) : (t.branchAt v).q ≤ m := by
  induction t with
  | port => exact False.elim (Finset.notMem_empty _ v.property)
  | branch B l r hl hr =>
    obtain ⟨v | (v | v), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v
    · cases v
      exact h.1
    · exact hl h.2.1 v
    · exact hr h.2.2 v

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end
