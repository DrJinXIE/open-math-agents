-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0079x1
import OAI.Fused.B0038x0
import OAI.Fused.B0154
import OAI.Fused.B0097x3
import Mathlib.GroupTheory.Perm.Fin
import OAI.Fused.B0035a
import OAI.Fused.B0040
import OAI.Fused.B0036
import OAI.Fused.B0045

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPortRotation
section
/-! # Balanced separators for spherical port graphs

Turning around each vertex gives a permutation of the darts. Crossing an edge
and turning once gives the face permutation. This realizes a port graph as a
finite rotation system so that the planar separator theorem applies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open HyperbolicObstruction.PictureSwitch
open SpectralBooks.PlanarPatch

variable {V E : Type*} (G : PortGraph V E)

/-- The cyclic successor on ports has exactly one cycle at each nonisolated vertex. -/
structure Rotation where
  turn : Equiv.Perm (E × Bool)
  sameCycle : ∀ a b, turn.SameCycle a b ↔ G.vertex a.1 a.2 = G.vertex b.1 b.2

/-- Switch to the port at the other end of this edge. -/
def cross : Equiv.Perm (E × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by rintro ⟨e, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨e, b⟩; cases b <;> rfl

private theorem cross_sq : (cross (E := E)) * cross = 1 := by
  apply Equiv.ext
  rintro ⟨e, b⟩
  cases b <;> rfl

namespace Rotation

variable {G} (ρ : G.Rotation)

/-- The boundary permutation of an oriented ribbon graph turns immediately
after crossing the edge. -/
def picture : PictureMap (E × Bool) where
  face := ρ.turn * cross
  edge := cross
  edge_sq := cross_sq
  edge_ne := by
    rintro ⟨e, b⟩ h
    have := congrArg Prod.snd h
    cases b <;> contradiction

@[simp] theorem picture_vertex : ρ.picture.vertex = ρ.turn := by
  change (ρ.turn * cross) * cross = ρ.turn
  rw [mul_assoc, cross_sq, mul_one]

/-- Map each vertex to its literal dart cycle. All vertices are incident when
a connected graph has more than one vertex. -/
noncomputable def vertexCycle (hp : ∀ v, Nonempty (G.Port v)) (v : V) : ρ.picture.GraphVertex :=
  ρ.picture.vertexClass (Classical.choice (hp v)).val

@[simp] theorem vertexCycle_port (hp : ∀ v, Nonempty (G.Port v)) (p : E × Bool) :
    ρ.vertexCycle hp (G.vertex p.1 p.2) = ρ.picture.vertexClass p := by
  apply (ρ.picture.vertexClass_eq_iff _ _).mpr
  rw [ρ.picture_vertex, ρ.sameCycle]
  exact (Classical.choice (hp _)).property

theorem vertexCycle_injective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Injective (ρ.vertexCycle hp) := by
  intro v w h
  have h' := (ρ.picture.vertexClass_eq_iff _ _).mp h
  rw [ρ.picture_vertex, ρ.sameCycle] at h'
  exact (Classical.choice (hp v)).property.symm.trans (h'.trans (Classical.choice (hp w)).property)

/-- Parallel edges retain their darts, and loops induce no simple adjacency. -/
noncomputable def graphHom (hp : ∀ v, Nonempty (G.Port v)) :
    underlying G.tail G.head →g ρ.picture.underlyingGraph where
  toFun := ρ.vertexCycle hp
  map_rel' := by
    rintro v w ⟨hne, e, he⟩
    refine ⟨(ρ.vertexCycle_injective hp).ne hne, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(e, false), (ρ.vertexCycle_port hp (e, false)).symm,
        (ρ.vertexCycle_port hp (e, true)).symm⟩
    · exact ⟨(e, true), (ρ.vertexCycle_port hp (e, true)).symm,
        (ρ.vertexCycle_port hp (e, false)).symm⟩

theorem ports_nonempty [Nontrivial V] (hc : (underlying G.tail G.head).Preconnected) (v : V) :
    Nonempty (G.Port v) := by
  obtain ⟨w, _, e, he⟩ := hc.exists_adj_of_nontrivial v
  rcases he with ⟨hh, _⟩ | ⟨_, hh⟩
  · exact ⟨(e, false), hh⟩
  · exact ⟨(e, true), hh⟩

variable [DecidableEq E] [Fintype E] [DecidableEq V]

/-- The hereditary separator bound follows from genus zero of the rotation
system. The subsingleton case also includes the isolated root with no darts. -/
theorem balancedSeparators (hc : (underlying G.tail G.head).Connected)
    (hg : ρ.picture.GenusZero) (S : Finset V) :
    BalancedSeparators (underlying G.tail G.head) S 11 := by
  classical
  intro T _ hn
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine ⟨T, Finset.Subset.refl _, ∅, ?_, ?_, ?_⟩
    · rw [Finset.sdiff_self]
      exact ⟨by simp, by simp, by simp, by simp, by simp⟩
    · have hcard : T.card = 1 := by
        have hle := Finset.card_le_one_of_subsingleton T
        have hpos := Finset.card_pos.mpr hn
        omega
      rw [hcard]
      norm_num
    · simp
  | inr h =>
    let hp := ports_nonempty hc.preconnected
    obtain ⟨D, hD, hcost, hparts⟩ := HyperbolicObstruction.PlanarRecursion.component_separator_pullback
      _ _ (ρ.graphHom hp) (ρ.vertexCycle_injective hp) 11 (ρ.picture.genusZero_component_separator hg) T
    obtain ⟨blocks, hblocks⟩ := componentPieces_exists (underlying G.tail G.head) (T \ D)
    refine ⟨D, hD, blocks, hblocks, ?_, ?_⟩
    · calc
        (D.card : ℝ) ≤ 11 * (Nat.sqrt T.card : ℝ) := by exact_mod_cast hcost
        _ ≤ 11 * Real.sqrt T.card := by gcongr; exact Real.nat_sqrt_le_real_sqrt
    · intro P hP
      have hp := hblocks.subset P hP
      have hh := hparts P (hp.trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hp hv)).2) (hblocks.connected P hP).preconnected
      omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPortEuler
section
/-!
# Euler's test on the port graph

For a connected rotation system with edges, its vertex cycles are the
graph vertices, and its darts give two representatives of each edge. The
count of certified face minima therefore gives the exact graph-level Euler
test. For the isolated vertex, the convention of one exterior face is used.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

private theorem port_eq_of_number_eq (num : (v : V) → G.Port v ↪ Fin 4)
    {v w : V} (p : G.Port v) (q : G.Port w) (hv : v = w)
    (hn : num v p = num w q) : p.val = q.val := by
  subst w
  exact congrArg Subtype.val ((num v).injective hn)

/-- Name a port by the name of its incident vertex followed by its number
there. Injectivity holds for the two distinct ports of a loop as well. -/
def namedPortKey (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) :
    (E × Bool) ↪ (ℕ ×ₗ Fin 4) where
  toFun d := toLex (key (G.vertex d.1 d.2), num _ ⟨d, rfl⟩)
  inj' := by
    intro a b h
    have h₁ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).1) h
    have h₂ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).2) h
    exact port_eq_of_number_eq G num ⟨a, rfl⟩ ⟨b, rfl⟩ (key.injective h₁) h₂

/-- The exact port order used to identify the least port on a face. -/
@[instance_reducible] def namedPortOrder (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) : LinearOrder (E × Bool) :=
  LinearOrder.lift' (G.namedPortKey key num) (G.namedPortKey key num).injective

theorem namedPortOrder_lt (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) (a b : E × Bool) :
    letI := G.namedPortOrder key num
    a < b ↔ key (G.vertex a.1 a.2) < key (G.vertex b.1 b.2) ∨
      (key (G.vertex a.1 a.2) = key (G.vertex b.1 b.2) ∧ num _ ⟨a, rfl⟩ < num _ ⟨b, rfl⟩) :=
  Prod.Lex.toLex_lt_toLex

namespace Rotation

open Equiv HyperbolicObstruction.PictureSwitch PlanarPatch

variable {G} (ρ : G.Rotation)

theorem nonempty_ports_of_connected [Nonempty E] (hc : (underlying G.tail G.head).Connected)
    (v : V) : Nonempty (G.Port v) := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨(Classical.choice ‹Nonempty E›, false), Subsingleton.elim _ _⟩
  | inr h => exact ports_nonempty hc.preconnected v

variable [DecidableEq E] [Fintype E]

omit [DecidableEq E] [Fintype E] in
/-- Every vertex-cycle in the picture is the cycle of an original vertex. -/
theorem vertexCycle_bijective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Bijective (ρ.vertexCycle hp) := by
  refine ⟨ρ.vertexCycle_injective hp, ?_⟩
  intro a
  induction a using Quotient.inductionOn with
  | h p => exact ⟨G.vertex p.1 p.2, ρ.vertexCycle_port hp p⟩

omit [DecidableEq E] in
/-- All the darts of a connected graph with edges belong to a single
component of the picture. -/
theorem picture_component_card [Nonempty E] (hc : (underlying G.tail G.head).Connected) :
    Nat.card (Quotient ρ.picture.components) = 1 := by
  let hp := nonempty_ports_of_connected hc
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ (Classical.choice ‹Nonempty E›, false)⟩⟩
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | h p q =>
    apply Quotient.sound
    apply (ρ.picture.underlying_reachable_iff p q).mp
    have h := (hc (G.vertex p.1 p.2) (G.vertex q.1 q.2)).map (ρ.graphHom hp)
    change ρ.picture.underlyingGraph.Reachable (ρ.vertexCycle hp (G.vertex p.1 p.2))
      (ρ.vertexCycle hp (G.vertex q.1 q.2)) at h
    simpa only [vertexCycle_port] using h

variable [Fintype V]

/-- The vertex term in the side-pairing Euler formula is the graph's actual
vertex count when every vertex is incident to a port. -/
theorem picture_vertex_count (hp : ∀ v, Nonempty (G.Port v)) :
    cycles ρ.picture.vertex = (Fintype.card V : ℤ) := by
  rw [cycles_eq_card_classes]
  have he := Nat.card_congr (Equiv.ofBijective (ρ.vertexCycle hp) (ρ.vertexCycle_bijective hp))
  exact_mod_cast he.symm.trans Nat.card_eq_fintype_card

omit [DecidableEq E] [Fintype E] in
private theorem isolated_vertex_card [IsEmpty E] (hc : (underlying G.tail G.head).Connected) :
    Fintype.card V = 1 := by
  have hg : underlying G.tail G.head = ⊥ := by
    ext v w
    simp [underlying]
  rw [hg] at hc
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_eq_one_iff_unique.mpr (SimpleGraph.connected_bot_iff.mp hc)

omit [Fintype V] in
private theorem picture_genusZero_of_no_edges [IsEmpty E] : ρ.picture.GenusZero := by
  simp [PictureMap.GenusZero, PictureMap.euler, cycles_eq_card_classes]

/-- With the manuscript's single-face convention on the isolated vertex, the
reported graph counts test precisely genus zero of the connected rotation system. -/
theorem certifiedEuler_iff_genusZero [LinearOrder (E × Bool)]
    (hc : (underlying G.tail G.head).Connected) {record : (E × Bool) → (E × Bool) × ℕ}
    (h : PlanarFace.Valid ρ.picture.face record) :
    (Fintype.card V : ℤ) - Fintype.card E + PlanarFace.faceCount record = 2 ↔ ρ.picture.GenusZero := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
    rw [isolated_vertex_card hc]
    simp [PlanarFace.faceCount_dartless, ρ.picture_genusZero_of_no_edges]
  | inr hE =>
    have hcounts := ρ.picture_vertex_count (nonempty_ports_of_connected hc)
    have hfaces := PlanarFace.faceCount_eq_cycles h
    rw [hfaces, ← hcounts, PictureMap.GenusZero, PictureMap.euler, ρ.picture_component_card hc]
    simp only [cycles_eq_card_classes, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarNumberedRotation
section
/-! # The rotation obtained by reading port numbers cyclically -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : PortGraph V E)

/-- The ports at each vertex are numbered consecutively, starting from zero. -/
abbrev Numbering := (v : V) → G.Port v ≃ Fin (Fintype.card (G.Port v))

namespace Numbering

variable {G} (num : G.Numbering)

/-- The next local port number, with wrapping at the last port. -/
def successor (v : V) : Perm (G.Port v) := (num v).symm.permCongr (finRotate _)

private def groupPorts : (Σ v, G.Port v) ≃ E × Bool :=
  Equiv.sigmaFiberEquiv (fun p : E × Bool => G.vertex p.1 p.2)

/-- Apply the cyclic successor in the appropriate vertex fiber. -/
def turn : Perm (E × Bool) :=
  (groupPorts (G := G)).permCongr (Equiv.sigmaCongrRight num.successor)

theorem turn_port {v : V} (p : G.Port v) : num.turn p.val = (num.successor v p).val := by
  rcases p with ⟨p, rfl⟩
  rfl

private theorem finRotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

/-- The cyclic order obtained from port numbers has precisely the vertex fibers as cycles. -/
def rotation : G.Rotation where
  turn := num.turn
  sameCycle := by
    intro a b
    constructor
    · intro h
      apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm V))
        (j := fun p => G.vertex p.1 p.2) ?_ h)
      intro p
      have ht := num.turn_port (⟨p, rfl⟩ : G.Port (G.vertex p.1 p.2))
      change G.vertex (num.turn p).1 (num.turn p).2 = G.vertex p.1 p.2
      rw [ht]
      exact (num.successor _ ⟨p, rfl⟩).property
    · intro h
      let v := G.vertex a.1 a.2
      let f : Fin (Fintype.card (G.Port v)) → E × Bool := fun i => ((num v).symm i).val
      have hh : ∀ i, f (finRotate _ i) = num.turn (f i) := by
        intro i
        rw [show num.turn (f i) = _ from num.turn_port ((num v).symm i)]
        simp [f, successor]
      have t := semiconj_perm_sameCycle hh
        (finRotate_sameCycle (num v ⟨a, rfl⟩) (num v ⟨b, h.symm⟩))
      simpa [f] using t

end Numbering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCanonicalPartition
section
/-! # Canonical small-boundary patch partitions of spherical port graphs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

universe u v

/-- There is a uniform size bound for a nonempty connected candidate in every
nonempty induced subgraph of a spherical port graph of maximum degree four. -/
theorem uniform_spherical_candidates (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) (E : Type v) [DecidableEq V] [DecidableEq E] [Fintype E]
      (G : PortGraph V E) (ρ : G.Rotation), (underlying G.tail G.head).Connected →
      ρ.picture.GenusZero → (∀ v, Fintype.card (G.Port v) ≤ 4) →
      ∀ R : Finset V, R.Nonempty → ∃ P, Candidate G.tail G.head K ε R P := by
  have hδ : 0 < ε / (4 + ε) := by positivity
  obtain ⟨K, split⟩ := exists_smallPieces_of_balancedSeparators.{u} 11 _ (by norm_num) hδ
  refine ⟨K, ?_⟩
  intro V E _ _ _ G ρ hc hg hdeg R hR
  obtain ⟨D, hDR, blocks, hb, hsize, hcost⟩ := split V _ R (ρ.balancedSeparators hc hg R)
  have hcover : blocks.biUnion id = R \ D := by
    ext x
    exact Finset.mem_biUnion.trans ⟨fun ⟨P, hP, hx⟩ => hb.subset P hP hx, hb.cover x⟩
  obtain ⟨hsurv, hbudget⟩ := budget_of_deletion_fraction hR hDR hε.le hcost
  obtain ⟨P, _, hP⟩ := exists_candidate_of_deletions G.tail G.head R D blocks K ε hsurv
    hcover hb.disjoint (fun P hP => edgeClosed_of_adj _ _ _ _ (hb.closed P hP))
    (fun P hP => ⟨Finset.nonempty_coe_sort.mp (hb.connected P hP).nonempty, hb.connected P hP, hsize P hP⟩)
    (fun v _ => (card_incidentEdges_le_ports G v).trans (hdeg v)) hbudget
  exact ⟨P, hP⟩

/-- The canonical patch families on a spherical map partition its vertices,
cut at most `ε |V|` edge identifiers, and have uniquely accepted removal
records. The cutoff is fixed before the map or its vertex bound is given. -/
theorem uniform_spherical_patch_partition (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
      (G : PortGraph V E) (ρ : G.Rotation), (underlying G.tail G.head).Connected →
      ρ.picture.GenusZero → (∀ v, Fintype.card (G.Port v) ≤ 4) →
      ∀ (key : V ↪ ℕ) (N : ℕ), Fintype.card V ≤ N →
        let vertices : Finset V := Finset.univ
        let blocks := canonicalBlocks key G.tail G.head K ε vertices N
        blocks.biUnion id = vertices ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ P ∈ blocks, P.Nonempty ∧ Connected G.tail G.head P ∧ P.card ≤ K) ∧
        ((crossing G.tail G.head vertices blocks).card : ℝ) ≤ ε * Fintype.card V ∧
        ∃! record : V → ℕ × ℕ, RecordsValid key (candidatesOn G.tail G.head K ε) vertices N record := by
  obtain ⟨K, hk⟩ := uniform_spherical_candidates.{u,v} ε hε
  refine ⟨K, ?_⟩
  intro V E _ _ _ _ G ρ hc hg hdeg key N hN
  let C := candidatesOn G.tail G.head K ε
  have hex := hk V E G ρ hc hg hdeg
  have hsound : ∀ ⦃R P⦄, P ∈ C R → P.Nonempty ∧ P ⊆ R :=
    fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩
  have hnon : ∀ ⦃R⦄, R.Nonempty → (C R).Nonempty := by
    intro R hR
    obtain ⟨P, hp⟩ := hex R hR
    exact ⟨P, mem_candidatesOn.mpr hp⟩
  have hn : (Finset.univ : Finset V).card ≤ N := by simpa using hN
  obtain ⟨cover, disj, sizes, bound⟩ :=
    (canonical_peeling key G.tail G.head K ε Finset.univ (fun R _ => hex R) hn).partition
  obtain ⟨record, hrecord⟩ := exists_recordsValid key C hsound hnon hn
  refine ⟨cover, disj, sizes, by simpa using bound, record, hrecord, ?_⟩
  intro other hother
  exact funext fun v => recordsValid_unique key C hsound hnon hother hrecord v (Finset.mem_univ _)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarFaceTotals
section
/-! # The root Euler test from local port counts

At a vertex each outgoing port contributes one wire, and each port reporting
itself as face minimum contributes one marked dart. The two subtree totals
aggregate these local contributions. A connected map whose root has no ports
uses the single exterior face.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : PortGraph V E) {r : V} {parent : V → V} {depth total : V → ℕ}

/-- The wire contribution counts only tail ports at this vertex. -/
def edgeWeight (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => p.val.2 = false)).card

theorem edgeTotal_root_eq (ht : SubtreeTotals r parent (edgeWeight G) total) :
    total r = Fintype.card E := by
  simp only [SubtreeTotals, edgeWeight, count_tail_ports] at ht
  exact rootTotal_eq_card_fibers (s := univ) (owner := G.tail) (parent := parent) ht

theorem edgeTotal_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (edgeWeight G) total) (v : V) : total v ≤ Fintype.card E :=
  (subtreeTotal_le_root hd ht v).trans_eq (edgeTotal_root_eq G ht)

/-- The adjustment for a root of degree zero uses only its own port count. -/
def observedFaces (root : V) (rawFaces : ℕ) : ℕ :=
  if Fintype.card (G.Port root) = 0 then 1 else rawFaces

variable [LinearOrder (E × Bool)]

/-- The face contribution counts the ports reporting themselves as the minimum. -/
def faceWeight (record : E × Bool → (E × Bool) × ℕ) (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => (record p.val).1 = p.val)).card

/-- The raw face total counts each reported minimum once at its own vertex. -/
theorem rawFaceTotal_root_eq (record : E × Bool → (E × Bool) × ℕ)
    (ht : SubtreeTotals r parent (faceWeight G record) total) :
    total r = (univ.filter (fun d => (record d).1 = d)).card := by
  let _ : DecidableEq E := Classical.decEq E
  let marked := univ.filter (fun d => (record d).1 = d)
  have hweight (v : V) : faceWeight G record v =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
    rw [← count_marked_ports G marked v]
    apply congrArg card
    ext p
    simp [marked]
  calc
    total r = marked.card := rootTotal_eq_card_fibers (s := marked)
      (owner := fun p : E × Bool => G.vertex p.1 p.2) (parent := parent)
      (by simpa only [SubtreeTotals, hweight] using ht)
    _ = _ := congrArg card (by ext d; simp [marked])

theorem rawFaceTotal_le_card (record : E × Bool → (E × Bool) × ℕ)
    (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (faceWeight G record) total) (v : V) :
    total v ≤ Fintype.card (E × Bool) :=
  (subtreeTotal_le_root hd ht v).trans ((rawFaceTotal_root_eq G record ht).le.trans (card_le_univ _))

/-- The root recovers precisely the face count including the isolated vertex. -/
theorem observedFaces_eq_faceCount (hc : (underlying G.tail G.head).Connected)
    {record : E × Bool → (E × Bool) × ℕ} (ht : SubtreeTotals r parent (faceWeight G record) total) :
    observedFaces G r (total r) = PlanarFace.faceCount record := by
  cases isEmpty_or_nonempty E with
  | inl hempty =>
    simp [observedFaces, PlanarFace.faceCount_dartless]
  | inr hne =>
    have := PortGraph.Rotation.nonempty_ports_of_connected hc r
    simp [observedFaces, PlanarFace.faceCount, rawFaceTotal_root_eq G record ht]

/-- Checking the three local aggregate records at the root implements the
integer Euler test on the rotation system. -/
theorem rootEuler_iff_genusZero [DecidableEq E] (ρ : G.Rotation)
    (hc : (underlying G.tail G.head).Connected) {record : E × Bool → (E × Bool) × ℕ}
    (hrec : PlanarFace.Valid ρ.picture.face record) {size edges faces : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size)
    (he : SubtreeTotals r parent (edgeWeight G) edges)
    (hf : SubtreeTotals r parent (faceWeight G record) faces) :
    (size r : ℤ) - edges r + observedFaces G r (faces r) = 2 ↔ ρ.picture.GenusZero := by
  rw [root_subtreeSize_eq_card hs, edgeTotal_root_eq G he, observedFaces_eq_faceCount G hc hf]
  exact ρ.certifiedEuler_iff_genusZero hc hrec

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
section
/-! # The finite set of rooted, numbered spherical maps

A map includes the edge directions and the consecutive numbers of all ports.
A drawing supplies no extra data. The root and port numbers make the
isomorphism between any two named presentations unique.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

variable {V E W D X Y : Type*}

/-- A connected, rooted, oriented multigraph with at most four numbered ports
at each vertex. The root supplies a vertex even when the graph has no edges. -/
structure RootedMap (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] where
  graph : PortGraph V E
  root : V
  num : graph.Numbering
  degree : ∀ v, Fintype.card (graph.Port v) ≤ 4
  connected : graph.ConnectedFrom root

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]
variable [Fintype X] [Fintype Y] [DecidableEq X]
variable (M : RootedMap V E) (H : RootedMap W D)

/-- The genus of the rotation determined by the numbering is zero. -/
def Spherical [DecidableEq E] : Prop := M.num.rotation.picture.GenusZero

/-- The root flag and port directions read in order of the port numbers. -/
def typeAt (v : V) : MapType where
  degree := ⟨_, Nat.lt_succ_of_le (M.degree v)⟩
  root := decide (v = M.root)
  direction i := ((M.num v).symm i).val.2

/-- Number of the given end of an oriented edge at its incident vertex. -/
def portNumber (e : E) (b : Bool) : ℕ := (M.num _ ⟨(e,b),rfl⟩).val

theorem portNumber_injective {e d : E} {b : Bool}
    (hv : M.graph.vertex e b = M.graph.vertex d b)
    (hn : M.portNumber e b = M.portNumber d b) : e = d := by
  have h := port_eq_of_number_eq' ⟨(e,b),rfl⟩ ⟨(d,b),rfl⟩ hv hn
  exact congrArg Prod.fst h
where
  port_eq_of_number_eq' {v w : V} (p : M.graph.Port v) (q : M.graph.Port w)
      (h : v = w) (hs : (M.num v p).val = (M.num w q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num v).injective (Fin.ext hs))

/-- A named presentation satisfies the graph-level Euler test exactly when it
is spherical, including the convention at an isolated root. -/
theorem spherical_iff_euler [DecidableEq E] [LinearOrder (E × Bool)]
    {record : E × Bool → (E × Bool) × ℕ}
    (h : PlanarFace.Valid M.num.rotation.picture.face record) :
    M.Spherical ↔ (Fintype.card V : ℤ) - Fintype.card E + PlanarFace.faceCount record = 2 :=
  (M.num.rotation.certifiedEuler_iff_genusZero
    (PlanarPatch.underlying_connected_of_connectedFrom _ _ M.connected) h).symm

/-- A map isomorphism preserves the root, orientation, and each port number. -/
@[ext] structure Iso where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (M.graph.vertex e b) = H.graph.vertex (edge e) b
  root : vertex M.root = H.root
  number : ∀ e b, M.portNumber e b = H.portNumber (edge e) b

namespace Iso

variable {M H} {T : RootedMap X Y}

def refl (M : RootedMap V E) : Iso M M :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

def symm (f : Iso M H) : Iso H M where
  vertex := f.vertex.symm
  edge := f.edge.symm
  incidence e b := by
    apply f.vertex.injective
    simpa using (f.incidence (f.edge.symm e) b).symm
  root := f.vertex.symm_apply_eq.mpr f.root.symm
  number e b := by simpa using (f.number (f.edge.symm e) b).symm

def trans (f : Iso M H) (g : Iso H T) : Iso M T where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  incidence e b := (congrArg g.vertex (f.incidence e b)).trans (g.incidence _ _)
  root := (congrArg g.vertex f.root).trans g.root
  number e b := (f.number e b).trans (g.number _ _)

/-- The isomorphism supplies the incidence-by-incidence covering used in
the pinning argument. -/
def covering (f : Iso M H) : Covering M.graph H.graph where
  vertexName := f.vertex
  edgeName := f.edge
  incidence := f.incidence
  lift d b v hv := by
    refine ⟨f.edge.symm d, ⟨f.vertex.injective ?_, f.edge.apply_symm_apply _⟩, ?_⟩
    · simpa [f.incidence] using hv.symm
    · exact fun e he => f.edge.eq_symm_apply.mpr he.2

/-- Pinning identifies even parallel edges and the separate ports of loops. -/
instance : Subsingleton (Iso M H) where
  allEq f g := by
    obtain ⟨hv,he⟩ := f.covering.names_unique g.covering H.portNumber
      (fun _ _ _ => H.portNumber_injective) (fun e b => (f.number e b).symm.trans (g.number e b))
      M.connected (f.root.trans g.root.symm)
    exact Iso.ext (Equiv.ext (congrFun hv)) (Equiv.ext (congrFun he))

/-- A consistent covering preserving the numbered ports, with exactly one
preimage of the root, identifies the two maps. -/
def ofCovering (f : Covering M.graph H.graph) (root : f.vertexName M.root = H.root)
    (pinned : ∃! v, f.vertexName v = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edgeName e) b) :
    Iso M H :=
  let h := f.bijective_names H.connected pinned
  ⟨Equiv.ofBijective _ h.1, Equiv.ofBijective _ h.2, f.incidence, root, number⟩

end Iso

private instance : Finite (PortGraph V E) :=
  Finite.of_injective (fun G : PortGraph V E => (G.tail, G.head)) (by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    simpa using h)

instance : Finite (RootedMap V E) :=
  Finite.of_injective (fun M : RootedMap V E => (⟨M.graph, (M.root, M.num)⟩ :
    Σ G : PortGraph V E, V × G.Numbering)) (by
      rintro ⟨G,r,n,d,c⟩ ⟨G',r',n',d',c'⟩ h
      cases h
      rfl)

end RootedMap

/-- A representative with finite integer vertex and edge names. Both
cardinalities are bounded because each edge uses two ports. -/
structure MapRep (N : ℕ) where
  vertexCount : Fin (N+1)
  edgeCount : Fin (2*N+1)
  map : RootedMap (Fin vertexCount.val) (Fin edgeCount.val)
  spherical : map.Spherical

namespace MapRep

variable {N : ℕ}

instance : Finite (MapRep N) :=
  Finite.of_injective (fun M : MapRep N => (⟨M.vertexCount, M.edgeCount, M.map⟩ :
    Σ n : Fin (N+1), Σ e : Fin (2*N+1), RootedMap (Fin n.val) (Fin e.val))) (by
      rintro ⟨v,e,m,h⟩ ⟨v',e',m',h'⟩ h
      cases h
      rfl)

def isoSetoid (N : ℕ) : Setoid (MapRep N) where
  r M H := Nonempty (RootedMap.Iso M.map H.map)
  iseqv := ⟨fun M => ⟨.refl M.map⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end MapRep

/-- The manuscript's finite set `𝓜_N` of spherical maps up to isomorphism. -/
abbrev MapClass (N : ℕ) := Quotient (MapRep.isoSetoid N)

namespace MapClass

variable {N : ℕ}

noncomputable instance : Fintype (MapClass N) := Fintype.ofFinite _

/-- Equality of map classes is equivalent to an incidence-, numbering-, and
root-preserving isomorphism of their representatives. -/
theorem eq_iff_iso (M H : MapRep N) :
    (Quotient.mk (MapRep.isoSetoid N) M = Quotient.mk _ H) ↔ Nonempty (RootedMap.Iso M.map H.map) :=
  Quotient.eq

end MapClass
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinGeometry
section
/-! # The rooted rectangular grid with numbered ports

Horizontal edges point to the right, and vertical edges point down. At a
crossing the ports appear in left, top, right, bottom order. Each end of
a line has a single port.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace GridPin

open PortGraph

abbrev Vertex (m n : ℕ) := (Fin m × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin m × Fin n))
abbrev Edge (m n : ℕ) := (Fin m × Fin (n+1)) ⊕ (Fin n × Fin (m+1))

variable {m n : ℕ}

abbrev rowEnd (i : Fin m) (b : Bool) : Vertex m n := Sum.inl (i,b)
abbrev colEnd (j : Fin n) (b : Bool) : Vertex m n := Sum.inr (Sum.inl (j,b))
abbrev cell (i : Fin m) (j : Fin n) : Vertex m n := Sum.inr (Sum.inr (i,j))
abbrev hor (i : Fin m) (k : Fin (n+1)) : Edge m n := Sum.inl (i,k)
abbrev ver (j : Fin n) (k : Fin (m+1)) : Edge m n := Sum.inr (j,k)

def graph (m n : ℕ) : PortGraph (Vertex m n) (Edge m n) where
  tail := Sum.elim (fun (i,k) => Fin.cases (rowEnd i false) (cell i) k)
    (fun (j,k) => Fin.cases (colEnd j false) (fun i => cell i j) k)
  head := Sum.elim (fun (i,k) => Fin.lastCases (rowEnd i true) (cell i) k)
    (fun (j,k) => Fin.lastCases (colEnd j true) (fun i => cell i j) k)

abbrev arity : Vertex m n → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr _) => 4

def dart : (v : Vertex m n) → Fin (arity v) → Edge m n × Bool
  | .inl (i,false), _ => (hor i 0,false)
  | .inl (i,true), _ => (hor i (Fin.last n),true)
  | .inr (.inl (j,false)), _ => (ver j 0,false)
  | .inr (.inl (j,true)), _ => (ver j (Fin.last m),true)
  | .inr (.inr (i,j)), r => ![(hor i j.castSucc,true), (ver j i.castSucc,true),
                                (hor i j.succ,false), (ver j i.succ,false)] r

theorem dart_incident (v : Vertex m n) (r : Fin (arity v)) :
    (graph m n).vertex (dart v r).1 (dart v r).2 = v := by
  rcases v with ⟨i, _|_⟩ | (⟨j, _|_⟩ | ⟨i,j⟩)
  all_goals first | rfl | (change Fin 4 at r; fin_cases r <;> simp [dart, PortGraph.vertex, graph]) |
    simp [dart, PortGraph.vertex, graph]

private theorem dart_injective (v : Vertex m n) : Function.Injective (dart v) := by
  rcases v with ⟨i,b⟩ | (⟨j,b⟩ | ⟨i,j⟩)
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · change Function.Injective (fun r : Fin 4 => dart (cell i j) r)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [dart]

private theorem dart_surjective (p : Edge m n × Bool) :
    ∃ r, dart ((graph m n).vertex p.1 p.2) r = p := by
  rcases p with ⟨⟨i,k⟩ | ⟨j,k⟩, _|_⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(2 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (rowEnd i true) (cell i) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(0 : Fin 4),rfl⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(3 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (colEnd j true) (fun i => cell i j) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(1 : Fin 4),rfl⟩

/-- The four crossing ports are explicitly numbered. Unary vertices have number zero. -/
noncomputable def ports (v : Vertex m n) : Fin (arity v) ≃ (graph m n).Port v :=
  Equiv.ofBijective (fun r => ⟨dart v r, dart_incident v r⟩)
    ⟨fun _ _ h => dart_injective v (congrArg Subtype.val h), by
      rintro ⟨p,rfl⟩
      obtain ⟨r,hr⟩ := dart_surjective p
      exact ⟨r, Subtype.ext hr⟩⟩

theorem port_card (v : Vertex m n) : Fintype.card ((graph m n).Port v) = arity v := by
  simpa using Fintype.card_congr (ports v).symm

noncomputable def numbering (m n : ℕ) : (graph m n).Numbering :=
  fun v => (ports v).symm.trans (finCongr (port_card v).symm)

theorem degree_bound (v : Vertex m n) : Fintype.card ((graph m n).Port v) ≤ 4 := by
  rw [port_card]
  rcases v with _ | (_ | _) <;> simp [arity]

theorem vertex_count (m n : ℕ) : Fintype.card (Vertex m n) = m*n + 2*(m+n) := by
  simp [Vertex]
  omega

theorem edge_count (m n : ℕ) : Fintype.card (Edge m n) = m*(n+1) + n*(m+1) := by
  simp [Edge]

@[simp] theorem hor_tail_zero (i : Fin m) :
    (graph m n).tail (hor i 0) = rowEnd i false := rfl
@[simp] theorem hor_tail_succ (i : Fin m) (j : Fin n) :
    (graph m n).tail (hor i j.succ) = cell i j := rfl
@[simp] theorem hor_head_last (i : Fin m) :
    (graph m n).head (hor i (Fin.last n)) = rowEnd i true := by
  simp [graph, hor, Fin.lastCases_last]
@[simp] theorem hor_head_cast (i : Fin m) (j : Fin n) :
    (graph m n).head (hor i j.castSucc) = cell i j := by
  simp [graph, hor, Fin.lastCases_castSucc]
@[simp] theorem ver_tail_zero (j : Fin n) :
    (graph m n).tail (ver j 0) = colEnd j false := rfl
@[simp] theorem ver_tail_succ (j : Fin n) (i : Fin m) :
    (graph m n).tail (ver j i.succ) = cell i j := rfl
@[simp] theorem ver_head_last (j : Fin n) :
    (graph m n).head (ver j (Fin.last m)) = colEnd j true := by
  simp [graph, ver, Fin.lastCases_last]
@[simp] theorem ver_head_cast (j : Fin n) (i : Fin m) :
    (graph m n).head (ver j i.castSucc) = cell i j := by
  simp [graph, ver, Fin.lastCases_castSucc]

private theorem forward (e : Edge m n) :
    (graph m n).Adj ((graph m n).tail e) ((graph m n).head e) :=
  ⟨e, false, rfl, rfl⟩

private theorem backward (e : Edge m n) :
    (graph m n).Adj ((graph m n).head e) ((graph m n).tail e) :=
  ⟨e, true, rfl, rfl⟩

/-- Every grid vertex is reachable from the first crossing when both classes are nonempty. -/
theorem connected (m n : ℕ) : (graph (m+1) (n+1)).ConnectedFrom (cell 0 0) := by
  let G := graph (m+1) (n+1)
  have vert (j : Fin (n+1)) (i : Fin m) : G.Adj (cell i.castSucc j) (cell i.succ j) := by
    have h := forward (ver j i.castSucc.succ)
    rw [ver_tail_succ, Fin.succ_castSucc, ver_head_cast] at h
    exact h
  have horiz (i : Fin (m+1)) (j : Fin n) : G.Adj (cell i j.castSucc) (cell i j.succ) := by
    have h := forward (hor i j.castSucc.succ)
    rw [hor_tail_succ, Fin.succ_castSucc, hor_head_cast] at h
    exact h
  have cross (i : Fin (m+1)) (j : Fin (n+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i j) := by
    have col0 (i : Fin (m+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i 0) :=
      Fin.inductionOn i .refl fun t ih => ih.tail (vert 0 t)
    exact Fin.inductionOn j (col0 i) fun t ih => ih.tail (horiz i t)
  rintro (⟨i,_|_⟩ | (⟨j,_|_⟩ | ⟨i,j⟩))
  · apply (cross i 0).tail
    have h := backward (hor i (0 : Fin (n+1)).castSucc)
    rw [hor_head_cast, Fin.castSucc_zero, hor_tail_zero] at h
    exact h
  · apply (cross i (Fin.last n)).tail
    have h := forward (hor i (Fin.last n).succ)
    rw [hor_tail_succ, Fin.succ_last, hor_head_last] at h
    exact h
  · apply (cross 0 j).tail
    have h := backward (ver j (0 : Fin (m+1)).castSucc)
    rw [ver_head_cast, Fin.castSucc_zero, ver_tail_zero] at h
    exact h
  · apply (cross (Fin.last m) j).tail
    have h := forward (ver j (Fin.last m).succ)
    rw [ver_tail_succ, Fin.succ_last, ver_head_last] at h
    exact h
  · exact cross i j

end GridPin

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinFaces
section
/-! # Sphericity of the rectangular grid

The numbered rotation gives a distinct face for each elementary square and one
further face touching a unary endpoint. These already reach the upper bound on
Euler characteristic for a connected rotation system.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open PortGraph Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {m n : ℕ}

def rooted (m n : ℕ) : RootedMap (Vertex (m+1) (n+1)) (Edge (m+1) (n+1)) :=
  ⟨graph _ _, cell 0 0, numbering _ _, degree_bound, connected _ _⟩

private theorem turn_cell (i : Fin m) (j : Fin n) (r : Fin 4) :
    (numbering m n).turn (dart (cell i j) r) = dart (cell i j) (finRotate 4 r) := by
  let v := cell i j
  let p := ports v r
  have h := (numbering m n).turn_port p
  change (numbering m n).turn p.val = _
  rw [h]
  change (((ports v) _) : (graph m n).Port v).val = _
  dsimp [Numbering.successor, numbering, p]
  simp only [Equiv.symm_apply_apply]
  apply congrArg (fun k : Fin 4 => dart (cell i j) k)
  apply Fin.ext
  exact rotate_cast (port_card v).symm r
where
  rotate_cast {a b : ℕ} (e : a = b) (i : Fin a) :
      (finRotate b (Fin.cast e i)).val = (finRotate a i).val := by subst b; rfl

private abbrev face (m n : ℕ) := (rooted m n).num.rotation.picture.face

/-- The four outgoing darts of the unit square, starting at its top left and
going down the left side. -/
private def boundary (i : Fin m) (j : Fin n) : Fin 4 → Edge (m+1) (n+1) × Bool :=
  ![dart (cell i.castSucc j.castSucc) 3, dart (cell i.succ j.castSucc) 2,
    dart (cell i.succ j.succ) 1, dart (cell i.castSucc j.succ) 0]

private theorem face_boundary (i : Fin m) (j : Fin n) (r : Fin 4) :
    face m n (boundary i j r) = boundary i j (finRotate 4 r) := by
  fin_cases r
  · exact turn_cell i.succ j.castSucc 1
  · exact turn_cell i.succ j.succ 0
  · exact turn_cell i.castSucc j.succ 3
  · exact turn_cell i.castSucc j.castSucc 2

private theorem square_closed (i : Fin m) (j : Fin n) (x : Edge (m+1) (n+1) × Bool)
    (h : (face m n).SameCycle (boundary i j 0) x) : ∃ r, boundary i j r = x := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨finRotate 4 r, by rw [← face_boundary, hr, pow_succ', mul_apply]⟩

private def outside (m n : ℕ) : Edge (m+1) (n+1) × Bool := (hor 0 0, false)

private theorem outside_ne (i : Fin m) (j : Fin n) (r : Fin 4) :
    boundary i j r ≠ outside m n := by
  fin_cases r <;> simp [boundary, dart, outside, hor, ver]

private theorem square_injective (i : Fin m) (j : Fin n) (i' : Fin m) (j' : Fin n) (r : Fin 4)
    (h : boundary i j r = boundary i' j' 0) : (i,j) = (i',j') := by
  fin_cases r <;> simp [boundary, dart, hor, ver] at h
  exact Prod.ext h.2 h.1

private def rep (m n : ℕ) : Option (Fin m × Fin n) → Edge (m+1) (n+1) × Bool
  | none => outside m n
  | some (i,j) => boundary i j 0

private theorem faces_lower (m n : ℕ) : (m*n+1 : ℕ) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by
  let f (a : Option (Fin m × Fin n)) := Quotient.mk (SameCycle.setoid (face m n)) (rep m n a)
  have hinj : Function.Injective f := by
    intro a b h
    have hcycle := Quotient.exact h
    rcases a with _ | ⟨i,j⟩ <;> rcases b with _ | ⟨i',j'⟩
    · rfl
    · obtain ⟨r,hr⟩ := square_closed i' j' _ (Equiv.Perm.SameCycle.symm hcycle)
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact (outside_ne _ _ _ hr).elim
    · obtain ⟨r,hr⟩ := square_closed i j _ hcycle
      exact congrArg some (square_injective _ _ _ _ _ hr)
  simpa using Nat.card_le_card_of_injective f hinj

theorem spherical (m n : ℕ) : (rooted m n).Spherical := by
  let ρ := (rooted m n).num.rotation
  have conn := PlanarPatch.underlying_connected_of_connectedFrom _ _ (connected m n)
  have comp : Nat.card (Quotient ρ.picture.components) = 1 :=
    ρ.picture_component_card conn
  have vert := ρ.picture_vertex_count (Rotation.nonempty_ports_of_connected conn)
  have low := faces_lower m n
  change ρ.picture.GenusZero
  apply le_antisymm ρ.picture.euler_le
  rw [comp, PictureMap.euler, vert, vertex_count, cycles_eq_card_classes,
    Fintype.card_prod, Fintype.card_bool, edge_count]
  push_cast
  have hh : ((m:ℤ)*n+1) ≤ Nat.card (Quotient (SameCycle.setoid (face m n))) := by exact_mod_cast low
  change (m:ℤ)*n+1 ≤ Nat.card (Quotient (SameCycle.setoid ρ.picture.face)) at hh
  change (m:ℤ)*n+1 ≤ Nat.card (VertexClasses ρ.picture.face) at hh
  ring_nf at hh ⊢
  omega

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinTables
section
/-! # Local entries of the independent-set grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open scoped BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- The horizontal and vertical wire labels, reindexed by oriented edges. -/
def assignments : IndependentSetGrid.Wires m n ≃ (Edge m n → Bool) where
  toFun w := Sum.elim (Function.uncurry w.1) (Function.uncurry w.2)
  invFun a := (fun i k => a (hor i k), fun j k => a (ver j k))
  left_inv _ := rfl
  right_inv a := funext fun e => by rcases e with ⟨i,k⟩ | ⟨j,k⟩ <;> rfl

/-- Variable tables at the entrances, all-one exits, and crossover
tables testing graph edges at the intersections. -/
def entry (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (v : Vertex m n) → (Fin (arity v) → Bool) → R
  | .inl (i,false), x => left i (x 0)
  | .inl (_,true), _ => 1
  | .inr (.inl (j,false)), x => top j (x 0)
  | .inr (.inl (_,true)), _ => 1
  | .inr (.inr (i,j)), x => IndependentSetGrid.crossing (E i j) (x 0) (x 1) (x 2) (x 3)

def table (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R)
    (v : Vertex m n) (a : (graph m n).Port v → Bool) : R :=
  entry E left top v (fun r => a (ports v r))

/-- The literal port-graph contraction equals the segment-indexed grid sum. -/
theorem contraction_eq_grid (E : Fin m → Fin n → Prop)
    (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (graph m n).contraction (A := fun _ => Bool) (table E left top) =
      IndependentSetGrid.contraction E left (fun _ _ => 1) top (fun _ _ => 1) := by
  classical
  unfold PortGraph.contraction IndependentSetGrid.contraction
  symm
  let : DecidableEq (Edge m n) := fun _ _ => Classical.propDecidable _
  refine Fintype.sum_equiv (assignments (m:=m) (n:=n)) _ _ ?_
  intro w
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, table,
    entry, mul_one, one_mul, PortGraph.atVertex, ports, Equiv.ofBijective_apply,
    dart, assignments,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  ac_rfl

theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    (graph m n).contraction (A := fun _ => Bool)
      (table E (fun i b => MvPolynomial.X (Sum.inl i,b)) (fun j b => MvPolynomial.X (Sum.inr j,b))) =
    IndependentSetGrid.polynomial (R := R) E :=
  (contraction_eq_grid _ _ _).trans (IndependentSetGrid.contraction_eq_polynomial _)

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecord
section
/-! # Canonical records of bounded, numbered old patches

A record lists the old vertex types and full certificates in name order.
An involution on the actual numbered darts represents internal mate pairs;
its fixed darts are the individually distinguished stubs. Each internal wire
is named by its outgoing dart, even at a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- The numbered ports of a finite list of vertex types. -/
abbrev PatchDart {n : ℕ} (θ : Fin n → MapType) := Σ v, Fin (θ v).degree.val

def PatchDart.side {n : ℕ} {θ : Fin n → MapType} (p : PatchDart θ) : Bool :=
  (θ p.1).direction p.2

/-- The finite combinatorial part of an old patch record. Fixed darts are
stubs. Distinct darts paired by the involution must have opposite directions. -/
structure PatchShape (K : ℕ) where
  size : Fin (K+1)
  positive : 0 < size.val
  typeAt : Fin size.val → MapType
  opposite : Equiv.Perm (PatchDart typeAt)
  involutive : Function.Involutive opposite
  direction : ∀ p, opposite p ≠ p → (opposite p).side = !p.side

namespace PatchShape

variable {K : ℕ} (R : PatchShape K)
abbrev Vertex := Fin R.size.val
abbrev Dart := PatchDart R.typeAt
abbrev Stub := {p : R.Dart // R.opposite p = p}
/-- The tail of a nonfixed pair supplies a canonical internal wire name. -/
abbrev Wire := {p : R.Dart // R.opposite p ≠ p ∧ p.side = false}

def toPiece : OpenPiece R.Stub where
  Vertex := R.Vertex
  Edge := R.Wire
  graph := ⟨fun e => e.val.1, fun e => (R.opposite e.val).1⟩
  attach s := s.val.1

/-- Read a dart from its internal wire and side, or from its stub name. -/
def read : (R.Wire × Bool) ⊕ R.Stub → R.Dart
  | .inl (e,false) => e.val
  | .inl (e,true) => R.opposite e.val
  | .inr s => s.val

theorem read_bijective : Function.Bijective R.read := by
  have hn (e : R.Wire) : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
    rw [R.involutive]
    exact e.property.1.symm
  have ht (e : R.Wire) : (R.opposite e.val).side = true := by
    rw [R.direction _ e.property.1, e.property.2]
    rfl
  constructor
  · rintro (⟨e,(_|_)⟩|s) (⟨f,(_|_)⟩|t) h
    · exact congrArg (fun e : R.Wire => Sum.inl (e,false)) (Subtype.ext h)
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, e.property.2] at this)
    · change e.val = t.val at h
      exact False.elim (e.property.1 (by rw [h, t.property]))
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, f.property.2] at this)
    · exact congrArg (fun e : R.Wire => Sum.inl (e,true)) (Subtype.ext (R.opposite.injective h))
    · change R.opposite e.val = t.val at h
      exact False.elim (hn e (by rw [h, t.property]))
    · change s.val = f.val at h
      exact False.elim (f.property.1 (by rw [← h, s.property]))
    · change s.val = R.opposite f.val at h
      exact False.elim (hn f (by rw [← h, s.property]))
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro p
    by_cases hp : R.opposite p = p
    · exact ⟨.inr ⟨p,hp⟩,rfl⟩
    cases hs : p.side with
    | false => exact ⟨.inl (⟨p,hp,hs⟩,false),rfl⟩
    | true =>
      exact ⟨.inl (⟨R.opposite p, by rw [R.involutive]; exact Ne.symm hp,
        by rw [R.direction _ hp, hs]; rfl⟩,true),R.involutive _⟩

/-- Every port used when reassembling a piece is exactly one original
numbered port; neither unused slots nor extra stub names can be read. -/
def endEquiv : (R.toPiece.Edge × Bool) ⊕ R.Stub ≃ R.Dart :=
  Equiv.ofBijective R.read R.read_bijective

@[simp] theorem read_internal_owner (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).1 = R.toPiece.graph.vertex e b := by cases b <;> rfl

@[simp] theorem read_stub_owner (s : R.Stub) :
    (R.read (.inr s)).1 = R.toPiece.attach s := rfl

@[simp] theorem read_internal_side (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).side = b := by
  cases b
  · exact e.property.2
  · exact (R.direction _ e.property.1).trans (by rw [e.property.2]; rfl)

instance : Finite (PatchShape K) :=
  Finite.of_injective (fun R : PatchShape K =>
    (⟨R.size, R.typeAt, R.opposite⟩ : Σ n : Fin (K+1), Σ θ : Fin n.val → MapType, Equiv.Perm (PatchDart θ))) (by
      rintro ⟨n,h,t,o,i,d⟩ ⟨n',h',t',o',i',d'⟩ he
      cases he
      rfl)

noncomputable instance : Fintype (PatchShape K) := Fintype.ofFinite _

end PatchShape

/-- The certificates retain their entire alphabet, including the old vertex
name. This permits one common record per labelled patch. -/
structure PatchRecord (K : ℕ) (A : Type*) where
  shape : PatchShape K
  label : shape.Vertex → A

namespace PatchRecord

variable {K : ℕ} {A : Type*} (R : PatchRecord K A)

abbrev toPiece := R.shape.toPiece

/-- Canonical format and all old tests inspectable inside a single record.
Exterior wire tests refer to the records of the two corresponding stubs. -/
structure Valid {I : Type*} (name : A → ℕ) (patch : A → I)
    (vertex : MapType → A → Prop) (edge : Fin 4 → Fin 4 → A → A → Prop) : Prop where
  sorted : StrictMono (fun i => name (R.label i))
  commonPatch : ∀ i j, patch (R.label i) = patch (R.label j)
  connected : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected
  uniqueRoot : ∀ i j, (R.shape.typeAt i).root = true → (R.shape.typeAt j).root = true → i = j
  vertexTests : ∀ i, vertex (R.shape.typeAt i) (R.label i)
  edgeTests : ∀ e : R.shape.Wire, let p := e.val; let q := R.shape.opposite p
    edge (p.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt p.1).degree.isLt))
      (q.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt q.1).degree.isLt)) (R.label p.1) (R.label q.1)

private def equivSigma : PatchRecord K A ≃ Σ s : PatchShape K, s.Vertex → A where
  toFun r := ⟨r.shape, r.label⟩
  invFun r := ⟨r.1, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Fintype A] : Fintype (PatchRecord K A) :=
  Fintype.ofEquiv _ equivSigma.symm

/-- The only fields whose range grows with the old map are the at most `K`
full vertex certificates. The number of shapes depends on `K` alone. -/
theorem card_le [Fintype A] [Nonempty A] :
    Fintype.card (PatchRecord K A) ≤ Fintype.card (PatchShape K) * Fintype.card A ^ K := by
  rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : PatchShape K, Fintype.card A ^ K := by
      apply Finset.sum_le_sum
      intro s _
      simp only [Fintype.card_fun, PatchShape.Vertex, Fintype.card_fin]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ s.size.isLt)
    _ = _ := by simp

/-- The actual radius-`2K+2` certificate alphabet of the map-labels lemma
therefore gives a polynomial-size catalogue, with exponent depending only on `K`. -/
theorem full_card_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Fintype.card (PatchRecord K (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2))) ≤
      (2*N) ^ (Nat.clog 2 (Fintype.card (PatchShape K)) + (80 * 5^(2*K+2)) * K) := by
  let : Nonempty (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2)) :=
    ⟨(default, fun _ => none)⟩
  have hc := PortView.card_le_pow (2*K+2) hN (PlanarCertSize.baseAlphabet_card_le hN)
  have hs := (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card (PatchShape K))).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ 2*N) _)
  exact (card_le (K := K)).trans (by rw [pow_add, pow_mul]; exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hc _))

end PatchRecord
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsCore
section
/-! # Canonical records for rooted, numbered maps

The root-size and Euler checks use the very same tree as the preorder
certificate. Face minima are ordered by the certified names and the
actual port numbers. The patch records are indexed by those names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize
universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E)

/-- Embed the consecutive port numbers in the four-slot alphabet. -/
def slots : M.graph.FourPortNumbering :=
  fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tree uses the same order as the local tensor ports. -/
def slotNat (v : V) (p : M.graph.Port v) : ℕ := (M.num v p).val

theorem slotNat_injective (v : V) : Function.Injective (M.slotNat v) :=
  fun _ _ h => (M.num v).injective (Fin.ext h)

abbrev NameChecks (rec : TreeNameRecord V) :=
  TreeNameChecks M.graph M.root M.slotNat M.slotNat_injective rec

/-- All fields before replacing the face-minimum dart by its two integer coordinates. -/
@[ext] structure Certificate (V E : Type*) extends TreeNameRecord V where
  face : E × Bool → (E × Bool) × ℕ
  edges : V → ℕ
  faces : V → ℕ
  patch : V → ℕ × ℕ

variable [DecidableEq E]

/-- Tests on the unpacked records, with a single certified preorder shared by
the face, subtree, and patch checks. -/
structure CertificateChecks (N K : ℕ) (ε : ℝ) (c : Certificate V E) : Prop where
  tree : M.NameChecks c.toTreeNameRecord
  cap : c.size M.root ≤ N
  face : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
         PlanarFace.Valid M.num.rotation.picture.face c.face
  edges : SubtreeTotals M.root
    (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
    (edgeWeight M.graph) c.edges
  faces : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
          SubtreeTotals M.root
            (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
            (faceWeight M.graph c.face) c.faces
  euler : (c.size M.root : ℤ) - c.edges M.root + observedFaces M.graph M.root (c.faces M.root) = 2
  patches : RecordsValid ⟨c.name, tree.name_injective⟩
    (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N c.patch

theorem CertificateChecks.member {N K : ℕ} {ε : ℝ} {c : Certificate V E}
    (h : M.CertificateChecks N K ε c) : Fintype.card V ≤ N ∧ M.Spherical := by
  let := M.graph.namedPortOrder ⟨c.name, h.tree.name_injective⟩ M.slots
  exact ⟨h.tree.size_root ▸ h.cap,
    (rootEuler_iff_genusZero M.graph M.num.rotation
      (underlying_connected_of_connectedFrom _ _ M.connected) h.face h.tree.sizes h.edges h.faces).mp h.euler⟩

/-- The separator supplies a single patch bound for all sizes and maps. -/
def HasCandidates (K : ℕ) (ε : ℝ) : Prop :=
  ∀ R : Finset V, R.Nonempty → ∃ P, Candidate M.graph.tail M.graph.head K ε R P

omit [DecidableEq E] in
theorem CertificateChecks.unique {N K : ℕ} {ε : ℝ} (hcand : M.HasCandidates K ε)
    {c c' : Certificate V E} (h : M.CertificateChecks N K ε c) (h' : M.CertificateChecks N K ε c') :
    c = c' := by
  rcases c with ⟨a, f, e, b, p⟩
  rcases c' with ⟨a', f', e', b', p'⟩
  obtain rfl : a' = a := (existsUnique_treeNameRecord _ _ _ _ M.connected).unique h'.tree h.tree
  let := M.graph.namedPortOrder ⟨a'.name, h.tree.name_injective⟩ M.slots
  obtain rfl : f' = f := funext fun d => (h'.face.eq_canonical d).trans (h.face.eq_canonical d).symm
  have depth := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  obtain rfl : e' = e := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.edges h.edges
  obtain rfl : b' = b := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.faces h.faces
  obtain rfl : p' = p := funext fun x => recordsValid_unique _ _
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    h'.patches h.patches x (Finset.mem_univ x)
  rfl

/-- A spherical map under the size cap has exactly one simultaneous solution
of the tree, face, Euler, and removal-round equations. -/
theorem existsUnique_certificate {N K : ℕ} {ε : ℝ} (hN : Fintype.card V ≤ N)
    (hs : M.Spherical) (hcand : M.HasCandidates K ε) :
    ∃! c, M.CertificateChecks N K ε c := by
  obtain ⟨a, ht, -⟩ := existsUnique_treeNameRecord M.graph M.root M.slotNat M.slotNat_injective M.connected
  let key : V ↪ ℕ := ⟨a.name, ht.name_injective⟩
  let := M.graph.namedPortOrder key M.slots
  let φ := M.num.rotation.picture.face
  let f := fun d => (PlanarFace.leastPort φ d, PlanarFace.forwardDistance φ d)
  have hf : PlanarFace.Valid φ f := PlanarFace.canonical_valid φ
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective ht.distances
  obtain ⟨e, he, -⟩ := existsUnique_subtreeTotals M.root _ _ (edgeWeight M.graph) hd
  obtain ⟨b, hb, -⟩ := existsUnique_subtreeTotals M.root _ _ (faceWeight M.graph f) hd
  obtain ⟨p, hp⟩ := exists_recordsValid key (candidatesOn M.graph.tail M.graph.head K ε)
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    (show (Finset.univ : Finset V).card ≤ N by simpa using hN)
  let c : Certificate V E := ⟨a, f, e, b, p⟩
  have hc : M.CertificateChecks N K ε c :=
    ⟨ht, ht.size_root.trans_le hN, hf, he, hb,
      (rootEuler_iff_genusZero M.graph M.num.rotation
        (underlying_connected_of_connectedFrom _ _ M.connected) hf ht.sizes he hb).mpr hs, hp⟩
  exact ⟨c, hc, fun _ h => h.unique M hcand hc⟩

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ReplacementConnected
section
/-!
# Connectivity and size of a patch replacement

Contracting each patch to a point gives the graph of occurrences with one
edge per paired wire. Walks in the old map project to this graph. They lift
to the replacement by walking inside a connected piece between successive
stubs. In a connected graph with more than one occurrence each occurrence
has a stub, so the local vertex estimates sum to at most twice the cut size.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

universe u
variable {V E J : Type u} {S : J → Type u}

private theorem reverse_walk (G : PortGraph V E) {x y : V}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.head ⟨e,!b,rfl,by simp⟩

namespace StubPairing

variable (C : StubPairing S)

/-- Graph on occurrences with one edge for each exterior wire. -/
def occurrenceGraph : PortGraph J C.Wire :=
  ⟨fun e => (C.ends (e,false)).1, fun e => (C.ends (e,true)).1⟩

@[simp] theorem occurrenceGraph_vertex (e : C.Wire) (b : Bool) :
    C.occurrenceGraph.vertex e b = (C.ends (e,b)).1 := by cases b <;> rfl

variable (P : ∀ j, OpenPiece (S j))

/-- Contract an assembled walk onto its sequence of occurrences, dropping
the steps on internal wires. -/
theorem project_walk {x y : Vertex P}
    (h : Relation.ReflTransGen (C.assemble P).Adj x y) :
    Relation.ReflTransGen C.occurrenceGraph.Adj x.1 y.1 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨(e | ⟨j,e⟩),b,rfl,rfl⟩ := h
    · exact ih.tail ⟨e,b,by cases b <;> rfl,by cases b <;> rfl⟩
    · simpa only [vertex_internal] using ih

/-- Connectivity of a decoded assembly implies connectivity of its
occurrences, because each occurrence supplies a role. -/
theorem occurrence_connected {x : Vertex P} (h : (C.assemble P).ConnectedFrom x)
    (represented : ∀ j, Nonempty (P j).Vertex) : C.occurrenceGraph.ConnectedFrom x.1 := by
  intro j
  exact C.project_walk P (h ⟨j,(represented j).some⟩)

/-- Walks inside a replacement tree remain walks after gluing. -/
theorem lift_piece_walk (j : J) {v w : (P j).Vertex}
    (h : Relation.ReflTransGen (P j).graph.Adj v w) :
    Relation.ReflTransGen (C.assemble P).Adj ⟨j,v⟩ ⟨j,w⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.tail ⟨.inr ⟨j,e⟩,b,C.vertex_internal P j e b,C.vertex_internal P j e (!b)⟩

/-- Given connected replacements, any chosen role in the root occurrence
connects the assembled graph. -/
theorem assemble_connected {j₀ : J} (v₀ : (P j₀).Vertex)
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r) :
    (C.assemble P).ConnectedFrom ⟨j₀,v₀⟩ := by
  have inside (j : J) (x y : (P j).Vertex) :
      Relation.ReflTransGen (C.assemble P).Adj ⟨j,x⟩ ⟨j,y⟩ := by
    obtain ⟨r,hr⟩ := hpiece j
    exact C.lift_piece_walk P j ((reverse_walk _ (hr x)).trans (hr y))
  rintro ⟨j,w⟩
  induction hocc j with
  | refl => exact inside _ _ _
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    have step : (C.assemble P).Adj (C.outside P e b) (C.outside P e (!b)) :=
      ⟨.inl e,b,C.vertex_exterior P e b,C.vertex_exterior P e (!b)⟩
    cases b <;> exact ((ih _).tail step).trans (inside _ _ _)

include C in
/-- A single occurrence has no exterior wires. -/
theorem isEmpty_stub_of_subsingleton [Subsingleton J] (j : J) : IsEmpty (S j) := by
  constructor
  intro s
  let e := (C.ends.symm ⟨j,s⟩).1
  exact C.cross e (Subsingleton.elim _ _)

/-- Every occurrence in a connected graph with at least two occurrences
meets an exterior wire. -/
theorem nonempty_stub [Nontrivial J] {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀) (j : J) : Nonempty (S j) := by
  obtain ⟨k,hk⟩ := exists_ne j
  have h := (reverse_walk _ (hocc j)).trans (hocc k)
  rcases h.cases_head with heq | ⟨l,⟨e,b,he,_⟩,_⟩
  · exact (hk heq.symm).elim
  · rw [occurrenceGraph_vertex] at he
    exact he ▸ ⟨(C.ends (e,b)).2⟩

/-- The old root occurrence marks precisely its chosen replacement role. -/
theorem existsUnique_marked {j₀ : J} (role : ∀ j, (P j).Vertex) :
    ∃! x : Vertex P, x.1 = j₀ ∧ x.2 = role x.1 := by
  refine ⟨⟨j₀,role j₀⟩, ⟨rfl,rfl⟩, ?_⟩
  rintro ⟨j,v⟩ ⟨hj,hv⟩
  change j = j₀ at hj
  subst j₀
  exact congrArg (Sigma.mk j) hv

variable [Fintype J] [∀ j, Fintype (S j)]

/-- The number of vertices after replacement satisfies the bound of the
compression step, including the single scalar patch. -/
theorem card_assemble_le {a N : ℕ} (ha : 0 < a) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : Fintype.card C.Wire * (2*a) ≤ N) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  rw [Fintype.card_sigma]
  rcases subsingleton_or_nontrivial J with hs | hn
  · let : Unique J := ⟨⟨j₀⟩,fun _ => Subsingleton.elim _ _⟩
    have := C.isEmpty_stub_of_subsingleton j₀
    have h : Fintype.card (P j₀).Vertex ≤ 1 := by simpa using localSize j₀
    rw [Fintype.sum_unique]
    exact h.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (Nat.le_div_iff_mul_le ha).2
    have hsum : (∑ j, Fintype.card (P j).Vertex) ≤ ∑ j, Fintype.card (S j) := by
      apply Finset.sum_le_sum
      intro j _
      have := C.nonempty_stub hocc j
      have hpos : 1 ≤ Fintype.card (S j) := Fintype.card_pos
      simpa only [max_eq_right hpos] using localSize j
    have hcard := Fintype.card_congr C.ends
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma] at hcard
    calc
      _ ≤ (∑ j, Fintype.card (S j)) * a := Nat.mul_le_mul_right a hsum
      _ = Fintype.card C.Wire * (2*a) := by rw [← hcard, Nat.mul_assoc]
      _ ≤ N := cutSize

/-- Real-valued separator budgets with ε = 1/(2a) give the integral
floor bound on the assembled vertex set. -/
theorem card_assemble_le_of_cut_budget {a N n : ℕ} (ha : 0 < a) (hn : n ≤ N) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : (Fintype.card C.Wire : ℝ) ≤ 1 / (2 * (a : ℝ)) * n) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  apply C.card_assemble_le P ha hocc localSize
  rw [one_div, inv_mul_eq_div] at cutSize
  have h := (le_div_iff₀ (show (0 : ℝ) < 2 * a by positivity)).mp cutSize
  exact le_trans (by exact_mod_cast h : Fintype.card C.Wire * (2*a) ≤ n) hn

/-- At each vertex, the chosen consecutive numbering is a numbering of its
local internal darts and attached stubs. -/
abbrev LocalPort (j : J) (v : (P j).Vertex) :=
  (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v}

theorem card_assemble_port (j : J) (v : (P j).Vertex) :
    Fintype.card ((C.assemble P).Port ⟨j,v⟩) = Fintype.card (LocalPort P j v) :=
  Fintype.card_congr (C.portEquiv P j v)

/-- Any degree bound on the local port set holds at the assembled vertex. -/
theorem assemble_degree_le {d : ℕ} (deg : ∀ j v, Fintype.card (LocalPort P j v) ≤ d)
    (x : Vertex P) : Fintype.card ((C.assemble P).Port x) ≤ d :=
  (C.card_assemble_port P x.1 x.2).le.trans (deg x.1 x.2)

/-- Transport the piece port orders, including the exterior stubs. -/
def assembleNumbering
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v))) :
    (C.assemble P).Numbering := fun ⟨j,v⟩ =>
  ((C.portEquiv P j v).trans (num j v)).trans (finCongr (C.card_assemble_port P j v).symm)

/-- The global port number at a role is the local number of its dart or stub. -/
@[simp] theorem assembleNumbering_val
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v)))
    (j : J) (v : (P j).Vertex) (d : (C.assemble P).Port ⟨j,v⟩) :
    (C.assembleNumbering P num ⟨j,v⟩ d).val = (num j v (C.portEquiv P j v d)).val := rfl

/-- The connected numbered replacement with its marked role in the old root
occurrence as the distinguished vertex. -/
def rootedAssembly {j₀ : J} (v₀ : (P j₀).Vertex)
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r)
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v)))
    (deg : ∀ j v, Fintype.card (LocalPort P j v) ≤ 4) :
    RootedMap (Vertex P) (C.Edge P) where
  graph := C.assemble P
  root := ⟨j₀,v₀⟩
  num := C.assembleNumbering P num
  degree := fun ⟨j,v⟩ => (C.card_assemble_port P j v).le.trans (deg j v)
  connected := C.assemble_connected P v₀ hocc hpiece

end StubPairing

/-- A walk in the original graph projects to a walk in the occurrence
graph after dropping steps internal to a patch. -/
theorem boundaryPairing_connected (G : PortGraph V E) [Fintype E] (p : V → J)
    (hp : Function.Surjective p) {r : V} (hG : G.ConnectedFrom r) :
    (G.boundaryPairing p).occurrenceGraph.ConnectedFrom (p r) := by
  intro j
  obtain ⟨v,rfl⟩ := hp j
  induction hG v with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    by_cases he : p (G.tail e) = p (G.head e)
    · cases b <;> simpa [vertex,he] using ih
    · exact ih.tail ⟨⟨e,he⟩,b,by cases b <;> rfl,by cases b <;> rfl⟩

/-- Replace a partition of a rooted map by connected pieces with trivalent
or smaller local port sets. The marked role belongs to the occurrence of
the original root. -/
def rootedReplacement {V E J : Type u} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J]
    (M : RootedMap V E) (p : V → J) (hp : Function.Surjective p)
    (P : ∀ j, OpenPiece (M.graph.PatchBoundary p j)) (mark : (P (p M.root)).Vertex)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r)
    (num : ∀ j v, StubPairing.LocalPort P j v ≃ Fin (Fintype.card (StubPairing.LocalPort P j v)))
    (deg : ∀ j v, Fintype.card (StubPairing.LocalPort P j v) ≤ 3) :
    RootedMap (StubPairing.Vertex P) ((M.graph.boundaryPairing p).Edge P) :=
  (M.graph.boundaryPairing p).rootedAssembly P mark
    (M.graph.boundaryPairing_connected p hp M.connected) hpiece num
    (fun j v => (deg j v).trans (by decide))

end PortGraph

namespace PlanarPatch.Peeling

open PortGraph

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    {tail head : E → V} {K : ℕ} {ε : ℝ} {blocks : Finset (Finset V)}
    (h : Peeling tail head K ε Finset.univ blocks)

include h in
private theorem exists_block (v : V) : ∃ j : blocks, v ∈ j.val := by
  obtain ⟨Q,hQ,hv⟩ := Finset.mem_biUnion.mp (h.partition.1.symm ▸ Finset.mem_univ v)
  exact ⟨⟨Q,hQ⟩,hv⟩

/-- Occurrence containing a vertex of the canonical partition. -/
def blockOf (v : V) : blocks := (h.exists_block v).choose

theorem mem_blockOf (v : V) : v ∈ (h.blockOf v).val := (h.exists_block v).choose_spec

theorem blockOf_eq_iff (v : V) (j : blocks) : h.blockOf v = j ↔ v ∈ j.val := by
  refine ⟨fun he => he ▸ h.mem_blockOf v, fun hv => Subtype.ext ?_⟩
  apply h.partition.2.1.elim (h.blockOf v).property j.property
  exact fun hd => Finset.disjoint_left.mp hd (h.mem_blockOf v) hv

theorem blockOf_surjective : Function.Surjective h.blockOf := by
  intro j
  obtain ⟨v,hv⟩ := (h.partition.2.2.1 j j.property).1
  exact ⟨v,(h.blockOf_eq_iff v j).mpr hv⟩

variable {G : PortGraph V E} (h : Peeling G.tail G.head K ε Finset.univ blocks)

/-- Crossing edges in the separator estimate are exactly the wire names
of the boundary pairing. -/
def crossEquiv : G.CrossEdge h.blockOf ≃ crossing G.tail G.head Finset.univ blocks :=
  Equiv.subtypeEquivRight fun e => by
    simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro hne ⟨Q,hQ,ht,hh⟩
      exact hne (((h.blockOf_eq_iff _ ⟨Q,hQ⟩).mpr ht).trans
        ((h.blockOf_eq_iff _ ⟨Q,hQ⟩).mpr hh).symm)
    · intro hsep he
      exact hsep ⟨_,(h.blockOf (G.head e)).property,
        (h.blockOf_eq_iff _ _).mp he,h.mem_blockOf _⟩

/-- The separator cut budget applies to the actual finite type of exterior wires. -/
theorem cut_budget : (Fintype.card (G.boundaryPairing h.blockOf).Wire : ℝ) ≤ ε * Fintype.card V := by
  let e : (G.boundaryPairing h.blockOf).Wire ≃ crossing G.tail G.head Finset.univ blocks :=
    h.crossEquiv
  rw [Fintype.card_congr e, Fintype.card_coe]
  simpa using h.partition.2.2.2

/-- The original piece has one vertex per member of the peeled block. -/
def oldVertexEquiv (j : blocks) : (G.originalPiece h.blockOf j).Vertex ≃ j.val :=
  Equiv.subtypeEquivRight (fun v => h.blockOf_eq_iff v j)

/-- Each old open piece meets the uniform size bound in the separator lemma. -/
theorem oldVertex_bound (j : blocks) : Fintype.card (G.originalPiece h.blockOf j).Vertex ≤ K := by
  rw [Fintype.card_congr (h.oldVertexEquiv j), Fintype.card_coe]
  exact (h.partition.2.2.1 j j.property).2.2

/-- The induced connectivity of the peeled block supplies paths on its
actual internal port graph, before replacing the block. -/
theorem oldPiece_connected (j : blocks) (r : (G.originalPiece h.blockOf j).Vertex) :
    (G.originalPiece h.blockOf j).graph.ConnectedFrom r := by
  let a := h.oldVertexEquiv j
  let L := (underlying G.tail G.head).induce (j.val : Set V)
  have conn : L.Connected := (h.partition.2.2.1 j j.property).2.1
  intro v
  have hw := (L.reachable_iff_reflTransGen (a r) (a v)).mp (conn.preconnected _ _)
  rw [← a.symm_apply_apply r, ← a.symm_apply_apply v]
  apply Relation.ReflTransGen.lift a.symm _ _ _ hw
  intro x y hadj
  obtain ⟨_,e,⟨ht,hh⟩ | ⟨ht,hh⟩⟩ := (SimpleGraph.induce_adj.mp hadj)
  · let d : G.PatchInternal h.blockOf j :=
      ⟨e,(congrArg h.blockOf ht).trans (a.symm x).property,
        (congrArg h.blockOf hh).trans (a.symm y).property⟩
    exact ⟨d,false,Subtype.ext ht,Subtype.ext hh⟩
  · let d : G.PatchInternal h.blockOf j :=
      ⟨e,(congrArg h.blockOf ht).trans (a.symm y).property,
        (congrArg h.blockOf hh).trans (a.symm x).property⟩
    exact ⟨d,true,Subtype.ext hh,Subtype.ext ht⟩

/-- The actual replacement of the chosen partition satisfies the vertex bound
for one compression step. -/
theorem replacement_size {a N : ℕ} (ha : 0 < a) (hN : Fintype.card V ≤ N)
    (h : Peeling G.tail G.head K (1 / (2 * (a : ℝ))) Finset.univ blocks)
    {r : V} (hconn : G.ConnectedFrom r)
    (P : ∀ j, OpenPiece (G.PatchBoundary h.blockOf j))
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (G.PatchBoundary h.blockOf j))) :
    Fintype.card (StubPairing.Vertex P) ≤ max 1 (N/a) :=
  (G.boundaryPairing h.blockOf).card_assemble_le_of_cut_budget P ha hN
    (G.boundaryPairing_connected h.blockOf h.blockOf_surjective hconn) localSize h.cut_budget

end PlanarPatch.Peeling

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAssemblyIso
section
/-! # Relabelling occurrences in a paired assembly

Bijections of occurrences, their internal vertices and wires, and the exterior
wires induce a single bijection of the assembled graphs whenever they carry
the stub pairings to one another.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.StubPairing

universe u
variable {J L : Type u} {S : J → Type u} {D : L → Type u}
  {C : StubPairing S} {C' : StubPairing D} {P : ∀ j, OpenPiece (S j)} {Q : ∀ j, OpenPiece (D j)}

/-- Incidence-preserving coordinate changes on all constituent sets,
including the actual pairing of named, oriented boundary stubs. -/
structure AssemblyIso (C : StubPairing S) (C' : StubPairing D)
    (P : ∀ j, OpenPiece (S j)) (Q : ∀ j, OpenPiece (D j)) where
  occ : J ≃ L
  vertex : ∀ j, (P j).Vertex ≃ (Q (occ j)).Vertex
  wire : ∀ j, (P j).Edge ≃ (Q (occ j)).Edge
  stub : ∀ j, S j ≃ D (occ j)
  outsideWire : C.Wire ≃ C'.Wire
  incidence : ∀ j e b, vertex j ((P j).graph.vertex e b) = (Q (occ j)).graph.vertex (wire j e) b
  attach : ∀ j s, vertex j ((P j).attach s) = (Q (occ j)).attach (stub j s)
  ends : ∀ e b, (Equiv.sigmaCongr occ stub) (C.ends (e,b)) = C'.ends (outsideWire e,b)

namespace AssemblyIso
variable (f : AssemblyIso C C' P Q)

def vertices : Vertex P ≃ Vertex Q := Equiv.sigmaCongr f.occ f.vertex

def edges : C.Edge P ≃ C'.Edge Q := f.outsideWire.sumCongr (Equiv.sigmaCongr f.occ f.wire)

theorem map_incidence (e : C.Edge P) (b : Bool) :
    f.vertices ((C.assemble P).vertex e b) = (C'.assemble Q).vertex (f.edges e) b := by
  rcases e with e | ⟨j,e⟩
  · change _ = (C'.assemble Q).vertex (.inl (f.outsideWire e)) b
    rw [vertex_exterior, vertex_exterior]
    let land (u : Σ j, D j) : Vertex Q := ⟨u.1,(Q u.1).attach u.2⟩
    exact (congrArg (Sigma.mk (f.occ (C.ends (e,b)).1)) (f.attach _ _)).trans
      (congrArg land (f.ends e b))
  · change _ = (C'.assemble Q).vertex (.inr ⟨f.occ j,f.wire j e⟩) b
    rw [vertex_internal,vertex_internal]
    exact congrArg (Sigma.mk _) (f.incidence j e b)

variable [Fintype J] [Fintype L] [DecidableEq (Vertex P)] [DecidableEq (Vertex Q)]

/-- A relabelling of all the assembly data preserves the rooted map as soon
as the marked root and the port numbers of corresponding ends agree. -/
def rootedIso (M : RootedMap (Vertex P) (C.Edge P)) (H : RootedMap (Vertex Q) (C'.Edge Q))
    (src : M.graph = C.assemble P) (dst : H.graph = C'.assemble Q)
    (root : f.vertices M.root = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edges e) b) : M.Iso H :=
  ⟨f.vertices,f.edges,fun e b => by rw [src,dst]; exact f.map_incidence e b,root,number⟩

omit [Fintype J] [Fintype L] [DecidableEq (Vertex P)] [DecidableEq (Vertex Q)] in
/-- A label with a component depending on its record and index transports
with its actual local vertex. -/
theorem labels_eq {B : Type*} (z : ∀ j, (P j).Vertex → B) (w : ∀ j, (Q j).Vertex → B)
    (h : ∀ j v, z j v = w (f.occ j) (f.vertex j v)) (v : Vertex P) :
    z v.1 v.2 = w (f.vertices v).1 (f.vertices v).2 := h _ _

end AssemblyIso
end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end
