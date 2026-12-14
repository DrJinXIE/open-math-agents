-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.DeriveFintype

-- SOURCE OAI.Computability.VPVNP.SlotGraph
section
/-!
# Indexed directed regular wire graphs

In Section 7 of *VP and VNP differ over every field* each vertex has `d`
outgoing and `d` incoming slots. A permutation sends each outgoing slot to
the unique incoming slot of its arc. The two numberings are independent.
An arc translates its source lane by its own displacement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A directed multigraph with separate incoming and outgoing slot numberings. -/
structure SlotGraph (V : Type*) (d : ℕ) where
  /-- The permutation matching each outgoing base slot to the incoming base slot at the other
  end of its directed arc. -/
  target : Equiv.Perm (V × Fin d)
  ends_ne : ∀ p, (target p).1 ≠ p.1

/-- A base slot graph equipped with its lane displacements. -/
structure LiftedSlots (V : Type*) (d : ℕ) (L : Type*) where
  /-- The directed slot graph whose arcs are lifted over the lane group. -/
  base : SlotGraph V d
  /-- The lane increment assigned to each outgoing base slot, added to the source lane to
  obtain the target lane. -/
  displacement : V × Fin d → L

namespace LiftedSlots

variable {V L : Type*} {d : ℕ} [AddCommGroup L] (G : LiftedSlots V d L)

/-- Match each actual outgoing slot to its actual incoming slot. The inverse
recovers the source base arc and subtracts its displacement. -/
def actualTarget : Equiv.Perm ((V × Fin d) × L) where
  toFun p := (G.base.target p.1, p.2 + G.displacement p.1)
  invFun q := (G.base.target.symm q.1, q.2 - G.displacement (G.base.target.symm q.1))
  left_inv := by rintro ⟨p, g⟩; simp
  right_inv := by rintro ⟨q, g⟩; simp

@[simp] theorem actualTarget_apply (p : V × Fin d) (g : L) :
    G.actualTarget (p, g) = (G.base.target p, g + G.displacement p) := rfl

@[simp] theorem actualTarget_symm_apply (q : V × Fin d) (g : L) :
    G.actualTarget.symm (q, g) =
      (G.base.target.symm q, g - G.displacement (G.base.target.symm q)) := rfl

/-- Slot endpoints move together when all lanes translate by a common offset. -/
theorem actualTarget_translate (p : V × Fin d) (g a : L) :
    G.actualTarget (p, g + a) = ((G.actualTarget (p,g)).1, (G.actualTarget (p,g)).2 + a) := by
  simp [add_right_comm]

/-- Forget the lane structure, retaining the full directed regular graph. -/
def actualGraph : SlotGraph (V × L) d where
  target :=
    let e := Equiv.prodAssoc V L (Fin d) |>.trans
      ((Equiv.refl V).prodCongr (Equiv.prodComm L (Fin d))) |>.trans
      (Equiv.prodAssoc V (Fin d) L).symm
    e.trans (G.actualTarget.trans e.symm)
  ends_ne := by
    rintro ⟨⟨x, g⟩, i⟩ h
    exact G.base.ends_ne (x,i) (congrArg (fun z : V × L => z.1) h)

@[simp] theorem actualGraph_target (x : V) (g : L) (i : Fin d) :
    G.actualGraph.target ((x,g),i) =
      (((G.base.target (x,i)).1, g + G.displacement (x,i)), (G.base.target (x,i)).2) := rfl

@[simp] theorem actualGraph_target_symm (y : V) (g : L) (i : Fin d) :
    G.actualGraph.target.symm ((y,g),i) =
      (((G.base.target.symm (y,i)).1, g - G.displacement (G.base.target.symm (y,i))),
        (G.base.target.symm (y,i)).2) := rfl

end LiftedSlots

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SlotPacking
section
/-!
# Positions, bundles and placements for the shrinking step

Appendix C of *VP and VNP differ over every field* splits a lane into color
bits, an outgoing-slot label, a tag and an unconsumed lane. A wire whose
endpoints are both thick goes into the bundle indexed by its base arc, source
tag and remaining lane. Every other wire supplies exactly one CD demand. Its
C endpoint is thin, with ties settled by the original direction of the arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A word of the given length with entries in the additive group of integers modulo two. -/
abbrev BitWord (c : ℕ) := Fin c → ZMod 2
/-- A packed site specified by a base vertex, a tag, and the unconsumed lane coordinate. -/
abbrev Site (V Tag L : Type*) := V × (Tag × L)
/-- An old position specified by its packed site, color-bit word, and lane coordinate used to
label a slot. -/
abbrev Position (V H Tag L : Type*) (c : ℕ) := Site V Tag L × (BitWord c × H)
/-- An old arc address consisting of a site, an incident slot number, and the color and
slot-label coordinates of its lane. -/
abbrev Arc (V H Tag L : Type*) (d c : ℕ) := (Site V Tag L × Fin d) × (BitWord c × H)

/-- Input to Appendix C after selecting the proper coloring and tag offsets.
The bijection `slotLabel` lets the lane use a binary vector group even when
the graph's outgoing slots are labeled by `Fin d`. -/
structure PackingData (V H Tag L : Type*) (d c : ℕ) where
  /-- The directed regular base graph matching outgoing and incoming slots for the shrinking
  step. -/
  slots : SlotGraph V d
  /-- The proper coloring of the base vertices used to select the bit that determines whether a
  position is thick. -/
  color : V → Fin c
  proper : ∀ p, color p.1 ≠ color (slots.target p).1
  /-- Bijection from the slot-label coordinate of a lane to the index of one of the outgoing
  slots. -/
  slotLabel : H ≃ Fin d
  /-- Tag increment at each base vertex used when assigning a thin position to its outgoing
  bundle. -/
  offset : V → Tag
  /-- Change in the color-bit word along each base arc, added to the source word when lifting
  the arc. -/
  bitShift : V × Fin d → BitWord c
  /-- Additive displacement of the slot-label coordinate along each base arc. -/
  slotShift : V × Fin d → H
  /-- Displacement of the tag and unconsumed lane coordinates along a base arc of the lifted
  site graph. -/
  siteShift : V × Fin d → Tag × L

variable {V H Tag L : Type*} {d c : ℕ}

/-- Forget the slot of an outgoing (or, dually, incoming) endpoint. -/
def sourcePosition (a : Arc V H Tag L d c) : Position V H Tag L c := (a.1.1, a.2)

namespace PackingData

variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Once the color bits and slot label are suppressed, bundles themselves
form a regular lift with only tag and remaining-lane coordinates. -/
def siteGraph : SlotGraph (Site V Tag L) d := (LiftedSlots.mk P.slots P.siteShift).actualGraph

/-- Each old arc's permutation of the complete coordinate tuple. -/
def actual : Equiv.Perm (Arc V H Tag L d c) :=
  (LiftedSlots.mk P.siteGraph (fun p ↦
    (P.bitShift (p.1.1,p.2), P.slotShift (p.1.1,p.2)))).actualTarget

@[simp] theorem actual_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual (p,w,h) = (P.siteGraph.target p,w + P.bitShift (p.1.1,p.2),
      h + P.slotShift (p.1.1,p.2)) := rfl

@[simp] theorem actual_symm_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual.symm (p,w,h) = (P.siteGraph.target.symm p,
      w - P.bitShift (P.slots.target.symm (p.1.1,p.2)),
      h - P.slotShift (P.slots.target.symm (p.1.1,p.2))) := rfl

/-- Test the bit belonging to the position's base color. -/
def thick (x : Position V H Tag L c) : Prop := x.2.1 (P.color x.1.1) = 1

instance (x : Position V H Tag L c) : Decidable (P.thick x) := by unfold thick; infer_instance

/-- The bundle assignment offsets the tag while preserving the unconsumed lane. -/
def offsetSite : Equiv.Perm (Site V Tag L) where
  toFun x := (x.1, x.2.1 + P.offset x.1, x.2.2)
  invFun x := (x.1, x.2.1 - P.offset x.1, x.2.2)
  left_inv := by rintro ⟨x,t,g⟩; simp
  right_inv := by rintro ⟨x,t,g⟩; simp

/-- Each thin position is assigned to its own outgoing slot at the offset tag. -/
def assignedBundle (x : Position V H Tag L c) : Site V Tag L × Fin d :=
  (P.offsetSite x.1, P.slotLabel x.2.2)

/-- The demand motifs are indexed by all actual wires outside thick–thick bundles. -/
abbrev Motif := {a : Arc V H Tag L d c //
  ¬ (P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a)))}

/-- On a thin–thin wire `C` is the outgoing endpoint. -/
def C (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition (P.actual m.val) else sourcePosition m.val

/-- The old endpoint opposite `C`. -/
def D (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition m.val else sourcePosition (P.actual m.val)

/-- In both possible directions the designated C endpoint is thin. -/
theorem not_thick_C (m : P.Motif) : ¬ P.thick (P.C m) := by
  unfold C
  split_ifs with h
  · exact fun ht ↦ m.property ⟨h,ht⟩
  · exact h

/-- The single bundle which receives this CD demand. -/
def bundle (m : P.Motif) : Site V Tag L × Fin d := P.assignedBundle (P.C m)

/-- The source site of the bundle assigned to a demand motif, serving as its A site. -/
def roleA (m : P.Motif) : Site V Tag L := (P.bundle m).1

/-- The target site of the bundle assigned to a demand motif, serving as its B site. -/
def roleB (m : P.Motif) : Site V Tag L := (P.siteGraph.target (P.bundle m)).1

/-- `false` puts every thin position at the source of its assigned bundle,
`true` puts it at the destination. Every thick position stays at its packed site. -/
def placement (layout : Bool) (x : Position V H Tag L c) : Site V Tag L :=
  if P.thick x then x.1 else if layout then (P.siteGraph.target (P.assignedBundle x)).1
    else (P.assignedBundle x).1

/-- A `D` map moves with the whole old factor at that position. -/
def roleD (layout : Bool) (m : P.Motif) : Site V Tag L := P.placement layout (P.D m)

@[simp] theorem placement_C_source (m : P.Motif) : P.placement false (P.C m) = P.roleA m := by
  simp [placement, P.not_thick_C, roleA, bundle]

@[simp] theorem placement_C_target (m : P.Motif) : P.placement true (P.C m) = P.roleB m := by
  simp [placement, P.not_thick_C, roleB, bundle]

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BitSlotIndex
section
/-!
# Binary numbering of wire slots and tags

The shrinking step in Appendix C of *VP and VNP differ over every field*
uses a fixed coordinate block to label a power-of-two set of slots. The
first coordinate is the most significant bit. Encoding and decoding recurse
on the tail, so the same numbering works for both slot and tag blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Read a binary coordinate block in decreasing order of place value. -/
def bitWordFinEquiv : (n : ℕ) → BitWord n ≃ Fin (2 ^ n)
  | 0 => ⟨fun _ ↦ 0, fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _⟩
  | n + 1 =>
    (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ZMod 2)).symm.trans
      (((Equiv.refl (Fin 2)).prodCongr (bitWordFinEquiv n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)))

/-- Encoding the head and tail as a single ordinary binary integer. -/
theorem bitWordFinEquiv_val (n : ℕ) (w : BitWord (n + 1)) :
    (bitWordFinEquiv (n + 1) w).val =
      (bitWordFinEquiv n (Fin.tail w)).val + 2 ^ n * (w 0).val := rfl

/-- Decoding the most significant coordinate divides by the tail's range. -/
theorem bitWordFinEquiv_symm_head (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    ((bitWordFinEquiv (n + 1)).symm i 0).val = i.val / 2 ^ n := rfl

/-- The remaining coordinates decode the residue modulo the size of the tail. -/
theorem bitWordFinEquiv_symm_tail (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    Fin.tail ((bitWordFinEquiv (n + 1)).symm i) =
      (bitWordFinEquiv n).symm ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := rfl

end Compression

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Hamiltonian
section
/-!
# Directed Hamiltonian cycles as binary matrices

Section 1.1 of *VP and VNP differ over every field* projects the pair of
variables encoding an edge bit to `(1, X e)`. This gives one monomial for
each accepted adjacency matrix. The identity below identifies their sum,
as a formal polynomial, with the sum indexed by single-cycle permutations.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- The edge polynomial obtained by retaining exactly the variables at true bits. -/
noncomputable def booleanPolynomial {E R : Type*} [Fintype E] [DecidableEq E] [CommSemiring R]
    (u : (E → Bool) → R) : MvPolynomial E R :=
  ∑ x, C (u x) * ∏ e, if x e then X e else 1

/-- The adjacency matrix of the directed edges from each vertex to its image. -/
def permutationEdges {m : ℕ} (π : Equiv.Perm (Fin m)) (e : Fin m × Fin m) : Bool :=
  decide (π e.1 = e.2)

theorem permutationEdges_injective {m : ℕ} :
    Function.Injective (permutationEdges (m := m)) := by
  intro π τ h
  apply Equiv.ext
  intro i
  have hi : τ i = π i := by simpa [permutationEdges] using congrFun h (i, π i)
  exact hi.symm

/-- Single directed cycles on all vertices. A loop is a cycle of order one. -/
noncomputable def spanningCycles (m : ℕ) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter (fun π => 0 < m ∧ π.IsCycleOn Set.univ)

/-- Scan a row for its first edge. The diagonal default is used for an empty row. -/
def rowSuccessor {m : ℕ} (x : Fin m × Fin m → Bool) (i : Fin m) : Fin m :=
  ((List.finRange m).find? (fun j => x (i, j))).getD i

theorem rowSuccessor_permutationEdges {m : ℕ} (π : Equiv.Perm (Fin m)) :
    rowSuccessor (permutationEdges π) = π := by
  funext i
  unfold rowSuccessor
  cases h : (List.finRange m).find? (fun j => permutationEdges π (i, j)) with
  | none =>
    have hn := List.find?_eq_none.mp h (π i) (List.mem_finRange _)
    simp [permutationEdges] at hn
  | some j =>
    have hj := List.find?_some h
    simpa [permutationEdges, eq_comm] using hj

/-- Each row is the graph of its scanned successor,
every column is hit, and all vertices occur in the first `m` steps starting from `root`.
Every quantifier in this Boolean test ranges over the vertices. -/
def acceptsCycleMatrix {m : ℕ} (root : Fin m) (x : Fin m × Fin m → Bool) : Bool :=
  decide ((∀ i j, x (i, j) = decide (rowSuccessor x i = j)) ∧
    (∀ j, ∃ i, rowSuccessor x i = j) ∧
    (∀ j, ∃ k : Fin m, (rowSuccessor x)^[k.val] root = j))

theorem acceptsCycleMatrix_iff {m : ℕ} (root : Fin m) (x : Fin m × Fin m → Bool) :
    acceptsCycleMatrix root x = true ↔ x ∈ (spanningCycles m).image permutationEdges := by
  classical
  rw [acceptsCycleMatrix, decide_eq_true_eq]
  have hm : 0 < m := Nat.zero_lt_of_lt root.isLt
  constructor
  · rintro ⟨hrow, hsurj, hreach⟩
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective (rowSuccessor x)
      ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have orbit (i : Fin m) : π.SameCycle root i := by
      obtain ⟨k, hk⟩ := hreach i
      refine ⟨(k.val : ℤ), ?_⟩
      rw [zpow_natCast]
      change (rowSuccessor x)^[k.val] root = i
      exact hk
    have hπ : π.IsCycleOn Set.univ :=
      ⟨π.bijective.bijOn_univ, fun i _ j _ => (orbit i).symm.trans (orbit j)⟩
    refine Finset.mem_image.mpr ⟨π, by simpa [spanningCycles, hm] using hπ, ?_⟩
    funext ⟨i, j⟩
    exact (hrow i j).symm
  · rintro hx
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
    rw [rowSuccessor_permutationEdges]
    refine ⟨fun _ _ => rfl, π.surjective, ?_⟩
    intro j
    have hcyc : π.IsCycleOn (Finset.univ : Finset (Fin m)) := by
      simpa [spanningCycles, hm] using hπ
    obtain ⟨n, hn, heq⟩ := hcyc.exists_pow_eq (Finset.mem_univ root) (Finset.mem_univ j)
    exact ⟨⟨n, by simpa using hn⟩, by simpa only [Equiv.Perm.coe_pow] using heq⟩

/-- The zero-one coefficient for a deterministic Hamiltonian-cycle predicate. -/
noncomputable def cycleIndicator (R : Type*) [CommSemiring R] (m : ℕ)
    (x : Fin m × Fin m → Bool) : R := by
  classical
  exact if x ∈ (spanningCycles m).image permutationEdges then 1 else 0

theorem cycleIndicator_eq_check (R : Type*) [CommSemiring R] {m : ℕ}
    (root : Fin m) (x : Fin m × Fin m → Bool) :
    cycleIndicator R m x = if acceptsCycleMatrix root x then 1 else 0 := by
  classical
  simp only [cycleIndicator, acceptsCycleMatrix_iff]

/-- The directed Hamiltonian-cycle polynomial in matrix indeterminates. -/
noncomputable def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ π ∈ spanningCycles m, ∏ i, X (i, π i)

theorem booleanPolynomial_cycleIndicator (R : Type*) [CommSemiring R] (m : ℕ) :
    booleanPolynomial (cycleIndicator R m) = hamiltonianCyclePolynomial R m := by
  classical
  unfold booleanPolynomial cycleIndicator hamiltonianCyclePolynomial
  simp only [apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_ite_mem, Finset.sum_image permutationEdges_injective.injOn]
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.prod_prod_type]
  simp [permutationEdges]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HamiltonianGadget
section
/-!
# Directed Hamiltonian-cycle graph for exact-one clauses

Each variable has a track with endpoints, one pair of ports per occurrence slot, and a
buffer between successive pairs. At the slot belonging to a literal, the directed
crossing for the literal's true value passes through its clause vertex. The opposite
crossing uses the edge between the ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

/-- The Hamiltonian reduction has a track for each variable, ports for literal occurrences,
separators between tracks, and one vertex per clause. -/
inductive Vertex (k h c : ℕ) where
  | sep (i : Fin k)
  | endpoint (i : Fin k) (side : Bool)
  | buffer (i : Fin k) (j : Fin (h + 1))
  | port (i : Fin k) (j : Fin h) (side : Bool)
  | clause (a : Fin c)
  deriving DecidableEq, Fintype

variable {k h c : ℕ}

/-- Left neighbor of a buffer in the linear order on its track. -/
def prevPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.cases (.endpoint i false) (fun s => .port i s true) j

/-- Right neighbor of a buffer in the linear order on its track. -/
def nextPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.lastCases (.endpoint i true) (fun s => .port i s false) j

/-- Each port has exactly one adjacent buffer along its track. -/
def portBuffer (i : Fin k) (j : Fin h) (b : Bool) : Vertex k h c :=
  .buffer i (if b then j.succ else j.castSucc)

@[simp] theorem prevPort_zero (i : Fin k) : prevPort (h := h) (c := c) i 0 = .endpoint i false := rfl

@[simp] theorem prevPort_succ (i : Fin k) (j : Fin h) :
    prevPort (c := c) i j.succ = .port i j true := by simp [prevPort]

@[simp] theorem nextPort_last (i : Fin k) :
    nextPort (c := c) i (Fin.last h) = .endpoint i true := by simp [nextPort]

@[simp] theorem nextPort_castSucc (i : Fin k) (j : Fin h) :
    nextPort (c := c) i j.castSucc = .port i j false := by simp [nextPort]

/-- Allowed directed edges. The occurrence data give the variable, clause and
satisfying variable value of each slot. -/
inductive Allowed (occ : Fin h → Fin k × Fin c × Bool) : Vertex k h c → Vertex k h c → Prop
  | bufferPrev (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (prevPort i j)
  | prevBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (prevPort i j) (.buffer i j)
  | bufferNext (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (nextPort i j)
  | nextBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (nextPort i j) (.buffer i j)
  | enterTrack (i : Fin k) (b : Bool) : Allowed occ (.sep i) (.endpoint i b)
  | exitTrack (i : Fin k) (b : Bool) : Allowed occ (.endpoint i b) (.sep (finRotate k i))
  | cross (i : Fin k) (j : Fin h) (b : Bool) (inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b) :
      Allowed occ (.port i j b) (.port i j (!b))
  | enterClause (j : Fin h) : Allowed occ (.port (occ j).1 j (!(occ j).2.2)) (.clause (occ j).2.1)
  | exitClause (j : Fin h) : Allowed occ (.clause (occ j).2.1) (.port (occ j).1 j (occ j).2.2)

/-- The graph uses polynomially many vertices, including for empty occurrence lists. -/
theorem card_vertex (k h c : ℕ) : Fintype.card (Vertex k h c) = k * (3 * h + 4) + c := by
  rw [← Fintype.card_congr (proxy_equiv% (Vertex k h c))]
  simp
  ring


variable {occ : Fin h → Fin k × Fin c × Bool}
variable {i : Fin k} {j : Fin (h + 1)} {a : Fin c} {v : Vertex k h c}

private def isPortOrEndpoint : Vertex k h c → Bool
  | .port .. | .endpoint .. => true
  | _ => false

private theorem prevPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (prevPort (c := c) i j) = true := by
  cases j using Fin.cases <;> simp [isPortOrEndpoint]

private theorem nextPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (nextPort (c := c) i j) = true := by
  cases j using Fin.lastCases <;> simp [isPortOrEndpoint]

private theorem ne_prevPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ prevPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, prevPort_kind] at he
  contradiction

private theorem ne_nextPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ nextPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, nextPort_kind] at he
  contradiction

theorem allowed_from_buffer_iff :
    Allowed occ (.buffer i j) v ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .bufferPrev i j
    · exact .bufferNext i j

theorem allowed_to_buffer_iff :
    Allowed occ v (.buffer i j) ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .prevBuffer i j
    · exact .nextBuffer i j

theorem allowed_from_sep_iff :
    Allowed occ (.sep i) v ↔ ∃ b, v = .endpoint i b := by
  constructor
  · intro e
    generalize hv : Vertex.sep i = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨b, rfl⟩
    exact .enterTrack i b

theorem allowed_to_sep_iff :
    Allowed occ v (.sep i) ↔ ∃ b, v = .endpoint ((finRotate k).symm i) b := by
  constructor
  · intro e
    generalize hv : Vertex.sep i = u at e
    cases e <;> (try simp_all [-finRotate_apply, -finRotate_symm_apply]) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨b, rfl⟩
    simpa only [Equiv.apply_symm_apply] using Allowed.exitTrack (occ := occ) ((finRotate k).symm i) b

theorem allowed_from_clause_iff :
    Allowed occ (.clause a) v ↔ ∃ j, (occ j).2.1 = a ∧ v = .port (occ j).1 j (occ j).2.2 := by
  constructor
  · intro e
    generalize hv : Vertex.clause a = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨j, rfl, rfl⟩
    exact .exitClause j

theorem allowed_to_clause_iff :
    Allowed occ v (.clause a) ↔ ∃ j, (occ j).2.1 = a ∧ v = .port (occ j).1 j (!(occ j).2.2) := by
  constructor
  · intro e
    generalize hv : Vertex.clause a = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨j, rfl, rfl⟩
    exact .enterClause j

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCForward
section
/-!
# Directed traversal determined by an exact-one assignment

The bit of each variable orients its entire track. At a satisfied occurrence
the traversal visits the clause vertex, then continues at the other port of
the same slot. The unique satisfied occurrence determines the outgoing arc
from each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool) (x : Fin k → Bool)

/-- Occurrences are distinct slots, including repeated literals within a clause. -/
def Exact : Prop :=
  ∀ a : Fin c, ∃! j : Fin h, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2

variable (hx : Exact occ x)

/-- The unique satisfied occurrence at the clause. -/
noncomputable def chosen (a : Fin c) : Fin h := (hx a).exists.choose

theorem chosen_spec (a : Fin c) :
    (occ (chosen occ x hx a)).2.1 = a ∧
      x (occ (chosen occ x hx a)).1 = (occ (chosen occ x hx a)).2.2 :=
  (hx a).exists.choose_spec

theorem chosen_eq {a : Fin c} {j : Fin h}
    (hj : (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) : chosen occ x hx a = j :=
  (hx a).unique (chosen_spec occ x hx a) hj

/-- The next vertex along the cycle specified by the assignment. -/
noncomputable def nextVertex : Vertex k h c → Vertex k h c
  | .sep i => .endpoint i (!x i)
  | .endpoint i b => if b = x i then .sep (finRotate k i)
      else .buffer i (if b then Fin.last h else 0)
  | .buffer i j => if x i then nextPort i j else prevPort i j
  | .port i j b => if b = x i then portBuffer i j b
      else if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1
      else .port i j (x i)
  | .clause a =>
    let j := chosen occ x hx a
    .port (occ j).1 j (occ j).2.2

theorem nextVertex_prevPort {i : Fin k} (hi : x i = true) (j : Fin (h + 1)) :
    nextVertex occ x hx (prevPort i j) = .buffer i j := by
  cases j using Fin.cases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_nextPort {i : Fin k} (hi : x i = false) (j : Fin (h + 1)) :
    nextVertex occ x hx (nextPort i j) = .buffer i j := by
  cases j using Fin.lastCases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_ingress (i : Fin k) (j : Fin h) :
    nextVertex occ x hx (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  cases hi : x i <;> simp [nextVertex, hi]

theorem nextVertex_clause_of_active {i : Fin k} {j : Fin h}
    (ha : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    nextVertex occ x hx (.clause (occ j).2.1) = .port i j (x i) := by
  have hc := chosen_eq occ x hx (a := (occ j).2.1) (j := j) ⟨rfl, by rw [ha.1, ha.2]⟩
  simp [nextVertex, hc, ha.1, ha.2]

theorem nextVertex_surjective : Function.Surjective (nextVertex occ x hx) := by
  intro v
  cases v with
  | sep i =>
    let q := (finRotate k).symm i
    exact ⟨.endpoint q (x q), by simp only [nextVertex, ite_true, q, Equiv.apply_symm_apply]⟩
  | endpoint i b =>
    cases hb : b <;> cases hi : x i
    · exact ⟨.buffer i 0, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.buffer i (Fin.last h), by simp [nextVertex, hi]⟩
  | buffer i j =>
    cases hi : x i with
    | false => exact ⟨nextPort i j, nextVertex_nextPort occ x hx hi j⟩
    | true => exact ⟨prevPort i j, nextVertex_prevPort occ x hx hi j⟩
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · exact ⟨.clause (occ j).2.1, nextVertex_clause_of_active occ x hx ha⟩
      · exact ⟨.port i j (!x i), by rw [nextVertex_ingress, ite_eq_right ha]⟩
    · cases b <;> cases hi : x i <;> simp [hi] at hb
      · exact ⟨.buffer i j.castSucc, by simp [nextVertex, hi]⟩
      · exact ⟨.buffer i j.succ, by simp [nextVertex, hi]⟩
  | clause a =>
    let j := chosen occ x hx a
    obtain ⟨hc, hp⟩ := chosen_spec occ x hx a
    refine ⟨.port (occ j).1 j (!x (occ j).1), ?_⟩
    rw [nextVertex_ingress, ite_eq_left ⟨rfl, hp.symm⟩, hc]

/-- The traversal uses every vertex once as a successor. -/
noncomputable def cycleOfAssignment : Perm (Vertex k h c) :=
  Equiv.ofBijective (nextVertex occ x hx)
    ⟨Finite.injective_iff_surjective.mpr (nextVertex_surjective occ x hx),
      nextVertex_surjective occ x hx⟩

@[simp] theorem cycleOfAssignment_apply (v : Vertex k h c) :
    cycleOfAssignment occ x hx v = nextVertex occ x hx v := rfl

theorem nextVertex_allowed (v : Vertex k h c) :
    Allowed occ v (nextVertex occ x hx v) := by
  cases v with
  | sep i => exact .enterTrack _ _
  | endpoint i b =>
    by_cases hb : b = x i
    · simpa [nextVertex, hb] using Allowed.exitTrack (occ := occ) i b
    · cases b
      · simpa [nextVertex, hb] using Allowed.prevBuffer (occ := occ) i (0 : Fin (h + 1))
      · simpa [nextVertex, hb] using Allowed.nextBuffer (occ := occ) i (Fin.last h)
  | buffer i j =>
    cases hi : x i
    · simpa [nextVertex, hi] using Allowed.bufferPrev (occ := occ) i j
    · simpa [nextVertex, hi] using Allowed.bufferNext (occ := occ) i j
  | port i j b =>
    by_cases hb : b = x i
    · rw [nextVertex, ite_eq_left hb]
      cases b
      · simpa [portBuffer] using Allowed.nextBuffer (occ := occ) i j.castSucc
      · simpa [portBuffer] using Allowed.prevBuffer (occ := occ) i j.succ
    · have hn : (!b) = x i := by cases b <;> cases hi : x i <;> simp [hi] at *
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · have hs : (!(occ j).2.2) = b := by rw [ha.2, ← hn]; simp
        rw [nextVertex, ite_eq_right hb, ite_eq_left ha]
        have he := Allowed.enterClause (occ := occ) j
        rw [ha.1, hs] at he
        exact he
      · have inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b := by
          by_cases he : (occ j).1 = i
          · right
            have hs : (occ j).2.2 ≠ x i := fun H => ha ⟨he, H⟩
            cases b <;> cases hp : (occ j).2.2 <;> cases hi : x i <;> simp [hi, hp] at *
          · exact Or.inl he
        simpa [nextVertex, hb, ha, hn] using Allowed.cross (occ := occ) i j b inactive
  | clause a =>
    have he := Allowed.exitClause (occ := occ) (chosen occ x hx a)
    rw [(chosen_spec occ x hx a).1] at he
    exact he

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCGadgetSpanning
section
/-!
# Connectivity of the directed Hamiltonian-cycle gadget

If each pair of ports and each buffer belongs to the same permutation cycle as its
neighbors, the whole variable track lies in one cycle. The separators join the tracks
in cyclic order, and a single incident port suffices to attach each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv.Perm

variable {k h c : ℕ}

/-- The local connectivity conditions for variable tracks, separators and clause
vertices suffice to make the permutation a Hamiltonian cycle. -/
theorem isCycleOn_of_track_connections (π : Equiv.Perm (Vertex k h c)) (hk : 0 < k)
    (buffers : ∀ i j, π.SameCycle (prevPort i j) (.buffer i j) ∧
      π.SameCycle (.buffer i j) (nextPort i j))
    (pairs : ∀ i j, π.SameCycle (.port i j false) (.port i j true))
    (entries : ∀ i, ∃ b, π.SameCycle (.sep i) (.endpoint i b))
    (exits : ∀ i, ∃ b, π.SameCycle (.endpoint i b) (.sep (finRotate k i)))
    (clauses : ∀ a, ∃ i j b, π.SameCycle (.port i j b) (.clause a)) :
    π.IsCycleOn Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have toBuffer (i : Fin (k + 1)) (j : Fin (h + 1)) :
      π.SameCycle (.endpoint i false) (.buffer i j) := by
    induction j using Fin.induction with
    | zero => simpa using (buffers i 0).1
    | succ j ih =>
      have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
        simpa using (buffers i j.castSucc).2
      have right : π.SameCycle (.port i j true) (.buffer i j.succ) := by
        simpa using (buffers i j.succ).1
      exact ((ih.trans left).trans (pairs i j)).trans right
  have toEndpoint (i : Fin (k + 1)) (b : Bool) :
      π.SameCycle (.endpoint i false) (.endpoint i b) := by
    cases b with
    | false => exact SameCycle.rfl
    | true => simpa using (toBuffer i (Fin.last h)).trans (buffers i (Fin.last h)).2
  have fromSep (i : Fin (k + 1)) : π.SameCycle (.sep i) (.endpoint i false) := by
    obtain ⟨b, hb⟩ := entries i
    exact hb.trans (toEndpoint i b).symm
  have toSep (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.sep i) := by
    induction i using Fin.induction with
    | zero => exact SameCycle.rfl
    | succ i ih =>
      obtain ⟨b, hb⟩ := exits i.castSucc
      have rot : finRotate (k + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [rot] at hb
      exact ((ih.trans (fromSep i.castSucc)).trans (toEndpoint i.castSucc b)).trans hb
  have track (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.endpoint i false) :=
    (toSep i).trans (fromSep i)
  have port (i : Fin (k + 1)) (j : Fin h) (b : Bool) : π.SameCycle (.sep 0) (.port i j b) := by
    have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
      simpa using (buffers i j.castSucc).2
    have first := ((track i).trans (toBuffer i j.castSucc)).trans left
    cases b with
    | false => exact first
    | true => exact first.trans (pairs i j)
  have all (v : Vertex (k + 1) h c) : π.SameCycle (.sep 0) v := by
    cases v with
    | sep i => exact toSep i
    | endpoint i b => exact (track i).trans (toEndpoint i b)
    | buffer i j => exact (track i).trans (toBuffer i j)
    | port i j b => exact port i j b
    | clause a =>
      obtain ⟨i, j, b, hab⟩ := clauses a
      exact (port i j b).trans hab
  exact ⟨π.bijective.bijOn_univ, fun x _ y _ => (all x).symm.trans (all y)⟩

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GadgetPorts
section
/-! # Port neighborhoods of the exact-one Hamiltonian-cycle graph -/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool}

private theorem prevPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.cases with
  | zero => simp at he
  | succ t => simp only [prevPort_succ, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

private theorem nextPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.lastCases with
  | last => simp at he
  | cast t => simp only [nextPort_castSucc, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

theorem Allowed.from_port {i : Fin k} {j : Fin h} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.port i j b) v) :
    v = portBuffer i j b ∨ (v = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = b)) ∨
      (v = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = !(occ j).2.2) := by
  generalize hs : Vertex.port i j b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl ⟨rfl, hcross⟩)
  | enterClause j' => cases hs; simp
  | _ => cases hs

theorem Allowed.to_port {i : Fin k} {j : Fin h} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.port i j b)) :
    u = portBuffer i j b ∨ (u = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = !b)) ∨
      (u = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = (occ j).2.2) := by
  generalize hs : Vertex.port i j b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl (by simpa using hcross))
  | exitClause j' => cases hs; simp
  | _ => cases hs

/-- The buffer next to an endpoint, indexed by its side of the track. -/
def endpointBuffer (i : Fin k) (b : Bool) : Vertex k h c :=
  .buffer i (if b then Fin.last h else 0)

private theorem prevEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.cases with
  | zero => simp only [prevPort_zero, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | succ t => simp at he

private theorem nextEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.lastCases with
  | last => simp only [nextPort_last, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | cast t => simp at he

theorem Allowed.from_endpoint {i : Fin k} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.endpoint i b) v) :
    v = endpointBuffer i b ∨ v = .sep (finRotate k i) := by
  generalize hs : Vertex.endpoint i b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | exitTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

theorem Allowed.to_endpoint {i : Fin k} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.endpoint i b)) : u = endpointBuffer i b ∨ u = .sep i := by
  generalize hs : Vertex.endpoint i b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | enterTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

/-- The left and right neighbor of a buffer are distinct, including an empty track. -/
theorem prev_next_ne (i : Fin k) (t : Fin (h + 1)) :
    prevPort (c := c) i t ≠ nextPort i t := by
  suffices disjoint : ∀ l r : Fin (h + 1), prevPort (c := c) i l ≠ nextPort i r from disjoint t t
  intro l r
  induction l using Fin.cases <;> induction r using Fin.lastCases <;> simp

/-- A spanning permutation cannot contain a 2-cycle: a track has at least four vertices. -/
theorem no_two_cycle (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (i : Fin k) (v : Vertex k h c) : π (π v) ≠ v := by
  intro hv
  have hcy : π.IsCycleOn (Finset.univ : Finset (Vertex k h c)) := by simpa using cycle
  have hdiv := (hcy.pow_apply_eq (Finset.mem_univ v) (n := 2)).mp
    (by simpa [pow_two] using hv)
  rw [Finset.card_univ, card_vertex] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hi : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hmul := Nat.le_mul_of_pos_left (3*h+4) hi
  omega

/-- A tour passes through each degree-two buffer from one side to the other. -/
theorem buffer_directions (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (allowed : ∀ v, Allowed occ v (π v)) (i : Fin k) (t : Fin (h + 1)) :
    (π (.buffer i t) = nextPort i t ∧ π (prevPort i t) = .buffer i t) ∨
    (π (.buffer i t) = prevPort i t ∧ π (nextPort i t) = .buffer i t) := by
  obtain ⟨v, hv⟩ := π.surjective (.buffer i t)
  have he := allowed v
  rw [hv] at he
  have hin := allowed_to_buffer_iff.mp he
  have hout := allowed_from_buffer_iff.mp (allowed (.buffer i t))
  have hne := no_two_cycle π cycle i v
  rw [hv] at hne
  rcases hin with rfl | rfl
  · exact Or.inl ⟨hout.resolve_left hne, hv⟩
  · exact Or.inr ⟨hout.resolve_right hne, hv⟩

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCReadback
section
/-!
# Reading an assignment from a spanning cycle of the exact-one graph

At a buffer, the predecessor and successor must lie on opposite sides. Two
consecutive buffers must point in the same direction: otherwise both intervening
ports would have to send edges to the same clause vertex, or both would need
incoming edges from it. Thus a single bit determines the direction of each track.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool} {π : Perm (Vertex k h c)}

private theorem cannot_return (cyc : π.IsCycleOn Set.univ) (i : Fin k) {u v : Vertex k h c}
    (go : π u = v) : π v ≠ u := by
  simpa only [go] using no_two_cycle π cyc i u

private theorem allowed_predecessor (edge : ∀ v, Allowed occ v (π v)) (v : Vertex k h c) :
    Allowed occ (π.symm v) v := by simpa using edge (π.symm v)

private theorem no_two_incoming_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (arrive : ∀ b, π (portBuffer i j b) = .port i j b) : False := by
  have out (b : Bool) : π (.port i j b) = .clause (occ j).2.1 := by
    rcases (edge (.port i j b)).from_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · exact (cannot_return cyc i (arrive b) hb).elim
    · have he := π.injective (hc.trans (arrive (!b)).symm)
      simp [portBuffer] at he
    · exact hcl
  have he := π.injective ((out false).trans (out true).symm)
  simp at he

private theorem no_two_outgoing_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (depart : ∀ b, π (.port i j b) = portBuffer i j b) : False := by
  have src (b : Bool) : π.symm (.port i j b) = .clause (occ j).2.1 := by
    rcases (allowed_predecessor edge (.port i j b)).to_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · have hback := (π.symm_apply_eq.mp hb).symm
      exact (cannot_return cyc i (depart b) hback).elim
    · have he := (π.symm_apply_eq.mp hc).trans (depart (!b))
      simp [portBuffer] at he
    · exact hcl
  have he := π.symm.injective ((src false).trans (src true).symm)
  simp at he

/-- The two edges of a cycle incident to a buffer have the direction indicated
by the variable bit. -/
private def trackDirection (π : Perm (Vertex k h c)) (i : Fin k) (j : Fin (h + 1))
    (bit : Bool) : Prop :=
  if bit then π (.buffer i j) = nextPort i j ∧ π (prevPort i j) = .buffer i j
  else π (.buffer i j) = prevPort i j ∧ π (nextPort i j) = .buffer i j

private theorem trackDirection_step (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h) (bit : Bool)
    (here : trackDirection π i j.castSucc bit)
    (options : trackDirection π i j.succ true ∨ trackDirection π i j.succ false) :
    trackDirection π i j.succ bit := by
  cases bit with
  | false =>
    rcases options with right | left
    · have dep : ∀ b, π (.port i j b) = portBuffer i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).2
        · simpa [portBuffer] using (show _ ∧ _ from right).2
      exact (no_two_outgoing_buffers cyc edge i j dep).elim
    · exact left
  | true =>
    rcases options with right | left
    · exact right
    · have arr : ∀ b, π (portBuffer i j b) = .port i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).1
        · simpa [portBuffer] using (show _ ∧ _ from left).1
      exact (no_two_incoming_buffers cyc edge i j arr).elim

private theorem trackDirections (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) :
    ∃ x : Fin k → Bool, ∀ i t, trackDirection π i t (x i) := by
  classical
  have options (i : Fin k) (t : Fin (h + 1)) :
      trackDirection π i t true ∨ trackDirection π i t false :=
    buffer_directions π cyc edge i t
  let x (i : Fin k) := decide (trackDirection π i 0 true)
  refine ⟨x, fun i t => ?_⟩
  induction t using Fin.induction with
  | zero =>
    by_cases hi : trackDirection π i 0 true
    · simp [x, hi]
    · simpa [x, hi] using (options i 0).resolve_left hi
  | succ j ih =>
    exact trackDirection_step cyc edge i j (x i) ih (options i j.succ)

private theorem aligned_port_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) (j : Fin h) :
    π (portBuffer i j (!x i)) = .port i j (!x i) ∧
    π (.port i j (x i)) = portBuffer i j (x i) := by
  have left := align i j.castSucc
  have right := align i j.succ
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [portBuffer, left, right]

private theorem aligned_endpoint_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) :
    π (endpointBuffer i (x i)) = .endpoint i (x i) ∧
    π (.endpoint i (!x i)) = endpointBuffer i (!x i) := by
  have left := align i 0
  have right := align i (Fin.last h)
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [endpointBuffer, left, right]

private theorem aligned_ingress {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) :
    π (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  rcases (edge (.port i j (!x i))).from_port with hb | ⟨direct, hinactive⟩ | ⟨detour, hi, hb⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).1 hb).elim
  · have h : ¬ ((occ j).1 = i ∧ (occ j).2.2 = x i) := by
      rintro ⟨hi, hb⟩
      rcases hinactive with hn | hn
      · exact hn hi
      · simp [hb] at hn
    simpa [h] using direct
  · have h : (occ j).1 = i ∧ (occ j).2.2 = x i := ⟨hi, by simpa using (congrArg Bool.not hb).symm⟩
    simpa [h] using detour

private theorem aligned_detour_exit {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) (active : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    π (.clause (occ j).2.1) = .port i j (x i) := by
  rcases (allowed_predecessor edge (.port i j (x i))).to_port with hb | ⟨cross, _⟩ | ⟨detour, _⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).2
      (π.symm_apply_eq.mp hb).symm).elim
  · have depart := aligned_ingress cyc edge align i j
    rw [ite_eq_left active] at depart
    have he := (π.symm_apply_eq.mp cross).trans depart
    cases he
  · exact (π.symm_apply_eq.mp detour).symm

private theorem aligned_track_end {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) :
    π (.sep i) = .endpoint i (!x i) ∧ π (.endpoint i (x i)) = .sep (finRotate k i) := by
  obtain ⟨arrive, depart⟩ := aligned_endpoint_buffers align i
  constructor
  · rcases (allowed_predecessor edge (.endpoint i (!x i))).to_endpoint with hb | hs
    · exact (cannot_return cyc i depart (π.symm_apply_eq.mp hb).symm).elim
    · exact (π.symm_apply_eq.mp hs).symm
  · exact (edge (.endpoint i (x i))).from_endpoint.resolve_left (cannot_return cyc i arrive)

private theorem aligned_exact {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i)) :
    Exact occ x := by
  intro a
  obtain ⟨j, hcl, hpred⟩ := allowed_to_clause_iff.mp (allowed_predecessor edge (.clause a))
  have toClause := (π.symm_apply_eq.mp hpred).symm
  have active : x (occ j).1 = (occ j).2.2 := by
    by_contra h
    have he : (!(occ j).2.2) = x (occ j).1 := by
      cases ha : (occ j).2.2 <;> cases hx : x (occ j).1 <;> simp_all
    rw [he, (aligned_port_buffers align (occ j).1 j).2] at toClause
    cases toClause
  refine ⟨j, ⟨hcl, active⟩, ?_⟩
  rintro s ⟨hs, hv⟩
  have from_s := aligned_ingress cyc edge align (occ s).1 s
  rw [ite_eq_left ⟨rfl, hv.symm⟩, hs] at from_s
  have he := π.injective (from_s.trans toClause.symm)
  exact (Vertex.port.inj he).2.1

private theorem read_aligned_cycle {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (exactly : Exact occ x) (v : Vertex k h c) : π v = nextVertex occ x exactly v := by
  cases v with
  | sep i => exact (aligned_track_end cyc edge align i).1
  | endpoint i b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_track_end cyc edge align i).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [nextVertex, ite_eq_right hb, he]
      exact (aligned_endpoint_buffers align i).2
  | buffer i j =>
    have atBuffer := align i j
    cases hi : x i <;> simp [trackDirection, hi] at atBuffer <;> simp [nextVertex, hi, atBuffer]
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_port_buffers align i j).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [he, nextVertex_ingress]
      exact aligned_ingress cyc edge align i j
  | clause a =>
    let j := chosen occ x exactly a
    obtain ⟨hcl, hv⟩ := chosen_spec occ x exactly a
    have he := aligned_detour_exit cyc edge align (occ j).1 j ⟨rfl, hv.symm⟩
    change π (.clause a) = .port (occ j).1 j (occ j).2.2
    simpa only [j, hcl, hv] using he

/-- Every allowed spanning cycle is precisely the traversal constructed from
an assignment satisfying every exact-one constraint. -/
theorem exists_exact_assignment (cyc : π.IsCycleOn Set.univ) (edge : ∀ v, Allowed occ v (π v)) :
    ∃ (x : Fin k → Bool) (hx : Exact occ x), π = cycleOfAssignment occ x hx := by
  obtain ⟨x, align⟩ := trackDirections cyc edge
  let hx := aligned_exact cyc edge align
  exact ⟨x, hx, Equiv.ext (read_aligned_cycle cyc edge align hx)⟩

/-- The outgoing arc at each separator recovers its track bit, so distinct
satisfying assignments give distinct tours. -/
theorem cycleOfAssignment_injective (occ : Fin h → Fin k × Fin c × Bool) :
    Function.Injective (fun x : {x : Fin k → Bool // Exact occ x} =>
      cycleOfAssignment occ x.val x.property) := by
  intro x y he
  apply Subtype.ext
  funext i
  have e := Equiv.congr_fun he (.sep i)
  have hb := (Vertex.endpoint.inj (show Vertex.endpoint (h := h) (c := c) i (!(x.val i)) =
    .endpoint i (!(y.val i)) from e)).2
  simpa using congrArg Bool.not hb

end HCGadget

end VPVNP
end Computability
end OAI
end
