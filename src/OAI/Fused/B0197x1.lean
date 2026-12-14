-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0197x0
import OAI.Fused.B0179
import OAI.Fused.B0061x1
import OAI.Fused.B0028
import Mathlib.Data.Sym.Card

-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeTerms
section
/-! # The scalar field sum of all genuine cube packet assignments

The independent selectors name one finite cube network per packet. Its internal
edge words and its two external endpoint words are separate indices before the
sum. The antipodal identity collapses them to one common word for each pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Cube Crossing MvPolynomial
open scoped BigOperators Classical
open private commonEnds sum_ends from OAI.Fused.B0197x0

/-- One full cube expansion term in Section 8.3, retaining the shared singleton
bits, both endpoint words, the selector of each packet and its genuine cable words. -/
abbrev CubeTerm (I Sing : Type*) (n b h K s D : ℕ) :=
  (Sing → Bool) × (I → Ends n → Fin (h*b) → Bool) ×
    ((u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment)

variable {I Sing F : Type*} [Fintype I] [CommRing F] {n b h K s D : ℕ}

/-- The assigned host factor times the actual cube table entry at each packet vertex. -/
noncomputable def cubeTermWeight (table : I → TableEntry n b h K s → F)
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (a : CubeTerm I Sing n b h K s D) : F :=
  host a.1 a.2.1 * ∏ i, ∏ v : (packetNetwork D b s (a.2.2.1 i)).Site,
    (packetNetwork D b s (a.2.2.1 i)).read (packetTables (table i) D (a.2.2.1 i))
      (a.2.2.2 i) (a.2.1 i) v

/-- Summation over the entire unfiltered scalar term type gives exactly the host
sum with each antipodal pair using a single common word. -/
theorem sum_cubeTermWeight [Fintype Sing] (table : I → TableEntry n b h K s → F)
    (valid : ∀ i, ValidTables (table i))
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (D : ℕ) :
    (∑ a : CubeTerm I Sing n b h K s D, cubeTermWeight table host a) =
      ∑ w : Sing → Bool, ∑ y : I → Vertex n → Fin (h*b) → Bool, host w (fun i e => y i e.1) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_prod_type]
  let row (x : I → Ends n → Fin (h*b) → Bool) (i : I) (u : Selector n K h)
      (z : (packetNetwork D b s u).Assignment) : F :=
    ∏ v : (packetNetwork D b s u).Site, (packetNetwork D b s u).read (packetTables (table i) D u) z (x i) v
  have contract (x : I → Ends n → Fin (h*b) → Bool) :
      (∑ q : (u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment,
        cubeTermWeight table host (w,x,q)) = host w x * ∏ i, ∏ e : Vertex n,
          if x i (e,false) = x i (e,true) then 1 else 0 := by
    rw [Fintype.sum_sigma]
    change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment, host w x * ∏ i, row x i (u i) (z i)) = _
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, row x i (u i) z :=
        Finset.sum_congr rfl fun u _ => (Fintype.prod_sum fun i z => row x i (u i) z).symm
      _ = ∏ i, ∑ u, ∑ z, row x i u z := (Fintype.prod_sum fun i u => ∑ z, row x i u z).symm
      _ = _ := Finset.prod_congr rfl fun i _ => packet_sum (table i) (valid i) D (x i)
  simp_rw [contract]
  have common := sum_ends (I := I) (n := n) (b := b) (h := h) (Param := Unit) (fun x => C (host w x))
  have result := congrArg (eval (fun _ : Unit => (0:F))) common
  simp only [map_sum,map_mul,map_prod,eval_C,apply_ite,map_one,map_zero] at result
  exact result

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeBudget
section
/-!
# Communication budget for the selected cube coordinate

Every padding slot in a full label pair appears in exactly one packet. Summing
Lemma 8.1 over the resulting packets and adding the singleton pairs gives (8.1)
for every choice of the local selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- A packet's subcube, orientation, and consecutive block number. -/
abbrev Packet (n d blocks : ℕ) :=
  (((Fin (n+1) → Symbols d) × Bool) × Fin blocks)

/-- The number of padded slots over all ordered pairs of product labels. -/
def padded (n d blocks b : ℕ) := (blocks*b) * (d^(n+1))^2

/-- The packet incidences occupy at most all padded slots. -/
theorem packet_count (n d blocks b : ℕ) :
    Fintype.card (Packet n d blocks) * (2^n*b) ≤ padded n d blocks b := by
  classical
  have hi := Fintype.card_congr (packetEquiv n d blocks b)
  have cardTail : Fintype.card ((Fin n → Bool) × Fin b) = 2^n*b := by simp
  change _ = Fintype.card ((Packet n d blocks) × ((Fin n → Bool) × Fin b)) at hi
  rw [Fintype.card_prod (Packet n d blocks) _] at hi
  rw [cardTail] at hi
  rw [← hi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Label (n+1) d × Label (n+1) d ↦
    ∀ i, p.1 i ≠ p.2 i)
  change Fintype.card (FullPair (n+1) d) ≤ _ at h
  simpa only [padded, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_comm]
    using Nat.mul_le_mul_right (blocks*b) h

/-- Total selected cube-edge width across one coordinate cut. -/
noncomputable def edgeLoad {n d blocks : ℕ} (w : Packet n d blocks → Edge (n+1) → ℝ)
    (i : Fin (n+1)) := ∑ p, ∑ x : Vertex (n+1), w p (x,i)

/-- The contribution of the singleton wires to a coordinate's crossing width. -/
def singletonLoad (n d blocks b : ℕ) (i : Fin (n+1)) : ℕ :=
  ∑ u : Label (n+1) d, (blocks*b) * ((singletons u).filter fun v ↦ u i ≠ v i).card

/-- The global cut and selector budget (8.1), for the actual enumerated packets and
singleton pairs. The two per-packet hypotheses are exactly the bounds of Lemma 8.1. -/
theorem coordinate_budget (n d blocks b : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (w : Packet n d blocks → Edge (n+1) → ℝ) (sel : Packet n d blocks → ℝ)
    (hw : ∀ p, ∑ e, w p e ≤ 2*2^n*Real.sqrt (n+1)*b)
    (hs : ∀ p, sel p ≤ η*b) :
    ∃ i, (∀ j, edgeLoad w i + singletonLoad n d blocks b i ≤
        edgeLoad w j + singletonLoad n d blocks b j) ∧
      edgeLoad w i + singletonLoad n d blocks b i + ∑ p, sel p ≤
        padded n d blocks b * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  have packetBits : (Fintype.card (Packet n d blocks) : ℝ) * (2^n*b) ≤ padded n d blocks b :=
    by exact_mod_cast packet_count n d blocks b
  have edgeSum : (∑ i, edgeLoad w i) ≤ 2 * Real.sqrt (n+1) * padded n d blocks b := by
    unfold edgeLoad
    rw [Finset.sum_comm]
    simp_rw [← Fintype.sum_prod_type_right]
    apply (Finset.sum_le_sum fun p _ ↦ hw p).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = 2 * Real.sqrt (n+1) * ((Fintype.card (Packet n d blocks) : ℝ) * (2^n*b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left packetBits (by positivity)
  have single (i : Fin (n+1)) : (singletonLoad n d blocks b i : ℝ) ≤
      padded n d blocks b * ((n+1)/(d : ℝ)) := by
    unfold singletonLoad
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum (fun u _ ↦ ?_)).trans
      (by simpa only [Nat.cast_add, Nat.cast_one, padded] using singleton_fraction n d (blocks*b) hd)
    exact_mod_cast Nat.mul_le_mul_left (blocks*b) (Finset.card_filter_le _ _)
  have selectors : (∑ p, sel p) ≤ padded n d blocks b * η := by
    apply (Finset.sum_le_sum (fun p _ ↦ hs p)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hone : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have hb : (b:ℝ) ≤ 2^n*b := le_mul_of_one_le_left (Nat.cast_nonneg b) hone
    calc
      _ = (Fintype.card (Packet n d blocks) : ℝ) * b * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans packetBits) hη
  exact minimizing_coordinate (edgeLoad w) (fun i ↦ singletonLoad n d blocks b i)
    edgeSum single selectors

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalEnds
section
/-! # Physical packet-end slots on the padded ordered label pairs

Each scalar wire bit has a slot in an ordered pair of labels and an offset
in that pair. A pair differing in every coordinate is assigned to its
subcube, orientation, and block. The remaining pairs keep singleton wires.
At a cube end the first Boolean tag refers to its source and the second
to its destination; singleton ends refer to the same independent bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- An ordinal among the padded wires of a public ordered label pair. -/
abbrev Slot (n d blocks width : ℕ) :=
  (Label (n+1) d × Label (n+1) d) × Fin (blocks * width)

/-- Wires whose ordered labels share a symbol stay as singletons. -/
abbrev SingleSlot (n d blocks width : ℕ) :=
  {p : Label (n+1) d × Label (n+1) d // ¬∀ i, p.1 i ≠ p.2 i} × Fin (blocks * width)

private def cornerEquiv (n : ℕ) : (Fin n → Bool) ≃ Vertex n :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

/-- Split a bit slot into its unique full packet incidence or singleton bit,
retaining the public pair order and contiguous within-pair block numbers. -/
def splitSlot (n d blocks width : ℕ) :
    Slot n d blocks width ≃
      (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width := by
  let differ (p : Label (n+1) d × Label (n+1) d) := ∀ i, p.1 i ≠ p.2 i
  let pieces := ((Equiv.sumCompl differ).symm.prodCongr (Equiv.refl (Fin (blocks * width)))).trans
    (Equiv.sumProdDistrib _ _ _)
  let packet := ((Equiv.refl (FullPair (n+1) d)).prodCongr finProdFinEquiv.symm).trans
    ((packetEquiv n d blocks width).trans ((Equiv.refl _).prodCongr
      ((cornerEquiv n).prodCongr (Equiv.refl _))))
  exact pieces.trans (Equiv.sumCongr packet (Equiv.refl _))

/-- Read one original end from the local bits of a cube or its retained singleton. -/
def readEnd {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool)
    (dst : Bool) (slot : Slot n d blocks width) : Bool :=
  match splitSlot n d blocks width slot with
  | .inl (p, i, j) => ends p (i, dst) j
  | .inr s => single s

/-- Before expanding any packets, their two end words agree. This is a
bijection between all shared bit assignments on padded slots and the
singleton bits together with one word per antipodal pair in every packet. -/
def commonEquiv (n d blocks width : ℕ) :
    (Slot n d blocks width → Bool) ≃
      (SingleSlot n d blocks width → Bool) ×
        (Packet n d blocks → Vertex n → Fin width → Bool) :=
  ((splitSlot n d blocks width).arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.prodComm _ _).trans
      ((Equiv.refl _).prodCongr ((Equiv.curry _ _ _).trans
        (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)))))

/-- With shared antipodal bits, reading either end is inverse to the slot
reindexing, including pairs with no live wires and empty block families. -/
theorem readEnd_common {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (pairs : Packet n d blocks → Vertex n → Fin width → Bool) (dst : Bool)
    (slot : Slot n d blocks width) :
    readEnd single (fun p e => pairs p e.1) dst slot =
      (commonEquiv n d blocks width).symm (single, pairs) slot := by
  change _ = Sum.elim (fun s => pairs s.1 s.2.1 s.2.2) single (splitSlot n d blocks width slot)
  unfold readEnd
  cases splitSlot n d blocks width slot <;> rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalHost
section
/-! # Reading original local tensors after separating the packet ends

Private cables are still guessed once in their cells. For a cable crossing
cells, the source and destination now read their own packet-end bits.
Every unused slot is pinned at both ends. When all antipodal word pairs
agree this reads exactly the original tagged contraction, on its original
external bits and every private assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Every individual bit of the original cross-cell cables. -/
abbrev LiveBit := (e : N.CrossingEdge cell) × Fin (N.width e.val)

/-- Read a cable word at one specified site. The two ends of a private
wire refer to the same private assignment. -/
noncomputable def siteWord (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (publicBit : Bool → LiveBit N cell → Bool) (j : Fin (N.width i.val)) : Bool :=
  if hc : cell (N.src i.val) = cell (N.dst i.val) then
    privateBits _ ⟨i.val, rfl, hc.symm⟩ j
  else
    publicBit (decide (N.src i.val ≠ v)) ⟨⟨i.val, hc⟩, j⟩

omit [Fintype Cell] in
/-- At common public end bits, each site reads precisely the corresponding
wire in the inverse of the public/private assignment bijection. -/
theorem siteWord_common (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    siteWord N cell v i privateBits (fun _ => common) =
      (N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits) i.val := by
  funext j
  by_cases h : cell (N.src i.val) = cell (N.dst i.val)
  · simp [siteWord, Network.cellAssignmentEquiv, h]
  · simp [siteWord, Network.cellAssignmentEquiv, h]

variable {Param Gadget : Type*}

/-- The local entries read in one cell, with independently supplied exterior
ends. This retains every occurrence of a tagged unary or gadget position. -/
noncomputable def cellTag (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (pub : Bool → LiveBit N cell → Bool)
    (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c}, tags v.val (fun i => siteWord N cell v.val i privateBits pub)
    (fun p => x p.val)

/-- The product of local tags becomes the unexpanded tagged path when
public wires have one common bit at their two ends. -/
theorem prod_cellTag_common (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    (∏ c, cellTag N cell tags x privateBits (fun _ => common) c) =
      assignmentEntry N tags
        ((N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits)) x := by
  change (∏ c, ∏ v : {v : N.Site // cell v = c}, _) = _
  simp_rw [siteWord_common]
  exact Fintype.prod_fiberwise cell (N.read tags ((N.cellAssignmentEquiv cell).symm
    ((fun e j => common ⟨e,j⟩), privateBits)) x)

/-- Tag the original sites and enforce the two physical zero pins on every
padded position missing from the crossing-edge directory. -/
noncomputable def host (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool) : Entry Param Gadget :=
  if ∀ i ∉ Set.range slot, readEnd single ends false i = false ∧ readEnd single ends true i = false then
    ∏ c, cellTag N cell tags x privateBits (fun dir i => readEnd single ends dir (slot i)) c
  else 0

/-- Replacing separated cube ends by common words recovers the pinned
host value exactly, even when a selected scalar table entry evaluates to zero. -/
theorem host_common (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :
    let a := (commonEquiv n d blocks width).symm (single, pairs)
    host N cell slot tags x privateBits single (fun p e => pairs p e.1) =
      if ∀ i ∉ Set.range slot, a i = false then
        assignmentEntry N tags
          ((N.cellAssignmentEquiv cell).symm ((fun e j => a (slot ⟨e,j⟩)), privateBits)) x
      else 0 := by
  dsimp only
  simp only [host, readEnd_common, and_self, prod_cellTag_common]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalVertices
section
/-! # Placing each packet's vertices at its actual product-alphabet labels

Reversing a packet's public orientation flips the first cube coordinate.
The source and destination of every antipodal pair then agree with the
two labels attached to its original padded slot. A cube-edge bit changes
the chosen symbol exactly in its own coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {n d blocks width : ℕ}

/-- The symbol choices of an abstract packet vertex in its concrete cube. -/
def cornerBits (p : Packet n d blocks) (v : Vertex (n+1)) : Fin (n+1) → Bool :=
  fun j => if j = 0 then xor (finTwoEquiv (v j)) p.1.2 else finTwoEquiv (v j)

/-- The product-alphabet label of an actual packet vertex. -/
def vertexLabel (p : Packet n d blocks) (v : Vertex (n+1)) : Label (n+1) d :=
  fun j => if cornerBits p v j then (p.1.1 j).val.2 else (p.1.1 j).val.1

private theorem bit_flip (x : ZMod 2) : finTwoEquiv ((x + (1 : ZMod 2)) : ZMod 2) = !(finTwoEquiv x) := by
  decide +revert

private theorem corner_start (p : Packet n d blocks) (v : Vertex n) :
    cornerBits p (start v) = Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun j => finTwoEquiv (v j)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change xor false p.1.2 = p.1.2
    cases p.1.2 <;> rfl
  · simp [cornerBits, start]

private theorem corner_stop (p : Packet n d blocks) (v : Vertex n) :
    cornerBits p (stop v) = fun j => !(Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) j) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change xor true p.1.2 = !p.1.2
    cases p.1.2 <;> rfl
  · simp [cornerBits, stop, start, bit_flip]

/-- Both labels of an original full-pair slot are the two actual antipodal
vertices used by its selected local tables. -/
theorem inverseSlot_labels (p : Packet n d blocks) (v : Vertex n) (j : Fin width) :
    ((splitSlot n d blocks width).symm (.inl (p, v, j))).1 =
      (vertexLabel p (start v), vertexLabel p (stop v)) := by
  apply Prod.ext <;> funext i
  · unfold vertexLabel
    rw [corner_start]
    rfl
  · unfold vertexLabel
    rw [corner_stop]
    change (if Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i then _ else _) =
      (if !(Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i) then _ else _)
    cases Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i <;> rfl

/-- An actual internal cube edge changes its label only in its own coordinate.
That bit therefore crosses exactly one of the candidate grouping cuts. -/
theorem vertexLabel_head_eq_iff (p : Packet n d blocks) (e : Edge (n+1)) (j : Fin (n+1)) :
    vertexLabel p (head e) j = vertexLabel p e.1 j ↔ j ≠ e.2 := by
  have distinct := (p.1.1 j).property.ne
  by_cases h : j = e.2
  · subst j
    have hflip : cornerBits p (head e) e.2 = !(cornerBits p e.1 e.2) := by
      have he : head e e.2 = e.1 e.2 + (1 : ZMod 2) := by simp [head, step]
      simp only [cornerBits, he, bit_flip]
      split <;> first | rfl | (cases finTwoEquiv (e.1 e.2) <;> cases p.1.2 <;> rfl)
    simp only [vertexLabel, hflip, ne_self_iff_false, iff_false]
    cases cornerBits p e.1 e.2 <;> simp [distinct, Ne.symm distinct]
  · have he : head e j = e.1 j := by simp [head, step, Pi.single_eq_of_ne h]
    have bits : cornerBits p (head e) j = cornerBits p e.1 j := by
      simp only [cornerBits, he]
    simp [vertexLabel, bits, h]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclaration
section
/-! # Declaring the pair rows for the selected physical cube packets

A packet contributes to the row indexed by the two symbols of its subcube
at the proposed grouping coordinate. A singleton contributes to the row of
its own two endpoint symbols, which can coincide. For each candidate cut
the count uses the actual selected edge widths, independently of the
proposed grouping. Consequently the declared least minimizer and every row
entry are uniquely forced on each passing computation path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Each entity to which one public declaration row is assigned. -/
abbrev Item (n d blocks width : ℕ) := Packet n d blocks ⊕ SingleSlot n d blocks width

/-- The unordered pair of groups for a packet or singleton. The diagonal
rows retain the singleton wires with co-located endpoint groups. -/
def itemRow {width : ℕ} (i : Fin (n+1)) : Item n d blocks width → Sym2 (Fin d)
  | .inl p => Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
  | .inr z => Sym2.mk (z.1.val.1 i) (z.1.val.2 i)

/-- The actual label of each cube vertex belongs to the packet's symbol row. -/
theorem vertex_mem_row {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    vertexLabel p v i ∈ itemRow i (.inl p : Item n d blocks width) := by
  simp only [itemRow, Sym2.mem_iff, vertexLabel]
  split <;> simp

/-- Both original endpoint symbols of a singleton belong to its single assigned row. -/
theorem singleton_mem_row {width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) :
    z.1.val.1 i ∈ itemRow i (.inr z : Item n d blocks width) ∧
      z.1.val.2 i ∈ itemRow i (.inr z : Item n d blocks width) :=
  ⟨Sym2.mem_mk_left .., Sym2.mem_mk_right ..⟩

/-- A selected packet contributes precisely its internal edges in the cut
direction. A retained singleton contributes its one bit if its symbols differ. -/
def crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Item n d blocks (h*b) → Fin (n+1) → ℕ
  | .inl p, j => ∑ v : Vertex (n+1), payload (onEdge s) (select p).2 (v,j)
  | .inr z, j => (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat

/-- Counting all internal cube edges whose placed labels differ gives the
packet's declared directional contribution. -/
theorem packet_crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ e : Edge (n+1),
      if vertexLabel p (head e) j ≠ vertexLabel p e.1 j then payload (onEdge s) (select p).2 e else 0 := by
  simp [crossCount, vertexLabel_head_eq_iff, Fintype.sum_prod_type]

/-- Total actual width crossing a candidate coordinate. -/
def cutWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) : ℕ :=
  ∑ a : Item n d blocks (h*b), crossCount b s select a j

/-- The public tie-breaking choice of the first minimum directional width. -/
def chosen (b s : ℕ) (select : Packet n d blocks → Selector n K h) : Fin (n+1) :=
  firstMinimum (cutWidth b s select)

/-- Coordinate and all unordered symbol-pair row lengths advertised on the broadcast. -/
abbrev LengthDeclaration (n d : ℕ) :=
  Fin (n+1) × (Sym2 (Fin d) → Fin (n+1) → ℕ)

/-- The actual public checks for a profile's selected packet summands. -/
def passesLengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) : Prop :=
  passes itemRow (crossCount b s select) D

/-- The column totals of any proposed coordinate are independent of that
proposal and equal the actual number of crossing bits. -/
theorem sum_pair_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) :
    (∑ r : Sym2 (Fin d), subtotals itemRow (crossCount b s select) i r j) =
      cutWidth b s select j :=
  sum_subtotals _ _ _ _

/-- The passing declaration has exactly the first minimum and the local rows
computed from the selected summands, including all same-symbol rows. -/
theorem passesLengths_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) :
    passesLengths b s select D ↔
      D = (chosen b s select, subtotals itemRow (crossCount b s select) (chosen b s select)) := by
  constructor
  · rintro ⟨hrows,hmin⟩
    have hi : D.1 = chosen b s select := by
      simpa only [hrows,sum_pair_lengths,chosen] using hmin
    exact Prod.ext hi (by ext r j; rw [hrows,hi])
  · rintro rfl
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [sum_pair_lengths, chosen]

/-- For every tuple of packet selectors there is precisely one passing row
array and grouping coordinate. This does not change the number of paths. -/
theorem existsUnique_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    ∃! D : LengthDeclaration n d, passesLengths b s select D :=
  existsUnique_declaration _ _

/-- Every packet meets two different symbols in the proposed grouping, even
when its orientation is reversed or its selected internal width is zero. -/
theorem packet_row_not_diag {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) :
    ¬(itemRow i (.inl p : Item n d blocks width)).IsDiag := by
  rw [itemRow, Sym2.mk_isDiag_iff]
  exact (p.1.1 i).property.ne

/-- A same-symbol declaration row has no bits crossing that grouping cut.
It can still contain local singleton slots or data. -/
theorem diagonal_row_width (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (r : Sym2 (Fin d)) (hr : r.IsDiag) :
    subtotals itemRow (crossCount b s select) i r i = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases he : itemRow i a = r
  · rw [ite_eq_left he]
    rw [← he] at hr
    cases a with
    | inl p => exact (packet_row_not_diag i p hr).elim
    | inr z =>
      rw [itemRow, Sym2.mk_isDiag_iff] at hr
      simp [crossCount,hr]
  · exact ite_eq_right he

/-- The length of the selector prefix in a pair's shared list. This depends on
the grouping coordinate and packet family but not on the actual selector words. -/
def rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d)) : ℕ :=
  ∑ p : Packet n d blocks, if itemRow i (.inl p : Item n d blocks 0) = r
    then VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h else 0

/-- Selector broadcasts occur only in off-diagonal symbol rows. -/
theorem diagonal_row_selectors (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d))
    (hr : r.IsDiag) : rowSelectorBits n d blocks K h i r = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right fun e => packet_row_not_diag i p (e ▸ hr)

/-- Summing the row selector lengths counts precisely one fixed-width selector
word per packet. -/
theorem sum_rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) :
    (∑ r, rowSelectorBits n d blocks K h i r) =
      Fintype.card (Packet n d blocks) * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  rw [Finset.sum_comm]
  simp

/-- All local checks force every advertised row entry to fit inside its
physical column width. -/
theorem declared_entry_le (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) (r : Sym2 (Fin d)) (j : Fin (n+1)) :
    D.2 r j ≤ cutWidth b s select j := by
  rw [hp.1 r j, ← sum_pair_lengths b s select D.1 j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) D.1 row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- Attach the unique passing declaration to each original path. The path's
selector tuple determines all rows and the coordinate. Forgetting the
declaration is the exact inverse, even when several paths choose equal selectors. -/
def declareEquiv {A : Type*} (b s : ℕ) (selectors : A → Packet n d blocks → Selector n K h) :
    A ≃ ((a : A) × {D : LengthDeclaration n d // passesLengths b s (selectors a) D}) where
  toFun a := ⟨a, ⟨_, (passesLengths_iff b s (selectors a) _).mpr rfl⟩⟩
  invFun := Sigma.fst
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨a,D⟩
    exact congrArg (Sigma.mk a) (Subtype.ext ((passesLengths_iff _ _ _ _).mp D.property).symm)

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclarationWords
section
/-! # Fixed binary words for the physical length declaration

Before reading any selectors, all parties know a uniform upper bound on every
advertised row length. The coordinate and all row entries are encoded by
fixed-width words. Every selector tuple admits exactly one passing broadcast
bit assignment, even when the available code space exceeds the legal range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase VPVNP.RAMSerialization
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Public bound on any column, independent of the choices of summands. -/
def declarationCap (n d blocks b h s : ℕ) : ℕ :=
  Fintype.card (Packet n d blocks)*(h*s) + Fintype.card (SingleSlot n d blocks (h*b))

/-- Every directional width is bounded by the sum of all selected supply-edge
widths and all retained singleton slots. The latter upper bound is public. -/
theorem cutWidth_le_cap (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    cutWidth b s select j ≤ declarationCap n d blocks b h s := by
  have packet (p : Packet n d blocks) : crossCount b s select (.inl p) j ≤ h*s := by
    rw [packet_crossCount]
    calc
      _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
        Finset.sum_le_sum fun _ _ => by split <;> omega
      _ = h*s := by unfold payload; rw [Finset.sum_comm]; simp [onEdge]
  have single (z : SingleSlot n d blocks (h*b)) : crossCount b s select (.inr z) j ≤ 1 :=
    Bool.toNat_le _
  rw [cutWidth, Fintype.sum_sum_type]
  simpa only [declarationCap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] using
    Nat.add_le_add (Finset.sum_le_sum (s := (Finset.univ : Finset (Packet n d blocks))) (fun p _ => packet p))
      (Finset.sum_le_sum (s := (Finset.univ : Finset (SingleSlot n d blocks (h*b)))) (fun z _ => single z))

/-- One raw fixed-width binary word for a public range of size `limit`. -/
abbrev Code (limit : ℕ) := Fin (Nat.clog 2 limit) → Bool

/-- Decode a raw public word, including the integers outside the intended range. -/
def readCode (limit : ℕ) (a : Code limit) : ℕ := ((wordBits _).symm a).val

/-- Encode an in-range integer in the fixed number of binary places. -/
def writeCode (limit x : ℕ) (hx : x < limit) : Code limit :=
  wordBits _ ⟨x, hx.trans_le (Nat.le_pow_clog (by decide : 1 < 2) limit)⟩

private theorem read_write (limit x : ℕ) (hx : x < limit) :
    readCode limit (writeCode limit x hx) = x := by simp [readCode, writeCode]

private theorem read_injective (limit : ℕ) : Function.Injective (readCode limit) :=
  Fin.val_injective.comp (wordBits (Nat.clog 2 limit)).symm.injective

/-- A broadcast of one coordinate and one word for each symbol row and each cut. -/
abbrev Broadcast (n d cap : ℕ) :=
  Code (n+1) × (Sym2 (Fin d) → Fin (n+1) → Code (cap+1))

/-- Check the coordinate's range, decode all row entries, and run the genuine
physical declaration checks. Those checks reject surplus row codes as well. -/
def passesBroadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (a : Broadcast n d (declarationCap n d blocks b h s)) : Prop :=
  ∃ i : Fin (n+1), readCode _ a.1 = i.val ∧
    passesLengths b s select (i,fun r j => readCode _ (a.2 r j))

/-- The unique candidate that the local row checks and least-minimizer check
accept. The width and position of every field are fixed before the selectors. -/
def broadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Broadcast n d (declarationCap n d blocks b h s) :=
  let i := chosen b s select
  let D : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  have hp : passesLengths b s select D := (passesLengths_iff ..).mpr rfl
  (writeCode _ i.val i.isLt, fun r j => writeCode _ (D.2 r j)
    (Nat.lt_succ_of_le ((declared_entry_le b s select D hp r j).trans (cutWidth_le_cap b s select j))))

/-- Equality of raw broadcasts follows from the values of every checked word. -/
theorem passesBroadcast_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (a : Broadcast n d (declarationCap n d blocks b h s)) :
    passesBroadcast b s select a ↔ a = broadcast b s select := by
  constructor
  · rintro ⟨i,hi,hp⟩
    have he := (passesLengths_iff b s select _).mp hp
    have hrow := congrArg Prod.snd he
    have hic : i = chosen b s select := congrArg Prod.fst he
    apply Prod.ext
    · apply read_injective
      simpa only [broadcast,read_write,hic] using hi
    · funext r j
      apply read_injective
      simpa only [broadcast,read_write] using congrFun (congrFun hrow r) j
  · rintro rfl
    refine ⟨chosen b s select, ?_, ?_⟩
    · simp only [broadcast,read_write]
    · apply (passesLengths_iff ..).mpr
      simp only [broadcast,read_write]

/-- Precisely one passing raw bit assignment exists, including for singleton
or empty row ranges and non-power-of-two numbers of groups. -/
theorem unique_passing_broadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    ∃! a : Broadcast n d (declarationCap n d blocks b h s), passesBroadcast b s select a :=
  ⟨broadcast b s select, (passesBroadcast_iff ..).mpr rfl,
    fun _ ha => (passesBroadcast_iff ..).mp ha⟩

/-- Guessing all physical declaration words and rejecting invalid broadcasts
preserves every original path weight exactly once. -/
theorem sum_passing_broadcast {R : Type*} [AddCommMonoid R]
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (w : R) :
    (∑ a : Broadcast n d (declarationCap n d blocks b h s),
      if passesBroadcast b s select a then w else 0) = w := by
  simp [passesBroadcast_iff]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
