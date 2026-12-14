-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0353x2
import OAI.Fused.B0280x0

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowAllocation
section
/-! # Address bounds shared by all owned views of the native team loop

The primary and secondary headers precede the packet array. The power
table and ordered shared buffers may also follow the whole vertex directory.
Every store to a packet or singleton is separated from those actual sources.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally
open Padding.Banks
open private packet_end_le from OAI.Fused.B0353x2

variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout)

/-- The primary/secondary headers, alphabet powers, and actual ordered endpoint views. -/
def source (power n : ℕ) : Set ℕ :=
  (Set.Ico (l.header+13+l.d*l.d*(n+1)) (l.header+13+2*(l.d*l.d*(n+1))+(n+1)) ∪
    Set.Ico l.ownerBase (l.ownerBase+l.d)) ∪ (
  Set.Ico l.frame (l.frame+112) ∪ Set.Ico l.header (l.header+13) ∪
    Set.Ico power (power+n+1) ∪ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)))

/-- Common header and address arithmetic used for either directed role of a symbol pair. -/
def rowLayout (power : ℕ) : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,l.header,A.packetBase⟩

/-- Allocation of the true physical data and all immutable inputs. Each
condition refers to one complete contiguous range, independent of any row. -/
structure Allocation (power vertexBase stop w : ℕ) : Prop where
  /-- Numeric conditions for reading the frame and iterating the local packet counters. -/
  packets : PacketRoom (rowLayout A l power) w n b h K s l.frame
  /-- The product-label key and whole singleton reservation fit in one word. -/
  singles : SingleRoom w n d (blocks*(h*b)) l.frame A.singleBase
  /-- The singleton array follows every packet rectangle. -/
  orderPackets : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase
  /-- Vertex records follow every ordered singleton. -/
  orderSingles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ vertexBase
  /-- The directory sentinel is an actual machine word. -/
  endFit : stop < 2^w
  /-- The whole primary frame precedes the packet reservation. -/
  frame : l.frame+112 ≤ A.packetBase
  /-- All secondary header words precede the packet reservation. -/
  header : l.header+13 ≤ A.packetBase
  /-- Both dense declaration tables and all public totals precede the packet bank. -/
  declaration : l.header+13+2*(l.d*l.d*(n+1))+(n+1) ≤ A.packetBase
  /-- The greedy group owner array lies outside all scatter and directory writes. -/
  owners : l.ownerBase+l.d ≤ A.packetBase ∨ stop ≤ l.ownerBase
  /-- The powers lie outside the complete scatter and directory interval. -/
  powers : power+n+1 ≤ A.packetBase ∨ stop ≤ power
  /-- All ordered endpoint views lie outside the complete scatter and directory interval. -/
  views : l.viewBase+l.stride*(l.d*l.d) ≤ A.packetBase ∨ stop ≤ l.viewBase

variable {A l} {power vertexBase stop : ℕ}

/-- The setup code reads the actual header words and powers from this source. -/
theorem frame_protected : Protected (rowLayout A l power) n l.frame (source l power n) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro j hj
    have upper : j < 112 := by simp at hj; omega
    exact Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left upper _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 7 < 13) _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 8 < 13) _⟩)))
  · intro j hj
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change power+j < power+n+1; omega⟩))

/-- Every primary frame word is in the preserved source. -/
theorem primary {j : ℕ} (hj : j < 112) : l.frame+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each source address lies entirely before the packet array or beyond
the global vertex-directory sentinel, independently of the current side. -/
theorem Allocation.outside (a : Allocation A l power vertexBase stop w) {j : ℕ}
    (hj : j ∈ source l power n) : j < A.packetBase ∨ stop ≤ j := by
  rcases hj with (decl | owner) | (((frame | header) | powers) | views)
  · exact Or.inl (decl.2.trans_le a.declaration)
  · exact a.owners.elim (fun low => Or.inl (owner.2.trans_le low)) (fun hi => Or.inr (hi.trans owner.1))
  · exact Or.inl (frame.2.trans_le a.frame)
  · exact Or.inl (header.2.trans_le a.header)
  · exact a.powers.elim (fun low => Or.inl (powers.2.trans_le low)) (fun hi => Or.inr (hi.trans powers.1))
  · exact a.views.elim (fun low => Or.inl (views.2.trans_le low)) (fun hi => Or.inr (hi.trans views.1))

/-- Every physical packet write in every selected row is in its actual
allocated rectangle, outside all immutable sources. -/
theorem Allocation.packetDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (p : Packet n d blocks) {j : ℕ} (hj : j < bankWidth n b h K s) :
    A.packetAddr p+j ∉ source l power n ∧ A.packetAddr p+j < 2^w := by
  have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
  have hi := (Nat.add_lt_add_left hj (A.packetAddr p)).trans_le ((packet_end_le A p).trans a.orderPackets)
  have lim := (Nat.le_add_right _ _).trans (a.orderSingles.trans space)
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),(hi.trans_le lim).trans a.endFit⟩

/-- Every ordered label pair has a represented destination interval disjoint
from the immutable inputs, including pairs outside the selected direction. -/
theorem Allocation.singleDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (u v : Label (n+1) d) {j : ℕ} (hj : j < blocks*(h*b)) :
    let addr := singleBase A.singleBase (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ source l power n ∧ addr < 2^w := by
  intro addr
  let k := (finFunctionFinEquiv u).val*d^(n+1)+(finFunctionFinEquiv v).val
  have hk : k < d^(n+1)*d^(n+1) := by
    have hi := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
    change (finFunctionFinEquiv v).val+d^(n+1)*(finFunctionFinEquiv u).val < _ at hi
    simpa only [k,Nat.mul_comm,Nat.add_comm] using hi
  have step := Nat.mul_le_mul_right (blocks*(h*b)) hk
  rw [Nat.succ_mul] at step
  change A.singleBase+k*(blocks*(h*b))+j ∉ _ ∧ A.singleBase+k*(blocks*(h*b))+j < _
  have room := a.orderSingles.trans space
  have lower := (Nat.le_add_right ..).trans a.orderPackets
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),by have := a.endFit; omega⟩

/-- Shared input words remain resident when the source is enlarged to include
the header and power-table fields of the current team. -/
theorem resident_views {m : Memory w} {ptr : ℕ} {xs : List Bool}
    (read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m ptr xs) :
    Resident (source l power n) m ptr xs :=
  ⟨read.bits,fun j hj => ⟨Or.inr (Or.inr (read.addresses j hj).1),(read.addresses j hj).2⟩⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPreparedView
section
/-! # Deriving a native side's inputs from the actual outer row preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ}

/-- Linear index of the directed view, with the owner's local group first. -/
def key (v : Fin d × Fin d) : ℕ := (finProdFinEquiv v).val

/-- The side of a strict row selected by the outer native cursor. -/
def oriented (p : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then p.val.swap else p.val

/-- Division and remainder recover both actual endpoint symbols of the native key. -/
theorem key_digits (v : Fin d × Fin d) : key v/d = v.1.val ∧ key v%d = v.2.val :=
  ⟨congrArg (fun p : Fin d × Fin d => p.1.val) (finProdFinEquiv.symm_apply_apply v),
    congrArg (fun p : Fin d × Fin d => p.2.val) (finProdFinEquiv.symm_apply_apply v)⟩

/-- Initial scalar frame image after the header, power table and declared coordinate
have been installed. The delivered row streams enter separately from the returned receiver. -/
structure Seed (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Actual primary frame base. -/
  frame : readings pub 0 = l.frame
  /-- Number of public symbols. -/
  alphabet : l.d = d
  /-- Decoded grouping coordinate. -/
  axis : l.axis = A.axis.val
  /-- Exact installed selector prefix for a strict pair. -/
  selectorCount : l.selectors = 2*blocks*(d.choose 2)^n*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- True primary, secondary and power-table inputs. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- The number of product-label codes in the real frame. -/
  labels : readings m (l.frame+56) = d^(n+1)
  /-- Absolute singleton bank pointer in the real frame. -/
  singles : readings m (l.frame+88) = A.singleBase

variable {A : Data n d blocks b h K s} {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ}
variable {pub : Arg → Word w} {original m : Memory w}

private theorem pointer {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
  Fin.ext (eqn.trans (word_val _ _ (eqn ▸ v.isLt)).symm)

/-- Transfer every loaded scalar and power across previous physical row updates. -/
theorem Seed.transfer (seed : Seed A l power pub original) (same : ∀ j ∈ source l power n, m j = original j) :
    Seed A l power pub m := by
  have fr : (pub 0).val = l.frame := seed.frame
  have hprotected : Protected (rowLayout A l power) n (pub 0).val (source l power n) := fr ▸ frame_protected
  exact ⟨seed.frame,seed.alphabet,seed.axis,seed.selectorCount,hprotected.loaded seed.loaded same,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.labels,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.singles⟩

/-- The native quotient, remainder, sorted symbols and owner bit are exactly the
strict row's expected calling convention, on both incident views. -/
theorem strict_entry (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) (r : Bank w)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    Entry A.axis p.val.1 p.val.2 r ∧ readings r 3 = (if high then p.val.2 else p.val.1).val := by
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  refine ⟨⟨prepared.zero,prepared.one,prepared.axis.trans seed.axis,?_,?_⟩,?_⟩
  · apply prepared.smaller.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.min_eq_left lt.le,Nat.min_eq_right lt.le]
  · apply prepared.larger.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.max_eq_right lt.le,Nat.max_eq_left lt.le]
  · apply prepared.localGroup.trans
    rw [left]
    cases high <;> rfl

/-- For this actual directed view the crossing cursor follows its true selector prefix. -/
theorem strict_crossing (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) :
    let q := key (oriented p high)
    l.crossing q = l.view q+(commonSelectors A.select A.axis p).length := by
  intro q
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  have ne : q/l.d ≠ q%l.d := by
    change key (oriented p high)/l.d ≠ key (oriented p high)%l.d
    rw [left,right]
    cases high <;> simpa [oriented] using (by first | exact lt.ne | exact lt.ne')
  rw [TeamRowPrepare.Layout.crossing,ite_eq_right ne,commonSelectors_length,strict_rowSelectorBits,seed.selectorCount]

/-- The true routed words from either directed endpoint and the actual outer
prepare return suffice for the full native strict-side execution. -/
theorem strict_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (p : Symbols d) (high : Bool) (r : Bank w) (out : ℕ) (output : readings r 7 = out)
    (before : vertexBase ≤ out) (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    (sels : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p))
    (crosses : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))) :
    let q := key (oriented p high)
    SideReady (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out)
      pub (source l power n) r m := by
  intro q
  have current := seed.transfer same
  have lim := before.trans ((Nat.le_add_right _ _).trans room)
  obtain ⟨entry,group⟩ := strict_entry seed p high r prepared
  have hframe : (pub 0).val = l.frame := seed.frame
  refine ⟨entry,group,pointer prepared.selectorCursor,pointer prepared.crossingCursor,output,rfl,current.loaded,
    hframe ▸ space.packets,hframe ▸ space.singles,hframe ▸ frame_protected,hframe ▸ primary (by decide),hframe ▸ primary (by decide),
    hframe ▸ current.labels,hframe ▸ current.singles,(resident_views sels).congr same,?_,
    fun u _ j hj => space.packetDest lim u hj,fun u v j hj => space.singleDest lim u v hj,
    space.orderPackets,space.orderSingles.trans before,room.trans_lt space.endFit⟩
  change Resident (source l power n) m (l.crossing q) _
  rw [strict_crossing seed p high]
  exact (resident_views crosses).congr same

/-- All protected words remain usable after this strict side, whether they
precede the physical packet bank or follow the global directory. -/
theorem strict_source (space : Allocation A l power vertexBase stop w) (p : Symbols d) (high : Bool)
    {r t : Bank w} {mt : Memory w} (sel cross out : ℕ) (before : vertexBase ≤ out)
    (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (post : SideResult (A.packet p high sel cross) (A.side power l.header out) (source l power n) r m t mt) :
    ∀ j ∈ source l power n, mt j = m j := by
  intro j hj
  rcases space.outside hj with low | high
  · have hpack := (Nat.le_add_right ..).trans space.orderPackets
    have hsing := (Nat.le_add_right ..).trans space.orderSingles
    exact post.source j hj (low.trans_le (hpack.trans (hsing.trans before)))
  · exact post.above j hj (room.trans high)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterArenaWordBounds
section
/-! # Word bounds for the row scan from the two allocated data bank sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open RoutingISA RoutingISA.OwnedStages Physical.Owned Tally

/-- Fitting the ends of the allocated packet and singleton banks also fits
the intermediate public key, digit and trial counters. The independent finite
cube selector/vertex alphabet and the power directory are bounded separately. -/
theorem bankRooms (row : OwnedRowSetup.Layout) (w n b h K s frame singleBase endAddr : ℕ)
    (alphabet : 0 < row.d) (bits : 0 < row.blocks*row.bc) (width : 0 < bankWidth n b h K s)
    (frameEnd : frame+112 ≤ row.bank) (headEnd : row.header+13 ≤ row.bank)
    (powerEnd : row.power+n+1 ≤ endAddr)
    (packetEnd : row.bank+(row.d*row.d)^(n+1)*2*row.blocks*bankWidth n b h K s ≤ singleBase)
    (singleEnd : singleBase+row.d^(n+1)*row.d^(n+1)*(row.blocks*row.bc) ≤ endAddr)
    (endFit : endAddr < 2^w) (finiteCube : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    PacketRoom row w n b h K s frame ∧ SingleRoom w n row.d (row.blocks*row.bc) frame singleBase := by
  let Z := row.d^(n+1)
  have Zpos : 0 < Z := pow_pos alphabet _
  have blockPos : 0 < row.blocks := Nat.pos_of_mul_pos_right bits
  have grow : row.d^n ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_right _ alphabet
  have digit : row.d ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos alphabet _)
  have key : Z*Z ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_right _ bits
  have len : row.blocks*row.bc ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_left _ (Nat.mul_pos Zpos Zpos)
  have keyFit : Z*Z < 2^w := key.trans_lt ((Nat.le_add_left _ singleBase).trans_lt (singleEnd.trans_lt endFit))
  have squares : row.d*row.d < 2^w := (Nat.mul_le_mul digit digit).trans_lt keyFit
  have endpoints : row.d^n*row.d^n < 2^w := (Nat.mul_le_mul grow grow).trans_lt keyFit
  have squarePos : 0 < row.d*row.d := Nat.mul_pos alphabet alphabet
  have packetCount : (row.d*row.d)^n*2*row.blocks ≤ (row.d*row.d)^(n+1)*2*row.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ squarePos))
  have cap := (Nat.le_add_left _ row.bank).trans packetEnd
  have trialBound := (packetCount.trans (Nat.le_mul_of_pos_right _ width)).trans cap
  have widthBound := (Nat.le_mul_of_pos_left (bankWidth n b h K s)
    (Nat.mul_pos (Nat.mul_pos (pow_pos squarePos _) (by decide)) blockPos)).trans cap
  have singleFit := singleEnd.trans_lt endFit
  have baseFit : singleBase < 2^w := (Nat.le_add_right _ _).trans_lt singleFit
  have bankFit : row.bank < 2^w := ((Nat.le_add_right _ _).trans packetEnd).trans_lt baseFit
  refine ⟨⟨⟨by omega,by omega,by omega,squares,endpoints,?_⟩,trialBound.trans_lt baseFit,finiteCube,
    widthBound.trans_lt baseFit,width,packetEnd.trans baseFit.le⟩,⟨by omega,keyFit.le,singleFit⟩⟩
  exact len.trans_lt ((Nat.le_add_left _ singleBase).trans_lt singleFit)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPreparedDiagonal
section
/-! # Inputs of the actual diagonal team view

A diagonal role takes no shared bits. Every selected singleton value is a
private choice, stored in the real ordered label-pair rectangle. The outer
machine already supplied both identical symbols and both absolute cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ} {A : Data n d blocks b h K s}
variable {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Complete diagonal calling convention and prepared destinations from the actual outer prepare return. -/
structure DiagonalReady (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (g : Fin d) (pub : Arg → Word w) (r : Bank w) (m : Memory w) : Prop where
  /-- The grouping axis and both ordered endpoint registers. -/
  entry : Entry A.axis g g r
  /-- Actual cursor at the start of the diagonal's empty selector prefix. -/
  selector : r 36 = word w (l.view (key (g,g)))
  /-- Actual cursor at the start of the diagonal's empty crossing stream. -/
  crossing : r 37 = word w (l.crossing (key (g,g)))
  /-- Current header and alphabet powers. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- Machine-word bounds of the common setup. -/
  fit : (rowLayout A l power).Fits w n (readings pub 0)
  /-- The genuine destination words and empty source prefix for every selected singleton. -/
  prepared : (A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))).PreparedRow (source l power n) m
  /-- Protected actual singleton frame operands. -/
  fields : (pub 0).val+56 ∈ source l power n ∧ (pub 0).val+88 ∈ source l power n
  /-- Product-label range read from the native frame. -/
  labels : readings m ((pub 0).val+56) = d^(n+1)
  /-- Absolute singleton destination base read from the native frame. -/
  bank : readings m ((pub 0).val+88) = A.singleBase
  /-- Fit of both the endpoint keys and their physical address intervals. -/
  room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase

/-- A diagonal role is prepared by the same concrete header and allocation as a strict
role. No incoming payload or table of per-row preparation certificates is necessary. -/
theorem diagonal_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop) (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    DiagonalReady A l power g pub r m := by
  have current := seed.transfer same
  have fr : (pub 0).val = l.frame := seed.frame
  let q := key (g,g)
  let D := A.single g g (l.view q) (l.crossing q)
  have left : q/l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).1
  have right : q%l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).2
  have ready : D.PreparedRow (source l power n) m := by
    apply D.preparedRow_of_streams
    · change Resident (source l power n) m D.crossing (if g=g then [] else _)
      simp only [ite_true]
      exact Resident.nil ..
    · intro t _ j hj
      exact space.singleDest room (D.pair t).1 (D.pair t).2 hj
  have rs : (r 36).val = l.view q := prep.selectorCursor
  have rc : (r 37).val = l.crossing q := prep.crossingCursor
  refine ⟨⟨prep.zero,prep.one,prep.axis.trans seed.axis,?_,?_⟩,
    Fin.ext (rs.trans (word_val _ _ (rs ▸ (r 36).isLt)).symm),
    Fin.ext (rc.trans (word_val _ _ (rc ▸ (r 37).isLt)).symm),current.loaded,
    seed.frame ▸ space.packets.layout,ready,⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,
    fr ▸ current.labels,fr ▸ current.singles,fr ▸ space.singles⟩
  · apply prep.smaller.trans
    change min (q/l.d) (q%l.d) = _
    simp only [left,right,min_self]
  · apply prep.larger.trans
    change max (q/l.d) (q%l.d) = _
    simp only [left,right,max_self]

/-- The actual native diagonal role writes exactly its owned singleton words and retains all
protected frame, declared-row, owner and routed-view words for the next iteration. -/
theorem diagonal_scatter (g : Fin d) (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (ready : DiagonalReady A l power g pub r m) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n d)).1 ∧
        mt = (D.before m (singlePairTrials n d)).2 ∧ ∀ j ∈ source l power n, mt j = m j) := by
  intro q D
  have run := singleStage_run pub mac (rowLayout A l power) D (source l power n) r m ready.entry
    ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation
  apply run.mono le_rfl
  rintro t mt ⟨keep,rs,rc,hm⟩
  exact ⟨keep,rs,rc,hm,fun j hj => (congrFun hm j).trans (D.before_source m ready.prepared _ j hj)⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end
