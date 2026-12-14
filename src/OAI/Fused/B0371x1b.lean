-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0357
import OAI.Computability.BorderVNP.CubeHostScatterProgram
import OAI.Computability.BorderVNP.DiagonalExternalFragmentRestore
import OAI.Computability.BorderVNP.CubeHostScatterReadback
import OAI.Fused.B0281x0
import OAI.Computability.BorderVNP.DiagonalExternalFragmentCover
import OAI.Computability.BorderVNP.DiagonalExternalFragmentPadding

-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentCableMemory
section
/-! # The cable geometry image after an actual host-scatter run

The occupied and vacant cable rows are both read-only metadata of the
host program. Their preservation follows already from separation of each
write from its inputs, including when distinct output intervals overlap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open BorderVNP.Cube RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {l : HostScatter.Layout} {before after : ℕ → ℕ}

/-- The physical interval occupied by all cable triples and both endpoint
offsets is in the host's immutable input. -/
theorem cableRectangle_input (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : l.Input before a := by
  by_cases triple : a < l.cables+3*l.count
  · let i := (a-l.cables)/3
    have bound : i < l.count := by dsimp [i]; omega
    have pos : a = l.cables+3*i ∨ a = l.cables+3*i+1 ∨ a = l.cables+3*i+2 := by
      dsimp [i]; omega
    refine ⟨i,bound,false,Or.inl ?_⟩
    rcases pos with h | h | h <;> simp [HostScatter.Layout.rowReads,h]
  · let i := (a-l.relative)/2
    have bound : i < l.count := by dsimp [i]; omega
    have pos : a = l.relative+2*i ∨ a = l.relative+2*i+1 := by dsimp [i]; omega
    rcases pos with h | h
    · exact ⟨i,bound,false,Or.inl (by simp [HostScatter.Layout.rowReads,h])⟩
    · exact ⟨i,bound,true,Or.inl (by simp [HostScatter.Layout.rowReads,h])⟩

/-- A frozen post-run image reads every word of the cable geometry from
the original geometry block. -/
theorem cableRectangle_frozen (frozen : l.Frozen before after)
    (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : after a = before a :=
  frozen a (cableRectangle_input relative lo hi)

private theorem prefix_frozen {w : ℕ} (fit : l.Fits w before) {i : ℕ} (hi : i ≤ l.count) :
    l.Frozen before (l.prefix before i) := by
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    exact (h.copyEnd fit hi false).copyEnd fit hi true

/-- Every concrete native host-scatter execution preserves every physical
geometry word, for all scanned sparse IDs including holes. -/
theorem cableRectangle_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros HostScatter.program s m es t mt)
    (relative : l.relative = l.cables+3*l.count) {a : ℕ}
    (lo : l.cables ≤ a) (hi : a < l.cables+5*l.count) : readings mt a = readings m a := by
  have exec := HostScatter.program_all_runs pub macros l s m fit hf frame frameFit headerFit run
  rw [exec.2.2.2]
  exact cableRectangle_frozen (prefix_frozen fit (le_refl _)) relative lo hi

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentBoundaryRead
section
/-! # Decoding every actual crossing-wire lane of a supplied cell

The native fragment has an absolute pointer to the same bit whose local
address is the canonical typed supplied ordinal of the evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA.SparseExterior
open private ordinal_val from OAI.Fused.B0357
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n}
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)
    (supplied : ℕ → ℕ) (deliveries : List Row) (data : ℕ → ℕ → Bool)

include rows

/-- Each actual crossing bit occurs in the complete three-pass stream of
its cell, at its evaluator ordinal and at the host's absolute data pointer. -/
theorem spans_boundary_lane (c : Fin C) (u : Boundary N cell c) (j : Fin (N.width u.val.val)) :
    let pos := (suppliedOrdinal N cell c edgeID portID (.inl u) j).val
    ∃ s ∈ spans (stream l mem supplied deliveries) data c.val, ∃ i : Fin s.bits.length,
      s.start+i.val = pos ∧ s.source+i.val = mem (l.cells+2*c.val+1)+pos ∧ s.bits[i.val] = data c.val pos := by
  intro pos
  obtain ⟨side,here⟩ : ∃ side : Bool, endpointCell N cell side u.val = c := by
    rcases u.property with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let q := actualQuad N cell edgeID portID l mem side u.val
  have hq := cablePass_cover rows side u.val (Nat.zero_lt_of_lt j.isLt)
  have member : q ∈ stream l mem supplied deliveries := by
    apply List.mem_append_left
    cases side
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  have atCell : q.cell = c.val := congrArg Fin.val here
  have atBit : q.start+j.val = pos := by
    rw [show q.start = endpointRow N cell edgeID portID side u.val from rfl,
      endpointRow_at N cell edgeID portID c side u.val here]
    exact (ordinal_val N cell edgeID portID c (.inl u) j).symm
  have len : (q.span data).bits.length = q.width := by simp [Quad.span]
  have loc := (stream_located l mem supplied deliveries q member).2
  refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨member,by simp [atCell]⟩,rfl⟩,
    ⟨j.val,j.isLt.trans_eq len.symm⟩,atBit,?_,?_⟩
  · change q.source+j.val = _
    rw [loc,atCell,Nat.add_assoc,atBit]
  · simp [Quad.span,atCell,atBit]

/-- Reading the private expanded bank at a crossing lane yields exactly
the bit supplied to the physical evaluator at that typed address. -/
theorem expand_boundary_lane_read (c : Fin C) (u : Boundary N cell c) (j : Fin (N.width u.val.val))
    (tail : List Bool) :
    let pos := (suppliedOrdinal N cell c edgeID portID (.inl u) j).val
    let ss := spans (stream l mem supplied deliveries) data c.val
    Ordered (supplied c.val) 0 ss → (expand (supplied c.val) tail 0 ss)[pos]? = some (data c.val pos) := by
  intro pos ss order
  obtain ⟨s,hs,i,addr,_,bit⟩ := spans_boundary_lane rows supplied deliveries data c u j
  have read := expand_span_read (supplied c.val) tail order (show s ∈ ss from hs) i
  simpa only [Nat.sub_zero,addr,bit] using read

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentDestinations
section
/-! # Disjoint native host writes from the supplied slabs of the real network

Within a cell, each source or destination uses its own sparse supplied row.
Distinct cells use disjoint physical banks of the public stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube
open private ordinal_val from OAI.Fused.B0357

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n}
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)

include rows in
private theorem owned_geometry {i : ℕ} (hi : i < l.count) {side : Bool} (owned : l.Owned mem i side) :
    ∃ e : N.CrossingEdge cell, (edgeID e.val).val = i ∧ l.width mem i = N.width e.val ∧
      l.dest mem i side = mem (l.cells+2*(endpointCell N cell side e).val+1)+endpointRow N cell edgeID portID side e := by
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have found : cable l mem side i = some q := by simp [cable,owned.1,owned.2.1,q]
  obtain ⟨e,atID,_,eq⟩ := (cable_some_iff rows hi side q).mp found
  exact ⟨e,atID,congrArg Quad.width eq,congrArg Quad.source eq⟩

private theorem earlier_bank (origin stride : ℕ) (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride)
    (s t : Bool) (e f : N.CrossingEdge cell) (lt : endpointCell N cell s e < endpointCell N cell t f) :
    origin+(endpointCell N cell s e).val*stride+endpointRow N cell edgeID portID s e+N.width e.val ≤
      origin+(endpointCell N cell t f).val*stride+endpointRow N cell edgeID portID t f := by
  have fit := (endpointRow_fits N cell edgeID portID s e).trans (room _)
  have cells := Nat.mul_le_mul_right stride (show (endpointCell N cell s e).val+1 ≤ (endpointCell N cell t f).val from lt)
  rw [Nat.add_mul,Nat.one_mul] at cells
  omega

private theorem distinct_rows {s t : Bool} {i k : ℕ} (hi : i < m) (hk : k < m)
    (ne : (i,s) ≠ (k,t)) : (if s then m else 0)+i ≠ (if t then m else 0)+k := by
  intro eq
  cases s <;> cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] at eq
  · exact ne (congrArg (fun z : ℕ => (z,false)) (by omega))
  · omega
  · omega
  · exact ne (congrArg (fun z : ℕ => (z,true)) (by omega))

include rows in
/-- Native writes at any two distinct owned endpoints are disjoint. Both
the within-cell order and the extent of each supplied word are derived
from the true sparse cable rows and the real final network. -/
theorem separate_destinations (origin stride : ℕ)
    (banks : ∀ c : Fin C, mem (l.cells+2*c.val+1) = origin+c.val*stride)
    (room : ∀ c : Fin C, suppliedSize N cell c ≤ stride) : l.SeparateDestinations mem := by
  intro i hi s hs k hk t ht ne
  obtain ⟨e,ei,wi,di⟩ := owned_geometry rows hi hs
  obtain ⟨f,fk,wk,dk⟩ := owned_geometry rows hk ht
  change _+_ ≤ _ ∨ _+_ ≤ _
  rw [wi,wk,di,dk,banks,banks]
  rcases lt_trichotomy (endpointCell N cell s e) (endpointCell N cell t f) with lower | same | upper
  · exact Or.inl (earlier_bank origin stride room s t e f lower)
  · have diff := distinct_rows (rows.count ▸ hi) (rows.count ▸ hk) ne
    rw [← ei,← fk] at diff
    rcases lt_or_gt_of_ne diff with lower | upper
    · have h := endpointRow_le N cell edgeID portID s t e f same lower
      rw [same]
      exact Or.inl (by omega)
    · have h := endpointRow_le N cell edgeID portID t s f e same.symm upper
      rw [same]
      exact Or.inr (by omega)
  · exact Or.inr (earlier_bank origin stride room t s f e upper)

include rows in
/-- The native chooser returns an increasing sparse embedding together with
its pointwise agreement with the physical edge IDs. The destination of every
positive crossing lane in that traversal is the canonical evaluator address. -/
theorem chosen_dest_lane {M K : ℕ} (ord : N.CrossingEdge cell ≃ Fin M) (row : Fin M ↪o Fin K)
    (loc : ∀ e, (row (ord e)).val = (edgeID e.val).val) (c : Fin C) (u : Boundary N cell c)
    (side : Bool) (here : endpointCell N cell side u.val = c) (j : Fin (N.width u.val.val)) :
    l.dest mem (row (ord u.val)).val side+j.val =
      mem (l.cells+2*c.val+1)+(suppliedOrdinal N cell c edgeID portID (.inl u) j).val := by
  let i := (edgeID u.val.val).val
  let q : Quad := ⟨l.cell mem i side,mem (l.relative+2*i+side.toNat),l.dest mem i side,l.width mem i⟩
  have hit := (rows.crossing side u.val).trans (ite_eq_left (Nat.zero_lt_of_lt j.isLt))
  have eq : q = actualQuad N cell edgeID portID l mem side u.val := by
    unfold cable at hit
    split at hit
    · contradiction
    · exact Option.some.inj hit
  have dest := congrArg Quad.source eq
  change l.dest mem i side = mem (l.cells+2*(endpointCell N cell side u.val).val+1)+endpointRow N cell edgeID portID side u.val at dest
  rw [loc]
  change l.dest mem i side+j.val = _
  rw [dest,here,Nat.add_assoc,endpointRow_at N cell edgeID portID c side u.val here]
  exact congrArg (_ + ·) (ordinal_val N cell edgeID portID c (.inl u) j).symm

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedCableRows
section
/-! # Recorded cable rows at the original edge indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments
open Crossing Packing RoutingISA Packing.RoutingOutputs

/-- A return recorded at the equal-sized hardware cable rectangle certifies the same
cable rows at the original sparse edge embedding. -/
theorem CableRows.beforeCableCast {D C ne cables n : ℕ} {P : Type*} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin n) (host : BorderVNP.Cube.HostScatter.Layout)
    (mem : ℕ → ℕ) (he : ne = cables)
    (observed : CableRows N cell (edge.trans (finCongr he).toEmbedding) port host mem) :
    CableRows N cell edge port host mem := by
  cases he
  exact observed

open Lean Meta Elab Term in
/-- Read the actual returned cable-row assertion and undo just its final equality
cast of the sparse edge embedding. -/
elab "originalFundedCableRows%" observedTerm:term:max : term => do
  let proof ← elabTerm observedTerm none
  let some source ← whnfUntil (← inferType proof) ``CableRows
    | throwError "expected the returned cable-row assertion"
  let #[dim,cells,cables,ports,P,enum,bits,network,cell,edgeAt,port,host,mem] := source.getAppArgs
    | throwError "unexpected cable-row operands"
  let some joined ← whnfUntil edgeAt ``Function.Embedding.trans
    | throwError "expected the original sparse edge followed by its finite cast"
  let edge := joined.getAppArgs[joined.getAppNumArgs-2]!
  let cast := joined.getAppArgs.back!
  let some embeds ← whnfUntil cast ``Equiv.toEmbedding
    | throwError "expected the finite index equivalence"
  let some adjusted ← whnfUntil embeds.getAppArgs.back! ``finCongr
    | throwError "expected the original cable count equality"
  let #[num,_,he] := adjusted.getAppArgs | throwError "unexpected finite cast operands"
  return mkAppN (Lean.mkConst ``CableRows.beforeCableCast source.getAppFn.constLevels!)
    #[dim,cells,num,cables,ports,P,enum,bits,network,cell,edge,port,host,mem,he,proof]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
section
/-! # Chronological order of positive public literal and pin pieces

The native directory numbers team, processor, field, and site step in
that order. Within one team every nonempty intersection ends before the
next one starts in the original processor bit string. In the final cell,
the same team's tile ordinals index the actual attached supplied ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical

private theorem pair_lt {n a b a' b' : ℕ} (hb' : b' < n) (h : n*a+b < n*a'+b') :
    a < a' ∨ a = a' ∧ b < b' := by
  have ha : a ≤ a' := by
    by_contra! ha
    have hm := Nat.mul_le_mul_left n (show a'+1 ≤ a from ha)
    rw [Nat.mul_succ] at hm
    omega
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact .inl hlt
  · exact .inr ⟨rfl,by omega⟩

/-- The raw chronological index compares exactly the source team, processor,
field and intersection step. -/
theorem live_index_order (d : Layout) {a a' : Fin d.teams} {p p' : Fin d.processors}
    {f f' : Fin d.fields} {k k' : Fin (d.literal/d.block+2)}
    (h : d.liveIndex a p f k < d.liveIndex a' p' f' k') :
    a < a' ∨ a = a' ∧ (p < p' ∨ p = p' ∧ (f < f' ∨ f = f' ∧ k < k')) := by
  unfold Layout.liveIndex at h
  simp only [Nat.add_assoc] at h
  obtain h₁ | ⟨e₁,hk⟩ := pair_lt k'.isLt (Nat.lt_of_add_lt_add_left h)
  · obtain h₂ | ⟨e₂,hf⟩ := pair_lt f'.isLt h₁
    · obtain ha | ⟨ea,hp⟩ := pair_lt p'.isLt h₂
      · exact .inl ha
      · exact .inr ⟨Fin.ext ea,.inl hp⟩
    · have ep : a = a' ∧ p = p' := by
        have eqv : finProdFinEquiv (a,p) = finProdFinEquiv (a',p') := Fin.ext (by
          change p.val+d.processors*a.val = p'.val+d.processors*a'.val
          omega)
        exact Prod.mk.inj (finProdFinEquiv.injective eqv)
      exact .inr ⟨ep.1,.inr ⟨ep.2,.inl hf⟩⟩
  · have ee : finProdFinEquiv (finProdFinEquiv (a,p),f) = finProdFinEquiv (finProdFinEquiv (a',p'),f') := by
      apply Fin.ext
      change f.val+d.fields*(p.val+d.processors*a.val) = f'.val+d.fields*(p'.val+d.processors*a'.val)
      simpa only [Nat.add_comm] using e₁
    have eqv := Prod.mk.inj (finProdFinEquiv.injective ee)
    have ep := Prod.mk.inj (finProdFinEquiv.injective eqv.1)
    exact .inr ⟨ep.1,.inr ⟨ep.2,.inr ⟨eqv.2,hk⟩⟩⟩

/-- The true source bit interval starts at the physical processor's first or
second live field and is clipped by the corresponding tile boundaries. -/
def fieldStart (r w R link : ℕ) (p : Fin r) (f : Fin 2) := p.val*(2*w+R*link)+f.val*(w+R*link)

/-- A positive clipped slice lies in both the source field and the selected tile. -/
theorem slice_bounds {a w g k : ℕ} (pos : 0 < (slice a w g k).2) :
    a ≤ (slice a w g k).1 ∧ (slice a w g k).1+(slice a w g k).2 ≤ a+w ∧
    (a/g+k)*g ≤ (slice a w g k).1 ∧ (slice a w g k).1+(slice a w g k).2 ≤ (a/g+k+1)*g := by
  dsimp only [slice] at pos ⊢
  rw [Nat.succ_mul]
  omega

/-- Both live fields end by the boundary of their processor row. -/
theorem field_end {r w R link : ℕ} (p : Fin r) (f : Fin 2) :
    fieldStart r w R link p f + w ≤ (p.val+1)*(2*w+R*link) := by
  fin_cases f <;> simp [fieldStart,Nat.succ_mul] <;> omega

/-- The lengths of true LP intersections are nonoverlapping in processor-bit
order for each team, even across adjacent fields or partial tiles. -/
theorem live_slice_order {R r w link V g entries desc : ℕ}
    {a a' : Fin (R+1)} {p p' : Fin r} {f f' : Fin 2} {k k' : Fin (w/g+2)}
    (h : (freeDirectory R r w link V g entries desc).liveIndex a p f k <
      (freeDirectory R r w link V g entries desc).liveIndex a' p' f' k')
    (first : 0 < (slice (fieldStart r w R link p f) w g k).2)
    (second : 0 < (slice (fieldStart r w R link p' f') w g k').2) :
    let x := slice (fieldStart r w R link p f) w g k
    let y := slice (fieldStart r w R link p' f') w g k'
    a < a' ∨ a = a' ∧ x.1+x.2 ≤ y.1 := by
  obtain ha | ⟨ha,hp | ⟨hp,hf | ⟨hf,hk⟩⟩⟩ := live_index_order _ h
  · exact .inl ha
  · refine .inr ⟨ha,?_⟩
    have e := (slice_bounds first).2.1.trans (field_end p f)
    have gap := Nat.mul_le_mul_right (2*w+R*link) (show p.val+1 ≤ p'.val from hp)
    exact e.trans (gap.trans ((Nat.le_add_right ..).trans (slice_bounds second).1))
  · subst p'
    have h0 : f = 0 := Fin.ext (by have := f'.isLt; change f.val < f'.val at hf; omega)
    have h1 : f' = 1 := Fin.ext (by have := f'.isLt; change f.val < f'.val at hf; omega)
    subst f
    subst f'
    have gap : fieldStart r w R link p 0+w ≤ fieldStart r w R link p 1 := by simp [fieldStart]
    exact .inr ⟨ha,(slice_bounds first).2.1.trans (gap.trans (slice_bounds second).1)⟩
  · subst p'
    subst f'
    let start := fieldStart r w R link p f
    have gap : (start/g+k.val+1)*g ≤ (start/g+k'.val)*g := by
      apply Nat.mul_le_mul_right
      change k.val < k'.val at hk
      omega
    exact .inr ⟨ha,(slice_bounds first).2.2.2.trans (gap.trans (slice_bounds second).2.2.1)⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentPlacedOrder
section
/-! # Live-fragment order after placement at the actual final cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical
open private end_le_start from OAI.Fused.B0061x1
open private quotient from OAI.Fused.B0107x0

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)

local notation "dir" => freeDirectory R r w link V g entries desc
local notation "ord" => finProdFinEquiv.toEmbedding

/-- The dense base of an actual free word when viewed inside its receiving cell. -/
noncomputable def portStart (c : Fin C) (a : FreeBlock R V) (atCell : cell (N.attach a) = c) :=
  CellSlabs.start (suppliedRow N cell c edgeID ord) (suppliedWidth N cell c) (.inr ⟨a,atCell⟩)

include placement in
theorem placed_at (c : Fin C) (a : FreeBlock R V) (atCell : cell (N.attach a) = c) :
    lp (a.1.val*V+a.2.val) = (c.val,portStart N cell edgeID c a atCell) := by
  subst c
  exact placement a

/-- Two distinct surviving free words in the same cell have disjoint
ordered intervals in the actual external slab. -/
theorem port_before {c : Fin C} {a b : FreeBlock R V} (ha : cell (N.attach a) = c)
    (hb : cell (N.attach b) = c) (order : (finProdFinEquiv a).val < (finProdFinEquiv b).val) :
    portStart N cell edgeID c a ha+g ≤ portStart N cell edgeID c b hb := by
  let left : Supplied N cell c := .inr ⟨a,ha⟩
  let right : Supplied N cell c := .inr ⟨b,hb⟩
  have ids : suppliedRow N cell c edgeID ord left < suppliedRow N cell c edgeID ord right := by
    change (m+m)+(finProdFinEquiv a).val < (m+m)+(finProdFinEquiv b).val
    omega
  exact end_le_start (suppliedRow N cell c edgeID ord) (suppliedWidth N cell c) ids

include placement in
/-- Relate the actual directory record to the original team's physical tile,
including both the clipped extent and the dense supplied start in its final cell. -/
theorem located_live (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (supplied base : ℕ → ℕ) (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (k : Fin (w/g+2))
    {q : Quad} (h : live supplied base ((dir).liveRow lp u p f k) = some q) :
    let a := fieldStart r w R link p f
    let sl := slice a w g k
    ∃ site : Fin V, site.val = sl.1/g ∧ q.cell = (cell (N.attach (u,site))).val ∧
      q.start = portStart N cell edgeID _ (u,site) rfl + sl.1%g ∧ q.width = sl.2 ∧
      0 < sl.2 ∧ sl.1%g+sl.2 ≤ g := by
  let a := fieldStart r w R link p f
  let sl := slice a w g k
  let j := a/g+k.val
  have code : (dir).liveRow lp u p f k =
      ⟨u,p,f,sl.1-a,(lp (u.val*V+j)).1,(lp (u.val*V+j)).2+(sl.1-j*g),sl.2⟩ := by
    simp [Layout.liveRow,Layout.stride,freeDirectory,fieldStart,sl,j,a]
  rw [code] at h
  unfold live at h
  split at h
  next yes =>
    have pos : 0 < sl.2 := yes.2
    have hh := slice_bounds (a := a) (k := k.val) pos
    have left : j*g ≤ sl.1 := hh.2.2.1
    have right : sl.1+sl.2 ≤ j*g+g := by simpa [j,Nat.succ_mul] using hh.2.2.2
    have block : sl.1/g = j := quotient hg left (by omega)
    have index : j < V := by
      have e := (slice_bounds (a := a) (k := k.val) pos).2.1.trans (field_end p f)
      have cap := (Nat.mul_le_mul_right (2*w+R*link) p.isLt).trans room
      have last : sl.1+sl.2 ≤ V*g := e.trans cap
      have : j*g < V*g := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    let site : Fin V := ⟨j,index⟩
    have address := placement (u,site)
    have x : sl.1-j*g = sl.1%g := by
      have hx := Nat.mod_add_div sl.1 g
      rw [block,Nat.mul_comm g j] at hx
      omega
    have spanRoom : sl.1%g+sl.2 ≤ g := by
      have hx := Nat.mod_add_div sl.1 g
      rw [block,Nat.mul_comm g j] at hx
      omega
    obtain rfl := Option.some.inj h
    exact ⟨site,block.symm,congrArg Prod.fst address,by rw [congrArg Prod.snd address,x]; rfl,
      rfl,pos,spanRoom⟩
  next no => simp at h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentChronology
section
/-! # The stable live-delivery subsequence in each final supplied slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (pp lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (supplied base : ℕ → ℕ) (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
local notation "dir" => freeDirectory R r w link V g entries desc

private theorem start_transport {a : FreeBlock R V} {c c' : Fin C} (h : c=c')
    (h₁ : cell (N.attach a) = c) (h₂ : cell (N.attach a) = c') :
    portStart N cell edgeID c a h₁ = portStart N cell edgeID c' a h₂ := by subst c'; rfl

private theorem separate_ports {a b : FreeBlock R V} (hc : cell (N.attach a) = cell (N.attach b))
    (ho : (finProdFinEquiv a).val < (finProdFinEquiv b).val) :
    portStart N cell edgeID _ a rfl+g ≤ portStart N cell edgeID _ b rfl :=
  (start_transport N cell edgeID hc rfl hc ▸ port_before N cell edgeID hc rfl ho)

private theorem tile_ordinal_before {a a' : Fin (R+1)} {i i' : Fin V} (h : a < a' ∨ a = a' ∧ i < i') :
    (finProdFinEquiv (a,i)).val < (finProdFinEquiv (a',i')).val := by
  change i.val+V*a.val < i'.val+V*a'.val
  rcases h with h | ⟨rfl,hi⟩
  · have hb := Nat.mul_le_mul_left V (show a.val+1 ≤ a'.val from h)
    rw [Nat.mul_succ] at hb
    have := i.isLt
    omega
  · exact Nat.add_lt_add_right hi _

include placement privateAfter hg room in
/-- A positive later live candidate in the same cell begins only after
the entire preceding interval, in the physical ordering of the directory. -/
theorem candidate_ordered {i j : Fin (dir).candidates} {x y : Quad}
    (lt : i < j) (hx : live supplied base ((dir).row pp lp i) = some x)
    (hy : live supplied base ((dir).row pp lp j) = some y) (same : x.cell = y.cell) :
    x.start+x.width ≤ y.start := by
  obtain ⟨a,p,f,k,xi,xr⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter i hx
  obtain ⟨a',p',f',k',yi,yr⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter j hy
  rw [xr] at hx
  rw [yr] at hy
  obtain ⟨t,tx,cx,sx,wx,px,cap⟩ := located_live N cell edgeID lp placement hg room supplied base a p f k hx
  obtain ⟨u,ty,cy,sy,_,py,_⟩ := located_live N cell edgeID lp placement hg room supplied base a' p' f' k' hy
  let l := slice (fieldStart r w R link p f) w g k
  let l' := slice (fieldStart r w R link p' f') w g k'
  change t.val = l.1/g at tx
  change u.val = l'.1/g at ty
  change x.start = portStart N cell edgeID _ (a,t) rfl + l.1%g at sx
  change y.start = portStart N cell edgeID _ (a',u) rfl + l'.1%g at sy
  change x.width = l.2 at wx
  change l.1%g+l.2 ≤ g at cap
  have hc : cell (N.attach (a,t)) = cell (N.attach (a',u)) := Fin.ext (cx.symm.trans (same.trans cy))
  have idx := (show (dir).liveIndex a p f k < (dir).liveIndex a' p' f' k' from xi ▸ yi ▸ lt)
  have before := live_slice_order idx px py
  change a < a' ∨ a = a' ∧ l.1+l.2 ≤ l'.1 at before
  rw [sx,wx,sy]
  have apart (h : a < a' ∨ a = a' ∧ t < u) :
      portStart N cell edgeID _ (a,t) rfl+l.1%g+l.2 ≤ portStart N cell edgeID _ (a',u) rfl+l'.1%g := by
    have ord := separate_ports N cell edgeID hc (tile_ordinal_before h)
    omega
  rcases before with h | ⟨rfl,h⟩
  · exact apart (.inl h)
  · have du : t.val ≤ u.val := tx.trans_le ((Nat.div_le_div_right (show l.1 ≤ l'.1 by omega)).trans_eq ty.symm)
    rcases lt_or_eq_of_le du with du | du
    · exact apart (.inr ⟨rfl,du⟩)
    · obtain rfl := Fin.ext du
      have d₁ := Nat.mod_add_div l.1 g
      have d₂ := Nat.mod_add_div l'.1 g
      rw [← tx] at d₁
      rw [← ty] at d₂
      omega

include placement privateAfter hg room in
/-- The actual compact seven-word table retains this order after the private
slots and empty rows have been discarded. -/
theorem livePass_ordered (c : ℕ) : (liveQuads (dir) pp lp supplied base).Pairwise
    (fun x y => x.cell = c → y.cell = c → x.start+x.width ≤ y.start) := by
  unfold liveQuads
  rw [Layout.directory_eq_populated,List.filterMap_map]
  apply List.pairwise_filterMap.mpr
  have increasing : ((dir).populated pp lp).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  apply List.Pairwise.imp_of_mem _ increasing
  intro i j hi hj hlt x hx y hy cx cy
  have bi := List.mem_range.mp (List.mem_filter.mp hi).1
  have bj := List.mem_range.mp (List.mem_filter.mp hj).1
  exact candidate_ordered N cell edgeID pp lp placement supplied base privateAfter hg room
    (i := ⟨i,bi⟩) (j := ⟨j,bj⟩) hlt hx hy (cx.trans cy.symm)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentOrder
section
/-! # The complete physical interval stream in dense cell-argument order

After stable bucketing each selected cell contains exactly the source
crossings, destination crossings, and positive literal or pin pieces of
its own supplied bank, ordered at their genuine dense offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory BorderVNP.Cube RoutingISA.SparseExterior
open scoped Classical

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (pp lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (wires : CableRows N cell edgeID finProdFinEquiv.toEmbedding l mem)
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "base" => fun c => mem (l.cells+2*c+1)
local notation "loads" => Layout.directory (freeDirectory R r w link V g entries desc) pp lp

include placement privateAfter hg room in
private theorem live_placed {q : Quad} (hq : q ∈ liveQuads (dir) pp lp supplied base) :
    ∃ a : FreeBlock R V, let dst := lp (a.1.val*V+a.2.val)
      q.cell = (cell (N.attach a)).val ∧ dst.2 ≤ q.start ∧ q.start+q.width ≤ dst.2+g := by
  obtain ⟨row,hr,hq'⟩ := List.mem_filterMap.mp hq
  obtain ⟨i,hi,hrow,_⟩ := ((dir).mem_directory_iff pp lp row).mp hr
  rw [← hrow] at hq'
  obtain ⟨u,p,f,k,_,rfl'⟩ := retained_live_candidate (dir) pp lp supplied base privateAfter ⟨i,hi⟩ hq'
  rw [rfl'] at hq'
  obtain ⟨site,_,hc,hs,hw,_,hfit⟩ := located_live N cell edgeID lp placement hg room supplied base u p f k hq'
  refine ⟨(u,site),hc,?_,?_⟩
  · rw [placement (u,site),hs]; exact Nat.le_add_right ..
  · rw [placement (u,site),hs,hw]
    change portStart N cell edgeID _ (u,site) rfl+_+_ ≤ portStart N cell edgeID _ (u,site) rfl+g
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hfit _

include placement privateAfter hg room wires in
private theorem end_before_live (side : Bool) {a b : Quad}
    (ha : a ∈ (List.range l.count).filterMap (cable l mem side))
    (hb : b ∈ liveQuads (dir) pp lp supplied base) (same : a.cell=b.cell) : a.start+a.width ≤ b.start := by
  obtain ⟨i,hi,hq⟩ := List.mem_filterMap.mp ha
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff wires (List.mem_range.mp hi) side a).mp hq
  obtain ⟨p,hc,hs,_⟩ := live_placed N cell edgeID pp lp placement supplied privateAfter hg room hb
  exact (endpoint_before_free N cell edgeID finProdFinEquiv.toEmbedding placement side e p
    (Fin.ext (same.trans hc))).trans hs

include placement privateAfter hg room wires in
/-- The emitted quadruples in a cell's stable bucket are in the native dense
slab order. Every true cable interval ends before any following live data. -/
theorem stream_ordered (c : ℕ) : (stream l mem supplied loads).Pairwise
    (fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start) := by
  unfold stream
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨cablePass_ordered wires false c,cablePass_ordered wires true c,?_⟩,
    livePass_ordered N cell edgeID pp lp placement supplied base privateAfter hg room c,?_⟩
  · exact fun a ha b hb ac bc => source_dest_ordered wires c ha hb ac bc
  · intro a ha b hb ac bc
    rcases List.mem_append.mp ha with ha | ha
    · exact end_before_live N cell edgeID pp lp placement supplied privateAfter hg room wires false ha hb (ac.trans bc.symm)
    · exact end_before_live N cell edgeID pp lp placement supplied privateAfter hg room wires true ha hb (ac.trans bc.symm)

include placement counts privateAfter hg room wires in
/-- The exact argument of the sparse encoder is ordered and lies within its
real cell's supplied width. In particular an empty cell requires no record. -/
theorem physical_spans_ordered (data : ℕ → ℕ → Bool) (c : Fin C) :
    Ordered (suppliedSize N cell c) 0 (spans (stream l mem supplied loads) data c.val) := by
  apply spans_ordered _ (stream_ordered N cell edgeID pp lp placement supplied privateAfter hg room wires c.val)
  intro q hq hcell
  have endpoint (side : Bool) (hq : q ∈ (List.range l.count).filterMap (cable l mem side)) :
      q.start+q.width ≤ suppliedSize N cell c := by
    obtain ⟨i,hi,hr⟩ := List.mem_filterMap.mp hq
    obtain ⟨e,_,_,he⟩ := (cable_some_iff wires (List.mem_range.mp hi) side q).mp hr
    have atCell : endpointCell N cell side e = c := Fin.ext ((congrArg Quad.cell he).symm.trans hcell)
    rw [he,← atCell]
    exact endpointRow_fits N cell edgeID finProdFinEquiv.toEmbedding side e
  rcases List.mem_append.mp hq with ends | datum
  · rcases List.mem_append.mp ends with h | h
    · exact endpoint false h
    · exact endpoint true h
  · obtain ⟨a,hc,_,hs⟩ := live_placed N cell edgeID pp lp placement supplied privateAfter hg room datum
    have cap := live_base_fits N cell edgeID finProdFinEquiv.toEmbedding placement supplied counts a
    have placed := placement a
    have placeCell : (lp (a.1.val*V+a.2.val)).1 = c.val := (congrArg Prod.fst placed).trans (hc.symm.trans hcell)
    dsimp only at cap
    rw [placeCell,counts] at cap
    exact hs.trans cap

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end
