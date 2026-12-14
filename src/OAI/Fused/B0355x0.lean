-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0327x2
import OAI.Fused.B0341
import OAI.Fused.B0312
import OAI.Fused.B0293x0
import OAI.Fused.B0340x0
import OAI.Fused.B0287x1
import OAI.Fused.B0331
import OAI.Fused.B0290
import OAI.Fused.B0330x1b
import OAI.Computability.BorderVNP.DiagonalTallyCellReports
import OAI.Fused.B0287x2

-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeArena
section
/-! # Numeric room and source preservation for real compressed cell windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The length-only fragment allocation makes every sorted descriptor, live
bit, report and output cursor fit. The compact cell extent can be bounded
using the binary gap encoding independently of the global number of cells. -/
theorem room_from_arena {w : ℕ} (a : FragmentArena.Layout) (c first tb outLen : ℕ)
    (ss : List Span) (tail : List Bool) (cell : c<a.cells) (rows : first+ss.length≤a.capacity)
    (sources : ∀ r ∈ ss, r.source+r.bits.length≤a.start) (reports : tb+tail.length≤a.start)
    (extent : outLen≤a.stride) (fits : a.limit≤2^w) :
    Room w (a.triples+3*first) tb (a.external+c*a.stride) outLen ss tail := by
  have prod := Nat.mul_le_mul_right a.stride (Nat.succ_le_of_lt cell)
  rw [Nat.succ_mul] at prod
  have scale := Nat.mul_le_mul_left 3 rows
  rw [Nat.mul_add] at scale
  have endTable : a.triples+3*first+3*ss.length≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have low : a.start≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have endDst : a.external+c*a.stride+outLen<a.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have output := endDst.trans_le fits
  refine ⟨by omega,fun r hr => ?_,by omega,output,Or.inl (by omega),fun r hr => Or.inl ?_,Or.inl (by omega)⟩
  · have := sources r hr; omega
  · have := sources r hr; omega

/-- Every live and report bit preceding the bucket's three writable arrays
survives the full native count, prefix and scatter program. -/
theorem stored_from_initial {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, ∀ j : Fin r.bits.length, before.mem (r.source+j.val)=r.bits[j].toNat)
    (tb : ℕ) (tail : List Bool) (report : ∀ i : Fin tail.length, before.mem (tb+i.val)=tail[i].toNat)
    (bankEnd : ℕ) (banks : ∀ r ∈ spans qs data c.val, r.source+r.bits.length≤bankEnd) (reportEnd : tb+tail.length≤bankEnd)
    (separation : bankEnd≤l.pairs ∧ bankEnd≤l.triples ∧ bankEnd≤l.cursors) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail := by
  have keep (j : ℕ) (hj : j<bankEnd) : (m j).val=before.mem j :=
    result.other j (Or.inl (hj.trans_le separation.1)) (Or.inl (hj.trans_le separation.2.1))
      (Or.inl (hj.trans_le separation.2.2))
  apply stored_from_bucket q data c qs enumeration owner result _ tb tail
  · intro i hi
    rw [keep _ (by omega)]
    exact report ⟨i,hi⟩
  · intro r hr i hi
    have := banks r hr
    rw [keep _ (by omega)]
    exact reads r hr ⟨i,hi⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFragmentControlRoom
section
/-! # Machine word bounds for the fragment writer's control table -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.FragmentArena

/-- Each fragment control fits the machine word when the complete allocation
does. A positive cell count provides a reserved window of at least one stride. -/
theorem Layout.controls_fit (l : Layout) {w : ℕ} (old : ℕ → ℕ) (room : l.limit < 2^w)
    (cells : 0 < l.cells) (oldFit : ∀ j < 37, old j < 2^w) (j : ℕ) (hj : j < 37) :
    l.controls old j < 2^w := by
  have stride := Nat.le_mul_of_pos_left l.stride cells
  simp only [limit, counts, external, cursors, triples, pairs, quads] at room
  unfold controls
  split <;> first
    | exact oldFit j hj
    | omega
    | simp only [counts, external, cursors, triples, pairs, quads]
      omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalProducerRows
section
/-! # Both supplemental input tables name the same actual owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM TypedTaskBuilder CellSparse
open private supplemented_length from OAI.Fused.B0340x0

variable {Site : Type} {w : ℕ} (l : CellControlRows.Layout)

/-- Four physical control scalars at the global cell number, together with the
address of the last four descriptor triples read from the sorted section markers. -/
def cellLayout (mem : ℕ → ℕ) (c : ℕ) : Supplement.Layout :=
  ⟨l.sorted+mem (l.sorted+l.padded+(l.stops+c))-12,l.supplemental+l.stride*c,
    l.counters+2*c,l.merged+c,l.reportWords⟩

/-- Select the cell in true compact owner order and use the physical sorted geometry,
external bit pointer, scratch and burst bases of the actual seven-word producer. -/
noncomputable def produced (mem : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List Record) (j : ℕ) : Owned Site :=
  let c := globalCell l.toLayout mem j
  ⟨l.atCell mem p c,cellLayout l mem c,geom c,extra c,l.call c⟩

private theorem before_eq (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (k : ℕ) (hk : k ≤ l.cells) : l.before next k = l.before orig k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TypedTaskBuilder.Layout.before,TypedTaskBuilder.Layout.before,ih (by omega),owners k (by omega)]

/-- Native owner compaction at two different stages returns the same original cell
when the two stages read the same ownership words. -/
theorem same_global (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    {j : ℕ} (hj : j < l.before next l.cells) :
    globalCell l.toLayout next j = globalCell l.toLayout orig j := by
  let c := globalCell l.toLayout next j
  obtain ⟨hc,ho,rank⟩ := global_spec l.toLayout next hj
  have own : l.owner orig c=l.team := (owners c hc).symm.trans ho
  have idx : l.before orig c=j := (before_eq l orig next owners c hc.le).symm.trans rank
  exact (idx ▸ global_at l.toLayout orig hc own).symm

set_option maxRecDepth 3000 in
/-- The real compact control table and later seven-word task producer supply both
initial rows of the supplemental scanner. Only the intervening sidecar's preservation
of physical owner/control cells and numeric separation of the task-writer destinations
are needed. The placement's reserved descriptor prefix ends at the computed tail. -/
theorem producer_rows (orig next : ℕ → ℕ) (m : Memory w) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (controlFit : l.Room w) (taskFit : l.toLayout.Room next w)
    (physical : readings m = l.toLayout.published next)
    (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (held : ∀ j < l.before orig l.cells, ∀ k < 4, next (l.four+4*j+k) = l.published orig (l.four+4*j+k))
    (apart : ∀ j < l.before next l.cells, ∀ k < 4, ¬ l.outputAt (l.four+4*j+k))
    {j : ℕ} (hj : j < l.before next l.cells) :
    let c := globalCell l.toLayout next j
    let o := produced l next p geom extra j
    next (l.sorted+l.padded+c) < next (l.sorted+l.padded+(l.stops+c)) →
    next (l.sorted+l.padded+(l.stops+c))-next (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    next (l.offsets+2*l.cables+c)+next (l.tails+c) = (p c).external.length →
    o.typed.Stored m l.tasks j ∧
      WordsAt (readings m) (l.four+4*j) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length = o.layout.tail := by
  intro c o order span wires
  have row := augmented_stored l.toLayout next p (cellLayout l next) geom extra taskFit m physical hj order span wires
  have oldRank := hj.trans_eq (before_eq l orig next owners l.cells le_rfl)
  have ctrl := (CellControlRows.published_rows l orig controlFit oldRank).2
  have same := same_global l orig next owners hj
  rw [←same] at ctrl
  refine ⟨row,?_,?_⟩
  · change WordsAt (readings m) (l.four+4*j) (l.rowFour c)
    intro k
    have lt : k.val < 4 := k.isLt
    let a := l.four+4*j+k.val
    have clear := apart j hj k.val lt
    have frame : a ≠ l.frame+90 := fun eq => clear (.inr (.inr eq))
    rw [physical,TypedTaskBuilder.Layout.published,Function.update_of_ne frame,
      l.toLayout.image_outside next l.cells le_rfl a clear,held j oldRank k.val lt]
    exact ctrl k
  · let q := l.atCell next p c
    have chunks := supplemented_length q (cellLayout l next c) (geom c) (extra c)
    change (prefixChunks q++tailChunks (cellLayout l next c) q (geom c) (extra c)).length = (p c).parts.length+3 at chunks
    rw [List.length_append,show (tailChunks (cellLayout l next c) q (geom c) (extra c)).length = 4 from rfl] at chunks
    rw [CellPacket.descriptors_length]
    change l.sorted+next (l.sorted+l.padded+c)+1+3*(prefixChunks q).length = l.sorted+next (l.sorted+l.padded+(l.stops+c))-12
    omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryGateBudget
section
/-! # Gate charges of both public sparse word and descriptor sorts

The complete assembler has near-linear cost in the number of live public words,
chunk slots and site records, up to the logarithmic word and sorting widths.
The bounds do not depend on private body lengths, multiplicities or field values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort Packing.Word
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

namespace LiveWords

open private counts scalar prepare emit ownerBit atomBit from OAI.Fused.B0340x0

/-- Gate overhead of one batched histogram, including its padding and return sort. -/
def histogramBudget (s C k w : ℕ) :=
  let b := Nat.clog 2 (s+C)
  2^b * ((k+1+w) + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

private theorem counts_size {E : Type*} [Fintype E] {s C k w : ℕ} (n : Fin s → ℕ) :
    (counts s C k w E n).size ≤ histogramBudget s C k w := by
  have h := queries_size (layout (Fin s) (Fin C)) (fun j i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [counts,histogramBudget,Fintype.card_fin,mul_one] using h

/-- The upstream geometry gates run once, both weighted cell counts use sparse
histograms, and all public word and owner pins are emitted with one gate per bit. -/
theorem frame_size {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}
    (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    (frame up boxes rows data chunk).size ≤ up.size + 2*histogramBudget s C k w +
      N*(k+w) + M*k + Fintype.card E*w + 1 := by
  have hb := counts_size (E := E) (C := C) (k := k) (w := w) boxes
  have hr := counts_size (E := E) (C := C) (k := k) (w := w) rows
  have h (i : Schema.Pins N M k w E) : (emit data chunk i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases h : (data i).1 <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : (data i).2 <;> simp [emit,atomBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : chunk i <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have st := Frame.step_size_le (prepare boxes rows C k w E) (emit data chunk) 1 h
  simp only [prepare,Frame.withInput_size,Crossing.parallelFrame_size,Schema.Pins,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one] at st
  simp only [frame,Frame.subst_size]
  exact (Nat.add_le_add_left st _).trans (by omega)

end LiveWords

namespace Schema

open private field keyPin valuePin from OAI.Fused.B0340x0

/-- Inserting real markers and padding, expanding owner keys over triples and
retaining the operand bank all cost one gate per emitted input bit. -/
theorem source_size {σ E : Type*} [Fintype σ] [Fintype E] {N M k w : ℕ} (C p d : ℕ)
    (upstream : Frame σ (Pins N M k w E)) :
    (source C p d upstream).size ≤ upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w+1 := by
  have h (i : Columns p d k w E) : (field C N M p d k w E i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases he : Markers.row C N i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C N i.val <;> simp [field,valuePin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C (coords M).length i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have h := Frame.step_size_le upstream (field C N M p d k w E) 1 h
  simp only [Columns,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one] at h
  exact h.trans_eq (by omega)

/-- The inclusive span uses a subtraction and an addition. Other descriptor
fields use fewer expression nodes, even for a private box. -/
theorem expression_nodes_le {C N M p : ℕ} {E : Type*} (d : ℕ) (fit : C+N+C ≤ 2^p)
    (dest H : ℕ) (ref : Fin M → Reference N E) (i : Fin (2^d)) :
    (expression C d fit dest H ref i).nodes ≤ 5 := by
  unfold expression
  cases Markers.row C (coords M).length i.val with
  | data z =>
    let r := (coords M)[z.val]
    change ((ref r.1).fields fit dest H r.2).nodes ≤ 5
    rcases r with ⟨t,j⟩
    cases he : ref t <;> fin_cases j <;> norm_num [Reference.fields,publicDescriptor,privateDescriptor,
      addressExpr,extentExpr,WidthExpr.nodes]
  | _ => exact (by decide : 1 ≤ 5)

/-- Full sorter and three-word descriptor arithmetic after the sparse live word
pins. Both Batcher circuits retain the same upstream frame by fanout. -/
theorem joint_budget {σ E : Type*} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}
    (upstream : Frame σ (Pins N M k w E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (ref : Fin M → Reference N E) :
    (joint (source C p d upstream) (expression C d fit dest H ref)).size ≤
      upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2) := by
  have h := joint_size (source C p d upstream) (expression C d fit dest H ref)
  have hs := source_size C p d upstream
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun i _ => expression_nodes_le d fit dest H ref i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  change (∑ i, (expression C d fit dest H ref i).nodes) ≤ 2^d*5 at hn
  rw [Nat.mul_comm (2^d) 5] at hn
  exact h.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn))

end Schema
end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveTemplate
section
/-! # Fixed source pins for all actual public site-word records

One slot per row-code word is selected from the shared record emitter. Its local
count prefix is omitted. Cell headers use the genuine dynamic box and row counts,
and the report vectors retain their fixed list lengths and actual numeric addresses.
Private box bodies contribute no source word and no geometry gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet Packing.BankPacket Packing.Word

variable {E I Orig : Type} {s C : ℕ}
variable {α β γ δ η : Type*}

/-- The static types of the cell's public operand fields. -/
structure Template (E I Orig : Type) (s C : ℕ) where
  /-- Box tags and fixed one-copy crossing metadata, in per-site order. -/
  boxes : Fin s → List (Source.Box Orig)
  /-- Each typed per-site record has a fixed number of scalar arithmetic operands. -/
  format : Fin s → List (RecordCode I)
  /-- Source operand containing this cell's number of private assignment bits. -/
  privateWires : Fin C → E
  /-- Fixed list shapes of the reported gadget subtotals and their address operands. -/
  reports : Fin C → List (List E)

/-- Output word of the shared sparse site-record emitter. -/
abbrev Template.RowPin (T : Template E I Orig s C) := Σ i : Fin s, Fin (tape (T.format i)).length

/-- Numeric fields in the public word table after adjoining the shared row outputs. -/
abbrev Template.Fields (T : Template E I Orig s C) := E ⊕ T.RowPin

/-- The typed sparse directory on the branch determined by the input operand values. -/
def Template.directory (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) : SiteWords.Directory (Fin s) Orig C where
  sites := List.finRange s
  owner := owner
  boxes := T.boxes
  rows i := (T.format i).map (RecordCode.read (fields i))
  privateWires c := args (T.privateWires c)
  reports c := (T.reports c).map (List.map args)

/-- Interpretation of both kinds of upstream word pin. -/
def Template.arguments (T : Template E I Orig s C) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.Fields → ℕ :=
  Sum.elim args fun z => ((tape (T.format z.1))[z.2.val]).eval (fields z.1)

private def reportAtoms (T : Template E I Orig s C) (c : Fin C) : List (Atom T.Fields C) :=
  .literal (T.reports c).length :: (T.reports c).flatMap (fun v =>
    .literal v.length :: v.map (fun e => .field (.inl e)))

private def rowAtoms (T : Template E I Orig s C) (i : Fin s) : List (Atom T.Fields C) :=
  ((List.finRange (tape (T.format i)).length).drop 1).map (fun j => .field (.inr ⟨i,j⟩))

private def group (xs : List α) (owner : α → β) (values : α → List γ) : List (β × γ) :=
  xs.flatMap fun i => (values i).map (Prod.mk (owner i))

/-- Fixed array of geometry pins before adding the cell markers. Input-dependent
labels and operands change values but never change the array length or order. -/
def Template.atoms (T : Template E I Orig s C) : List (Owner s C × Atom T.Fields C) :=
  group (List.finRange C) Sum.inr (fun c => [.field (.inl (T.privateWires c)),.boxes c]) ++
  group (List.finRange s) Sum.inl (fun i => (SiteWords.boxWords (T.boxes i)).map Atom.literal) ++
  group (List.finRange C) Sum.inr (fun c => [.rows c]) ++
  group (List.finRange s) Sum.inl (rowAtoms T) ++ group (List.finRange C) Sum.inr (reportAtoms T)

private theorem group_values (xs : List α) (owner : α → β) (values : α → List γ)
    (f : β → δ) (g : γ → η) : (group xs owner values).map (Prod.map f g) =
      group xs (f ∘ owner) (fun i => (values i).map g) := by
  simp [group,List.map_flatMap,List.map_map,Function.comp_def]

/-- The batched site histogram is the length of the actual stable cell list. -/
theorem merged_length {A : Type*} (owner : Fin s → Fin C) (boxes : Fin s → List A) (c : Fin C) :
    total owner (fun i => (boxes i).length) c = ((SiteWords.owned c owner (List.finRange s)).flatMap boxes).length := by
  have h := Packing.BankBoxOrdinal.table_length (fun i => (owner i).val) boxes c.val
  rw [Packing.BankBoxOrdinal.table_eq_filtered] at h
  simpa only [total,SiteWords.owned,Fin.val_inj] using h.symm

/-- Evaluating every fixed public source word gives the exact typed global sparse
stream, including the dynamic merged list counts. -/
theorem Template.atoms_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let eval := Atom.eval owner (fun i => (T.boxes i).length) (fun i => (T.format i).length)
      (T.arguments args fields)
    T.atoms.map (Prod.map (Sum.elim owner id) eval) = (T.directory owner args fields).words := by
  intro eval
  let D := T.directory owner args fields
  have hboxes (c) : total owner (fun i => (T.boxes i).length) c = (D.cellBoxes c).length :=
    merged_length owner T.boxes c
  have hrows (c) : total owner (fun i => (T.format i).length) c = (D.cellRecords c).length := by
    simpa [D,Template.directory,SiteWords.Directory.cellRecords] using
      merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
  have hr (i : Fin s) : (rowAtoms T i).map eval = (D.rows i).flatMap Packet.record := by
    let xs := tape (T.format i)
    have idx : (List.finRange xs.length).map (fun j => xs[j.val].eval (fields i)) = xs.map (WidthExpr.eval (fields i)) := by
      simpa only [List.map_map,List.get_eq_getElem,Function.comp_def] using
        congrArg (List.map (WidthExpr.eval (fields i))) (List.map_get_finRange xs)
    have tail := congrArg (List.drop 1) ((idx.trans (tape_eval (fields i) (T.format i))))
    simpa only [rowAtoms,List.map_map,List.map_drop,Function.comp_def,eval,Atom.eval,arguments,Sum.elim_inr,
      Packet.fieldList,List.drop_succ_cons,List.drop_zero,D,Template.directory,xs] using tail
  have ht (c : Fin C) : (reportAtoms T c).map eval = Packet.fieldList Packet.vector (D.reports c) := by
    simp [reportAtoms,eval,Atom.eval,arguments,D,Template.directory,Packet.fieldList,Packet.vector,
      List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  have head (c : Fin C) : ([.field (.inl (T.privateWires c)),.boxes c] : List (Atom T.Fields C)).map eval =
      [D.privateWires c,(D.cellBoxes c).length] := by simp [eval,Atom.eval,arguments,D,directory,hboxes c]
  have count (c : Fin C) : ([.rows c] : List (Atom T.Fields C)).map eval = [(D.cellRecords c).length] := by
    simp only [List.map_cons,List.map_nil,eval,Atom.eval,hrows]
  have box (i : Fin s) : ((SiteWords.boxWords (T.boxes i)).map Atom.literal).map eval =
      SiteWords.boxWords (T.boxes i) := by simp [eval,List.map_map,Function.comp_def,Atom.eval]
  change _ = D.words
  simp only [atoms,List.map_append,group_values,head,box,count,hr,ht]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveFrame
section
/-! # The record and scalar pin frame for the native sparse packet initializer

The public row tape is generated from its shared arithmetic record-code frame.
A second shared stage computes the two owner histograms. The circuit and its
output pin numbering are fixed before the owner and operand values are supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open VPVNP.VerifierNetwork Packing.BankPacket Packing.Word ParseBatchSort
open CellSparse CellSparse.Packet

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w M : ℕ}

/-- Input frame containing the actual site labels, local scalar operands, validation
bit, and the geometry fields used by each typed site record emitter. -/
abbrev Base (s k w : ℕ) (E I : Type) := Input s k w E ⊕ (Fin s × I × Fin w)

private def rowSelect (T : Template E I Orig s C) :
    Input s k w T.Fields → Base s k w E I ⊕ (T.RowPin × Fin w)
  | .inl a => .inl (.inl (.inl a))
  | .inr (.inl (.inl e,j)) => .inl (.inl (.inr (.inl (e,j))))
  | .inr (.inl (.inr z,j)) => .inr (z,j)
  | .inr (.inr u) => .inl (.inl (.inr (.inr u)))

/-- Generate all tagged record words in parallel, including their physical base and
stride operands. All owner pins, scalar fields and the validity wire survive. -/
theorem Template.emitRows (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    ∃ f : Frame σ (Input s k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) ∧
      ∀ x, let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i j, f.eval x (.inl (i,j)) = g (.inl (.inl (i,j)))) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inl (e,j)))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr ())) = g (.inl (.inr (.inr ()))) := by
  classical
  let selector := Frame.initial (Sum.inr : Fin s × I × Fin w → Base s k w E I)
  obtain ⟨words,size,eval⟩ := exists_tapeFrame T.format w selector
  let f := (words.withInput.select (rowSelect T)).subst up
  refine ⟨f,?_,?_⟩
  · simpa [f,selector,Frame.subst_size,Nat.add_assoc] using Nat.add_le_add_left size up.size
  · intro x g args fields fit
    refine ⟨fun i j => ?_,fun e => ?_,?_⟩
    · simp [f,g,rowSelect]
    · cases e with
      | inl e => simp [f,g,args,rowSelect,Template.arguments]
      | inr z =>
        have hfields : (fun i => value (fun j => selector.eval g (z.1,i,j))) = fields z.1 := by
          funext i; simp [selector,fields]
        have he := eval g z (hfields.symm ▸ fit z)
        rw [hfields,←tape_eval] at he
        simpa [f,g,rowSelect,Template.arguments,List.getElem?_eq_getElem z.2.isLt] using he
    · simp [f,g,rowSelect]

/-- One fixed live geometry frame for every runtime site assignment and fitted set
of operands. It exposes the genuine public stream, chunk owner keys, all site slot
operands and the original profile validity result. -/
theorem Template.exists_liveFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (chunk : Fin M → Owner s C) :
    ∃ f : Frame σ (Schema.Pins T.atoms.length M k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
        2*histogramBudget s C k w + T.atoms.length*(k+w) + M*k + Fintype.card T.Fields*w + 1 ∧
      ∀ x (owner : Fin s → Fin C), let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        let D := T.directory owner args fields
        (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
        (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
        (∀ i : Fin T.atoms.length, (D.words[i.val]?).map (fun t => (t.1.val,t.2)) =
          some (value (fun j => f.eval x (.inl (i,.inl j))),value (fun j => f.eval x (.inl (i,.inr j))))) ∧
        (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inr (.inl (e,j))))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr (.inr ()))) = g (.inl (.inr (.inr ()))) := by
  classical
  obtain ⟨pre,ps,rows⟩ := T.emitRows up
  let boxes := fun i => (T.boxes i).length
  let num := fun i => (T.format i).length
  let data := fun i : Fin T.atoms.length => T.atoms[i.val]
  let f := frame pre boxes num data chunk
  refine ⟨f,?_,?_⟩
  · have h := frame_size pre boxes num data chunk
    dsimp only [f]
    omega
  intro x owner g args fields D keys small bf rf fit lit
  obtain ⟨prKeys,prArgs,valid⟩ := rows x fit
  have key (i) : value (fun j => pre.eval x (.inl (i,j))) = (owner i).val :=
    (congrArg value (funext (prKeys i))).trans (keys i)
  have boxesFit (c) : total owner boxes c < 2^w := by
    rw [show total owner boxes c = (D.cellBoxes c).length from merged_length ..]; exact bf c
  have rowsFit (c) : total owner num c < 2^w := by
    have eqn := merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
    simp only [List.length_map] at eqn
    exact eqn.trans_lt (rf c)
  obtain ⟨hk,hw,hr,kept⟩ := frame_values pre boxes num data chunk x owner key small boxesFit rowsFit lit
  have stream := T.atoms_eval owner args fields
  have args' : (fun e => value (fun j => pre.eval x (.inr (.inl (e,j))))) = T.arguments args fields := funext prArgs
  refine ⟨fun i => ?_,hr,fun e => ?_,?_⟩
  · have eqn := congrArg (fun ls : List (Fin C × ℕ) => ls[i.val]?) stream
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt, Option.map_some] at eqn
    change (D.words[i.val]?).map _ = _
    rw [← eqn, Option.map_some,hk,hw,args']
    rfl
  · exact (congrArg value (funext fun j => kept (.inl (e,j)))).trans (prArgs e)
  · exact (kept (.inr ())).trans valid

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalReportFrame
section
/-! # Computing the scalar packet addresses of the actual gadget count bits

A shared cell-address frame already produces the two end markers of interest.
The added gates retain the private-region end and add each fixed bit ordinal
to the total-region end. The output order is gadget-major and then bit-major.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords DiagonalTallyCellReports
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Per-cell private count and every scalar used by a gadget report word. -/
abbrev Pin (C g digits : ℕ) := Fin C ⊕ (Fin C × Fin g × Fin digits)

/-- Fixed gadget and bit ordinals encoded into the report portion of the template. -/
def countPins {C g digits : ℕ} (c : Fin C) : List (List (Pin C g digits)) :=
  List.ofFn fun i : Fin g => List.ofFn fun j : Fin digits => .inr (c,i,j)

variable {s m n C g digits w : ℕ}

private def marker (c : Fin C) (i : Fin 3) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .input (.inr (.inr (i,c)),j)

private noncomputable def constant (v : ℕ) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .const ((ParseBatchCounts.numberWords w).symm ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j)

private noncomputable def emit (ij : Pin C g digits × Fin w) : Expr (View s m n C × Fin w) :=
  match ij.1 with
  | .inl c => marker c 1 ij.2
  | .inr (c,i,j) => addWord (marker c 2) (constant (i.val*digits+j.val)) ij.2

/-- A single Boolean step on the already shared owner/address outputs. -/
noncomputable def frame {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    Frame σ (Pin C g digits × Fin w) := base.step emit

/-- The added gates are linear in the count-field list length and quadratic
in the arithmetic word width. The shared address program is charged once. -/
theorem frame_size {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    (frame (g := g) (digits := digits) base).size ≤
      base.size + (C+C*g*digits)*w*(100*(w+1)) := by
  have h (ij : Pin C g digits × Fin w) : (emit (s := s) (m := m) (n := n) ij).size ≤ 100*(w+1) := by
    rcases ij with ⟨c|⟨c,i,j⟩,a⟩
    · change 1 ≤ _; omega
    · have t := sumWord_size_le false (marker (s := s) (m := m) (n := n) c 2) (constant (i.val*digits+j.val)) 1
        (fun _ => le_refl 1) (fun _ => le_refl 1) a
      exact t.trans (by omega)
  have bound := Frame.step_size_le base emit _ h
  simpa only [frame,Pin,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_assoc] using bound

private theorem constant_value (x : View s m n C × Fin w → Bool) (v : ℕ) (hv : v < 2^w) :
    wordValue x (constant v) = v := by
  exact (ParseBatchCounts.value_encode (w := w) ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt hv)

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
  (portID : P ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
  {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The compiled private-count column is the actual number of guessed bits. -/
theorem private_value (c : Fin C) :
    value (fun j => (frame (g := g) (digits := digits) (CellAddressViews.frame F)).eval x (.inl c,j)) =
      guessedSize N cell c + siteSize N cell c aux := by
  simpa only [frame,Frame.step_eval,emit,marker,StatementCircuit.Expr.eval,ite_false,Nat.add_zero,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
    marker_value N cell aux siteID edgeID portID F h fit c 1

/-- The compiled bit-address column selects the exact supplied count bit of
this gadget at this cell. -/
theorem address_value (c : Fin C) (i : Fin g) (j : Fin digits)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val < 2^w) :
    value (fun a => (frame (CellAddressViews.frame F)).eval x (.inr (c,i,j),a)) =
      guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val := by
  let z := (CellAddressViews.frame F).eval x
  have base : wordValue z (marker c 2) = guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
    simpa only [wordValue,marker,StatementCircuit.Expr.eval,ite_false,ite_true,
      show (2 : Fin 3) ≠ 0 by decide] using marker_value N cell aux siteID edgeID portID F h fit c 2
  have fixed := constant_value z (i.val*digits+j.val) (by omega)
  simp only [frame,Frame.step_eval,emit]
  change wordValue z (addWord (marker c 2) (constant (i.val*digits+j.val))) = _
  rw [addWord_value z _ _ (by rw [base,fixed]; omega),base,fixed]
  omega

/-- The nested lists of operands delivered by the actual shared word frame
are exactly the canonical report bank of the typed cell. -/
theorem countPins_value (c : Fin C)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + g*digits ≤ 2^w) :
    (countPins (g := g) (digits := digits) c).map (List.map fun key =>
        value fun j => (frame (CellAddressViews.frame F)).eval x (key,j)) =
      countFields (guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c) g digits := by
  simp only [countPins,countFields,List.map_ofFn,Function.comp_def]
  congr 1
  funext i
  congr 1
  funext j
  apply address_value N cell aux siteID edgeID portID F h fit
  have hcap := Nat.mul_le_mul_right digits (show i.val+1 ≤ g from i.isLt)
  rw [Nat.add_mul,Nat.one_mul] at hcap
  have hj := j.isLt
  omega

end Packing.FinalReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryNative
section
/-! # Physical geometry reconstruction for the typed packet source layout

One evaluation from the striped geometry tape constructs both arrays. Each cell's
natural words and its chunk table have actual absolute RAM addresses obtained from
its two fixed marker pairs. The validity input and accepted trace are the original
geometry frame's, and the cost counts both sorts and every addressed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w u M : ℕ}

/-- Rank, source data, descriptor data, and lengths of the geometry output in one
team's true RAM. All word fields include their actual current owner key. -/
structure Buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (arg : E → ℕ) (mem : ℕ → ℕ) (π : Equiv.Perm (Fin (2^p))) : Prop where
  /-- The forward permutation preserves stable source order. -/
  sorted : Monotone fun i => 2*Markers.key (fun z : Fin D.words.length => D.words[z.val].1)
    (Markers.row C D.words.length (π i).val)*2^p+(π i).val
  /-- Inverse positions used by the private chunk address encoder. -/
  positions : ∀ i, mem (dest+(2^p+i.val)) = (π.symm i).val
  /-- The sorted natural-word stream before private strings are inserted. -/
  publicWords : ∀ c, let range := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let words := (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer
    range.2 = words.length ∧ WordsAt mem range.1 words
  /-- Actual ordered three-word chunk records; the final reservations are present. -/
  chunks : ∀ c, let range := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let selected := ((List.finRange M).filter fun i => decide (own i=c)).map refs
    let rows := selected.flatMap (Reference.values fit dest H (Sum.elim arg (fun j => (π.symm j).val)))
    range.2 = 3*selected.length ∧ WordsAt mem range.1 rows

omit [Fintype E] in
private theorem values_length {N : ℕ} (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (op : E ⊕ Fin (2^p) → ℕ) (xs : List (Reference N E)) :
    (xs.flatMap (Reference.values fit dest H op)).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Reference.values]; omega

set_option maxRecDepth 5000 in
/-- Execute the shared public frame with the concrete marker and descriptor wiring.
The source hypotheses refer only to the individual upstream geometry pins. In
particular the team starts without either completed packet-source RAM array. -/
theorem execute_buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let srcFrame := source C p d upstream
    let expressions := expression C d fit l.dest H refs
    let t := compile (joint srcFrame expressions) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    upstream.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val) →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2) →
    (∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D fit space l.dest H refs own
        (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro input srcFrame expressions t layout physical accepted pw words pr
  let up := srcFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun q : Fin (coords M).length => own ((coords M)[q.val]).1
  let arg := fun e => value (fun j => upstream.eval input (.inr (.inr (.inl (e,j)))))
  obtain ⟨pkey,pword,dkey,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  have valid : up (.inr (.inr (.inr ()))) = true := (rest _).trans accepted
  have safe (π : Equiv.Perm (Fin (2^p))) (i : Fin (2^d)) := expression_fits fit l.dest H refs up π i sourceFit header one
  obtain ⟨es,z,mz,π,run,ticks,rank,pos,pu,de,unique⟩ := execute_directory srcFrame expressions
    pub mac s m f a L P l base start src pins x frameFits stripeFits hp hd layout physical valid safe
  have pk : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pkey
  have pv : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pword i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dk : (fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))) =
      fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dkey
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  rw [pk] at rank
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl a => exact congrArg value (funext fun j => rest (.inl (a,j)))
    | inr j => rfl
  refine ⟨es,z,mz,π,run,ticks,⟨rank,pos,?_,?_⟩,unique⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pk]; simp [Markers.key]
    obtain ⟨size,stored⟩ := pu _ _ same
    change WordsAt (readings mz) _ ((inside (Stable.key raw) _ _).map (Stable.weight raw)) at stored
    change _ = (inside (Stable.key raw) _ _).length at size
    rw [pk,pv,publicArray] at stored
    rw [pk] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    let K := fun i : Fin (2^d) => value (fun j => up (.inr (.inl (i,j))))
    let A := Markers.start space c
    let B := Markers.stop space c
    change K = _ at dk
    have same : K A = K B := by rw [dk]; simp [A,B,Markers.key]
    obtain ⟨size,stored⟩ := de A B same
    change WordsAt (readings mz) _ ((inside K A B).map (fun i => (expressions i).eval (operands up π))) at stored
    change _ = (inside K A B).length at size
    rw [dk,op] at stored
    have selected := descriptorSection fit space l.dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dk] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryReferences
section
/-! # Global descriptor ordinals of the sparse cell packet

The two word ordinals of each public chunk come from its typed public span. Private
boxes name their original delivery operand. Stable filtering recovers the actual
canonical schedule and the three reserved descriptors in every cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Part Box boxPart plan)
open BorderVNP.CellPacketGeometry
open private filter_one from OAI.Fused.B0287x1

variable {C : ℕ} {S Orig E : Type}

/-- First and last raw public ordinal of a typed span. -/
def Span.reference {raw : List (Fin C × ℕ)} {c : Fin C} {pos size : ℕ}
    (sp : Span raw c pos size) : Reference raw.length E :=
  .words sp.first.ordinal sp.last.ordinal

/-- Row-major reference for the box at one actual site and box index. -/
def Directory.boxReference (D : Directory S Orig C) (pin : Orig → E)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) : Reference D.words.length E :=
  match h : (D.boxes D.sites[i.val])[j.val] with
  | .inl fs => (D.boxSpan i j fs h).reference
  | .inr a => .site (pin a)

/-- Descriptor source rows for one site's boxes, before any cell selection. -/
def Directory.siteReferences (D : Directory S Orig C) (pin : Orig → E) (i : Fin D.sites.length) :=
  List.ofFn (D.boxReference pin i)

/-- The complete second-sort source directory, including the reserved descriptor
triples following the static final chunk of each cell. -/
def Directory.referenceRows (D : Directory S Orig C) (pin : Orig → E) :
    List (Fin C × Reference D.words.length E) :=
  (List.ofFn fun c : Fin C => (c,(D.headerSpan c).reference)) ++
    (List.ofFn fun i : Fin D.sites.length =>
      (D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).flatten ++
    (List.ofFn fun c : Fin C => [(c,(D.tailSpan c).reference),(c,.blank),(c,.blank),(c,.blank)]).flatten

private def keep {α : Type*} (c : Fin C) (xs : List (Fin C × α)) : List α :=
  (xs.filter fun x => decide (x.1 = c)).map Prod.snd

private theorem keep_tag {α : Type*} (c a : Fin C) (xs : List α) :
    keep c (xs.map (Prod.mk a)) = if a = c then xs else [] := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [keep,h] at ih ⊢
    exact ih

private theorem keep_append {α : Type*} (c : Fin C) (xs ys : List (Fin C × α)) :
    keep c (xs++ys) = keep c xs ++ keep c ys := by simp [keep]

private theorem keep_groups {α β : Type*} (c : Fin C) (xs : List β) (f : β → List (Fin C × α)) :
    keep c (xs.flatMap f) = xs.flatMap (fun i => keep c (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,keep_append,ih]

private theorem flat_ofFn {α : Type*} {n : ℕ} (f : Fin n → List α) :
    (List.ofFn f).flatten = (List.finRange n).flatMap f := by
  simp only [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]

private theorem singleton_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  rw [flat_ofFn,← List.map_eq_flatMap]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

private theorem by_cell {α : Type*} (c : Fin C) (f : Fin C → List α) :
    keep c ((List.ofFn fun a : Fin C => (f a).map (Prod.mk a)).flatten) = f c := by
  rw [flat_ofFn,keep_groups]
  simp only [keep_tag]
  have h : ∀ xs : List (Fin C), xs.flatMap (fun a => if a=c then f a else []) =
      (owned c id xs).flatMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases eq : a=c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  rw [h]
  rw [filter_one _ _ (List.nodup_finRange C)]
  simp

/-- Native-order references of one cell, before its three local scan reservations. -/
def Directory.cellReferences (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    List (Reference D.words.length E) :=
  (D.headerSpan c).reference ::
    (List.ofFn fun i : Fin D.sites.length =>
      if D.owner D.sites[i.val] = c then D.siteReferences pin i else []).flatten ++
    [(D.tailSpan c).reference]

/-- Stable filtering by the evaluated owner leaves the native schedule followed
by exactly three all-zero descriptors. -/
theorem Directory.filter_referenceRows (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((D.referenceRows pin).filter (fun x => decide (x.1=c))).map Prod.snd =
      D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  change keep c _ = _
  simp only [Directory.referenceRows,keep_append]
  have head := by_cell c (fun a => [(D.headerSpan a).reference (E := E)])
  have tail := by_cell c (fun a => [(D.tailSpan a).reference (E := E),.blank,.blank,.blank])
  simp only [List.map_cons,List.map_nil,singleton_ofFn] at head
  simp only [List.map_cons,List.map_nil] at tail
  rw [head,tail]
  simp only [flat_ofFn,keep_groups,keep_tag,
    Directory.cellReferences,List.cons_append,List.nil_append,List.append_assoc]

private theorem concatenate {N : ℕ} {owner : Fin N → Fin C} {c : Fin C}
    {arg : E → ℕ} {slot : Orig → ℕ} {n : ℕ} (pos : ℕ → ℕ)
    (ps : Fin n → List (Source.Part Orig)) (rs : Fin n → List (Reference N E))
    (step : ∀ i : Fin n, ∀ {p r}, Links owner c arg slot (pos (i.val+1)) p r →
      Links owner c arg slot (pos i.val) (ps i ++ p) (rs i ++ r))
    {p r} (last : Links owner c arg slot (pos n) p r) :
    Links owner c arg slot (pos 0) ((List.ofFn ps).flatten ++ p) ((List.ofFn rs).flatten ++ r) := by
  induction n generalizing pos with
  | zero => simpa using last
  | succ n ih =>
    have s := ih (fun t => pos (t+1)) (fun i => ps i.succ) (fun i => rs i.succ)
      (fun i => step i.succ) last
    simpa only [List.ofFn_succ,List.flatten_cons,List.append_assoc,Fin.val_zero] using step 0 s

private def Directory.sitePos (D : Directory S Orig C) (c : Fin C) (i : ℕ) :=
  (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i))).length

private theorem sitePos_succ (D : Directory S Orig C) (c : Fin C) (i : Fin D.sites.length) :
    D.sitePos c (i.val+1) = D.sitePos c i.val +
      (if D.owner D.sites[i.val] = c then boxWords (D.boxes D.sites[i.val]) else []).length := by
  unfold Directory.sitePos
  rw [List.take_succ_eq_append_getElem i.isLt]
  simp only [siteRows,List.flatMap_append,List.flatMap_singleton,select_append,select_tag,
    List.length_append,Nat.add_assoc]

private theorem boxWords_succ (xs : List (Box Orig)) (i : Fin xs.length) :
    boxWords (xs.take (i.val+1)) = boxWords (xs.take i.val) ++ (boxPart xs[i.val]).publicBuffer := by
  have h := congrArg (boxWords (Orig := Orig)) (List.take_succ_eq_append_getElem i.isLt)
  simpa only [boxWords,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_singleton] using h

private theorem link_site (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) (i : Fin D.sites.length)
    {ps rs} (next : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c (i.val+1)) ps rs) :
    Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c i.val)
      ((if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []) ++ ps)
      ((if D.owner D.sites[i.val]=c then D.siteReferences pin i else []) ++ rs) := by
  rw [sitePos_succ] at next
  split_ifs with h
  · subst c
    let c := D.owner D.sites[i.val]
    let boxes := D.boxes D.sites[i.val]
    let pos := fun j => D.sitePos c i.val + (boxWords (boxes.take j)).length
    have last : Links (fun z => D.words[z.val].1) c arg slot (pos boxes.length) ps rs := by
      simpa [pos,boxes,c] using next
    have step (j : Fin boxes.length) {p r}
        (rest : Links (fun z => D.words[z.val].1) c arg slot (pos (j.val+1)) p r) :
        Links (fun z => D.words[z.val].1) c arg slot (pos j.val)
          ([boxPart boxes[j.val]] ++ p) ([D.boxReference pin i j] ++ r) := by
      have advance : pos (j.val+1) = pos j.val + (boxPart boxes[j.val]).publicBuffer.length := by
        simp only [pos,boxWords_succ boxes j,List.length_append,Nat.add_assoc]
      rw [advance] at rest
      cases hb : boxes[j.val] with
      | inr a =>
        rw [hb] at rest
        have br : D.boxReference pin i j = .site (pin a) := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inr a from hb] at e <;> cases e
          rfl
        simpa [br,boxPart,Part.publicBuffer] using
          (Links.site a (pin a) (addr a) (by simpa [boxPart,Part.publicBuffer] using rest) :
            Links _ c arg slot (pos j.val) (.original a :: p) (.site (pin a) :: r))
      | inl fs =>
        rw [hb] at rest
        let sp := D.boxSpan i j fs hb
        have prior : (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s))
            (D.sites.take i.val) ++ tag c (boxWords (boxes.take j.val)))).length = pos j.val := by
          simp [pos,Directory.sitePos,Nat.add_assoc]
        have br : D.boxReference pin i j = sp.reference := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inl fs from hb] at e <;> cases e
          rfl
        simp only [br,boxPart,List.singleton_append]
        exact prior ▸ Links.of_span sp (by simp [fieldList])
          (by rw [prior]; simpa [boxPart,Part.publicBuffer] using rest)
    have all := concatenate pos (fun j : Fin boxes.length => [boxPart boxes[j.val]])
      (fun j => [D.boxReference pin i j]) (fun j => step j) last
    simp only [singleton_ofFn,List.ofFn_getElem_eq_map] at all
    simpa [pos,boxes,boxWords,Directory.siteReferences] using all
  · simpa [h] using next

/-- Every selected reference is linked to its true native part, with the local
word offset advanced by exactly the number of public words of earlier boxes. -/
theorem Directory.links_cellReferences (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) :
    Links (fun z => D.words[z.val].1) c arg slot 0
      (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
      (D.cellReferences pin c) := by
  let ps := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []
  let rs := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then D.siteReferences pin i else []
  have merge (sites : List S) : sites.flatMap (fun s =>
      if D.owner s = c then (D.boxes s).map boxPart else []) =
      ((owned c D.owner sites).flatMap D.boxes).map boxPart := by
    induction sites with
    | nil => rfl
    | cons s sites ih => by_cases eq : D.owner s = c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  have hps : (List.ofFn ps).flatten = (D.cellBoxes c).map boxPart := by
    rw [flat_ofFn]
    have eqn := congrArg (fun ys : List S => ys.flatMap (fun s =>
      if D.owner s=c then (D.boxes s).map boxPart else [])) (List.map_get_finRange D.sites)
    apply Eq.trans _ (merge D.sites)
    simpa only [ps,List.flatMap_map,Function.comp_def,List.get_eq_getElem] using eqn
  have ht : D.sitePos c D.sites.length = D.tailStart c := by simp [Directory.sitePos,Directory.tailStart,Directory.boxRows]
  have hh : D.sitePos c 0 = 2 := by simp [Directory.sitePos,Directory.headers,select_cells,siteRows]
  let tail := fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)
  have tailLinks : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c D.sites.length)
      [.publicWords tail] [(D.tailSpan c).reference] := by
    rw [ht]
    exact Links.of_span (D.tailSpan c) (by simp [fieldList]) (.nil _)
  have boxes := concatenate (D.sitePos c) ps rs (fun i => link_site D pin arg slot addr c i) tailLinks
  rw [hh,hps] at boxes
  exact Links.of_span (xs := [D.privateWires c,(D.cellBoxes c).length]) (D.headerSpan c) (by simp) boxes

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveOwners
section
/-! # Fixed origin tags of the second sort's sparse chunk rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet

variable {E I Orig Q : Type} {s C : ℕ}

/-- Descriptor origin tags: all cell headers, one per original or paid site box,
then the four tail reservations per cell. These are pinned before the site
owners are evaluated. -/
def Template.chunkLabels (T : Template E I Orig s C) : List (Owner s C) :=
  (List.finRange C).map Sum.inr ++
    (List.finRange s).flatMap (fun i => List.replicate (T.boxes i).length (.inl i)) ++
    (List.finRange C).flatMap (fun c => List.replicate 4 (.inr c))

private theorem referenceOwners (D : SiteWords.Directory I Orig C) (pin : Orig → Q) :
    (D.referenceRows pin).map Prod.fst = List.finRange C ++
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) ++
      (List.finRange C).flatMap (fun c => List.replicate 4 c) := by
  have hs (i : Fin D.sites.length) : ((D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).map Prod.fst =
      List.replicate (D.boxes D.sites[i.val]).length (D.owner D.sites[i.val]) := by
    simp [SiteWords.Directory.siteReferences,Function.comp_def]
  have sites : (List.ofFn (fun i : Fin D.sites.length => List.replicate (D.boxes D.sites[i.val]).length
      (D.owner D.sites[i.val]))).flatten =
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) := by
    rw [List.flatMap_def]
    exact congrArg List.flatten (List.ofFn_getElem_eq_map D.sites fun i => List.replicate (D.boxes i).length (D.owner i))
  simp only [SiteWords.Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    hs,sites]
  simp only [List.ofFn_eq_map,←List.flatMap_def]
  change (List.finRange C).map id ++ _ ++ _ = _
  rw [List.map_id]
  rfl

/-- The actual evaluated labels are exactly the cell-owner column of the concrete
canonical reference table, including the three initially blank descriptors. -/
theorem Template.chunkLabels_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (pin : Orig → Q) :
    T.chunkLabels.map (Sum.elim owner id) =
      ((T.directory owner args fields).referenceRows pin).map Prod.fst := by
  rw [referenceOwners]
  simp [Template.chunkLabels,Template.directory,List.map_flatMap,List.map_map,Function.comp_def]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryReserved
section
/-! # Physical source arrays before the supplemental record prepass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (boxPart plan chunks)
open RoutingISA.CellPacket

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {slot : Orig → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

private theorem selected_eq (D : SiteWords.Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((List.finRange (D.referenceRows pin).length).filter
      (fun i => decide (((D.referenceRows pin).get i).1 = c))).map (fun i => ((D.referenceRows pin).get i).2) =
    D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  have eqn := congrArg (fun ys : List (Fin C × Reference D.words.length E) =>
    (ys.filter (fun r => decide (r.1=c))).map Prod.snd) (List.map_get_finRange (D.referenceRows pin))
  refine Eq.trans ?_ (D.filter_referenceRows pin c)
  simpa only [List.filter_map,List.map_map,Function.comp_def] using eqn

private theorem links_length {N : ℕ} {owner : Fin N → Fin C} {c : Fin C} {pos : ℕ}
    {ps : List (Source.Part Orig)} {rs : List (Reference N E)} (h : Links owner c arg slot pos ps rs) :
    rs.length = ps.length := by
  induction h with
  | nil => rfl
  | words _ _ _ _ _ _ _ _ ih | site _ _ _ _ ih => simp only [List.length_cons,ih]

/-- The physical descriptor interval contains the native chunks of this cell and
three all-zero reservations at the addresses read from its two marker banks. -/
theorem Buffers.reserved
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let parts := plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)
    tab.2 = 3*(parts.length+3) ∧
      WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 parts) ++ List.replicate 9 0) := by
  intro pub tab parts
  obtain ⟨length,stored⟩ := h.chunks c
  rw [selected_eq] at length stored
  have link := D.links_cellReferences pin arg slot addr c
  have base : pub.1 = dest+(π.symm (Markers.start fit c)).val+1 := by simp [pub,sectionRange,h.positions]
  refine ⟨by simpa only [List.length_append,links_length link,List.length_cons,List.length_nil] using length,?_⟩
  have desc := link.descriptors fit dest H fs π h.sorted
  simp only [Nat.add_zero,← base] at desc
  have blanks : ([0,0,0] ++ ([0,0,0] ++ ([0,0,0] ++ [])) : List ℕ) = List.replicate 9 0 := by decide
  simpa only [List.flatMap_append,desc,List.flatMap_cons,Reference.values_blank,List.flatMap_nil,blanks] using stored

/-- Initial header and box parts, before the combined record and report section. -/
def prefixParts (D : SiteWords.Directory S Orig C) (c : Fin C) : List (Source.Part Orig) :=
  .publicWords [D.privateWires c,(D.cellBoxes c).length] :: (D.cellBoxes c).map boxPart

private theorem chunks_append (fs : Orig → List Factor) (pre post : List (Source.Part Orig)) (base : ℕ) :
    chunks slot H fs base (pre++post) = chunks slot H fs base pre ++
      chunks slot H fs (base+(pre.flatMap Source.Part.publicBuffer).length) post := by
  induction pre generalizing base with
  | nil => simp [chunks]
  | cons x pre ih =>
    cases x <;> simp [chunks,Source.Part.publicBuffer,ih,Nat.add_assoc]

/-- The last ordinary descriptor, the three unused triples, and the record and
report data are all at the addresses used by the subsequent native prepass. -/
theorem Buffers.reserved_split
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let pre := prefixParts D c
    let tailBase := pub.1+(pre.flatMap Source.Part.publicBuffer).length
    let rows := (D.cellRecords c).flatMap record
    let reports := fieldList vector (D.reports c)
    WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 pre) ++
      [0,tailBase,1+rows.length+reports.length] ++ List.replicate 9 0) ∧
      mem tailBase = (D.cellRecords c).length ∧ WordsAt mem (tailBase+1) rows ∧
      WordsAt mem (tailBase+1+rows.length) reports := by
  intro pub tab pre tailBase rows reports
  have plan_eq : plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c) =
      pre ++ [.publicWords (fieldList record (D.cellRecords c) ++ reports)] := rfl
  have stored := (h.reserved addr fs c).2
  rw [plan_eq,chunks_append] at stored
  have data := (h.publicWords c).2
  rw [plan_eq] at data
  simp only [List.flatMap_append,List.flatMap_singleton,Source.Part.publicBuffer] at data
  have head := data.right
  have bytes : WordsAt mem tailBase ([(D.cellRecords c).length] ++ (rows++reports)) := head
  refine ⟨?_,?_,bytes.right.left,bytes.right.right⟩
  · simpa only [tailBase,rows,descriptors,List.flatMap_append,Source.chunks,List.flatMap_singleton,Chunk.descriptor,
      fieldList,List.length_append,List.length_cons,Nat.add_comm 1] using stored
  · simpa only [Nat.add_zero,List.getElem_cons_zero] using bytes.left ⟨0,by simp⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end
