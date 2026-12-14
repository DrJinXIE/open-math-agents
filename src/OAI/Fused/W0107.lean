-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0067a
import OAI.Fused.W0074
import OAI.Fused.W0088
import OAI.Fused.W0087
import OAI.Fused.B0384ba
import OAI.Fused.B0355x0
import OAI.Fused.W0069
import OAI.Fused.B0330x1b
import OAI.Fused.W0085
import OAI.Fused.W0086
import OAI.Fused.B0357
import OAI.Fused.B0365
import OAI.Fused.W0036
import OAI.Fused.W0026b
import OAI.Computability.BorderVNP.CellTeamBitDelivery
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Fused.W0012

-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockPublishedFields
section
/-! # The geometry and signed-report words at each owned merge row

The geometry publication supplies the original descriptor, public and
private source sections. Each real report return supplies the two sidecar
counters and concatenated binding records. These words survive the
fragment directory, stable bucket and task-row writes in the fixed arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

private theorem records_le_words (rs : List Record) : rs.length ≤ (rs.flatMap record).length := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have pos : 1≤(record x).length := by cases x <;> simp [record]
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

/-- The complete binding records and both counters of the actual sampled
report are still present at the word memory returned by the task builder. -/
theorem supplement_at_builder {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)}
    {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks) :
    cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) (readings next) := by
  let c := cs[i]
  let cursor := (cs.take i.val).foldl (fun z c => c.after z) q
  let rows := bindingRows c.bundles (c.localStart cursor)
  have input := report_return_supplement alloc seed r i
  obtain ⟨source,number,length⟩ := input
  have keep (z : ℕ) (hz : a.fragments.limit ≤ z) (top : z<a.before.limit) :
      readings next z=readings r.val.2.2 z := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : z≠b.frame+90)]
    rw [b.image_outside _ _ le_rfl z (by
      rintro (h|⟨j,_,h⟩|h)
      · change b.tasks≤z ∧ _ at h; omega
      · change z=b.calls+3*j at h; omega
      · omega)]
    exact e.original z (by omega) (.inr hz)
  have mem : c∈cs := List.getElem_mem _
  have num := alloc.number_lt c mem
  have extent := alloc.supplements c mem
  have scaled := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt num)
  rw [Nat.succ_mul] at scaled
  have srcBase := alloc.supplement
  have stride := alloc.stride
  have ctrBase := alloc.counters
  have srcLo : a.fragments.limit≤a.before.supplement := Nat.le_add_right ..
  have srcEnd : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride=a.before.counters := rfl
  have ctrEnd : a.before.counters+2*a.before.bound.cells≤a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have width : (rows.flatMap record).length ≤ a.before.bound.supplementStride := (binding_words ..).le.trans extent
  change WordsAt (readings next) (rl.supplement+c.number*rl.supplementStride) (rows.flatMap record) ∧
    readings next (rl.counters+2*c.number)=rows.length ∧ readings next (rl.counters+2*c.number+1)=(rows.flatMap record).length
  refine ⟨?_,(keep _ (by omega) (by omega)).trans number,(keep _ (by omega) (by omega)).trans length⟩
  intro j
  have lt := j.isLt
  have dst := keep (rl.supplement+c.number*rl.supplementStride+j.val) (by omega) (by rw [srcBase,stride]; omega)
  exact dst.trans (source j)

/-- The final original descriptor, real private box sources and signed
sidecar words establish a merge row before compression. Only the two
needed scalar words of the original tail and the original chunk sources
are read from the geometry publication. -/
theorem MergeFields.ofPublished {Site : Type} {w table controls i exclusive description : ℕ}
    (o : Owned Site) (m : Memory w) (origin : ℕ → ℕ)
    (geo : CellMemory o.placed o.geometry exclusive origin) (row : o.typed.Stored m table i)
    (ctl : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (endPrefix : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (descKept : ∀ j : Fin (CellPacket.descriptors (Supplement.prefixChunks o.placed)).length,
      readings m (o.placed.descriptorBase+j.val)=origin (o.placed.descriptorBase+j.val))
    (pubKept : ∀ j : Fin ((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length,
      readings m (o.placed.publicBase+j.val)=origin (o.placed.publicBase+j.val))
    (geomKept : ∀ j : Fin (fieldList record o.placed.rows++fieldList vector o.placed.reports).length,
      readings m (o.geometry+j.val)=origin (o.geometry+j.val))
    (tailKept : ∀ j ∈ [1,2], readings m (o.layout.tail+j)=origin (o.layout.tail+j))
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings m) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    {rl : ReportLayout} (c : ReportCell rl) (cursor : ReportCursor) (saved : c.SupplementStored cursor (readings m))
    (bindings : o.extra=bindingRows c.bundles (c.localStart cursor))
    (supplement : o.layout.supplement=rl.supplement+c.number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*c.number)
    (reports : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w)
    (separated : exclusive≤o.layout.merged)
    (geometryEnd : o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤o.layout.supplement)
    (supplementEnd : o.layout.supplement+(o.extra.flatMap record).length<2^w) : MergeFields o table controls i m := by
  have supp : WordsAt (readings m) o.layout.supplement (o.extra.flatMap record) := by
    rw [bindings,supplement]; exact saved.1
  have source := geo.metadata o m descKept pubKept geomKept delivered bodies sizes supp
  have tail := geo.tail
  rw [endPrefix] at tail
  have ptr := (tailKept 1 (by decide)).trans (tail ⟨1,by simp⟩)
  have words := (tailKept 2 (by decide)).trans (tail ⟨2,by simp⟩)
  have count : readings m o.layout.counters=o.extra.length := by rw [bindings,counters]; exact saved.2.1
  have len : readings m (o.layout.counters+1)=(o.extra.flatMap record).length := by rw [bindings,counters]; exact saved.2.2
  have ex := geo.endAddress
  rw [endPrefix] at ex
  have last := tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra endPrefix row
  have tailFit := last.symm.trans_lt (m (table+7*i+1)).isLt
  have head := records_le_words o.placed.rows
  have extra := records_le_words o.extra
  simp only [List.length_append,fieldList,List.length_cons] at geometryEnd
  refine ⟨row,ctl,ptr,?_,count,len,reports,endPrefix,source,⟨tailFit,counterFit,?_,?_⟩,Or.inr (ex ▸ separated)⟩
  · rw [reports]; exact words
  · change o.geometry+1+(o.placed.rows.flatMap record).length<2^w; omega
  · change o.placed.rows.length+o.extra.length<2^w; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBuilderMergeFields
section
/-! # Reading the original and supplemental packets on a real signed builder return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f orig fit cells) (l : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=l.published (readings e.output))
    (calls : a.fragments.start≤l.calls) (tasks : a.fragments.start≤l.tasks)

include image calls tasks in
/-- The two stable fragment passes and compact task publisher retain each
original word below the fragment reservation, outside their two control stores. -/
theorem signedBuilder_original {addr : ℕ} (low : addr < a.fragments.start) (root : addr ≠ l.frame+90)
    (control : addr ≠ f.control+29) : readings next addr = readings orig addr := by
  rw [image,task_published_outside]
  · exact e.original addr control (Or.inl low)
  · rintro (h|⟨c,_,rfl⟩|h)
    · omega
    · change l.calls+3*c < a.fragments.start at low
      omega
    · exact root h

/-- The canonical descriptors, public geometry words and delivered opaque
strings survive the fragment emitter, stable bucket, and compact builder.
The final four-word source and the original seven-word row refer to the
same sampled report cursor. -/
theorem signedBuilder_mergeFields {Site : Type} {description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {cursor : ReportCursor}
    (allocation : ReportAllocation a.before a.after banks rl reports cursor)
    (seed : PreparedReportInput pub m reports cursor description)
    (r : Returns prepareCellReports pub mac s m) (j : Fin reports.length)
    {fit₀ : f.Fits w (readings r.val.2.2)} (emitted : FragmentRows.SparseEmission a f r.val.2.2 fit₀ cells)
    (built : readings next=l.published (readings emitted.output))
    (lowFrame : l.frame+112≤a.fragments.limit) (lowControl : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤l.calls ∧ a.before.limit≤l.tasks)
    {table four i endAddr : ℕ} (o : Owned Site) (geo : CellMemory o.placed o.geometry endAddr (readings r.val.2.2))
    (row : o.typed.Stored next table i)
    (controls : WordsAt (readings next) (four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (pubLow pubHigh : ℕ)
    (range : pubHigh≤a.fragments.start ∧ (l.frame+90<pubLow ∨ pubHigh≤l.frame+90) ∧
      (f.control+29<pubLow ∨ pubHigh≤f.control+29))
    (desc : pubLow≤o.placed.descriptorBase ∧ endAddr≤pubHigh)
    (words : pubLow≤o.placed.publicBase ∧ o.placed.publicBase+((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length ≤ pubHigh)
    (geom : pubLow≤o.geometry ∧ o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤pubHigh)
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings r.val.2.2) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (slot : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      let addr := o.placed.slot j
      addr+description≤a.fragments.start ∧ (l.frame+90<addr ∨ addr+description≤l.frame+90) ∧
        (f.control+29<addr ∨ addr+description≤f.control+29))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    (bindings : o.extra=bindingRows reports[j].bundles (reports[j].localStart ((reports.take j.val).foldl (fun z c => c.after z) cursor)))
    (supplement : o.layout.supplement=rl.supplement+reports[j].number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*reports[j].number)
    (reportWords : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w) (apart : endAddr≤o.layout.merged)
    (suppLo : pubHigh≤o.layout.supplement) (suppHi : o.layout.supplement+(o.extra.flatMap record).length<2^w) :
    MergeFields o table four i next := by
  have after : a.fragments.start ≤ a.before.limit := by
    rw [a.before.footprint]
    have top : a.fragments.start ≤ a.before.start := by
      change a.fragments.start ≤ a.fragments.limit
      rw [a.fragments.footprint]
      omega
    omega
  have fromOutput {addr : ℕ} (below : addr < a.fragments.start) (root : addr ≠ l.frame+90) (control : addr ≠ f.control+29) :
      readings next addr = readings r.val.2.2 addr :=
    signedBuilder_original emitted l next built (after.trans high.1) (after.trans high.2) below root control
  have read (addr : ℕ) (lo : pubLow≤addr) (hi : addr<pubHigh) : readings next addr=readings r.val.2.2 addr :=
    fromOutput (hi.trans_le range.1) (by rcases range.2.1 with h|h <;> omega) (by rcases range.2.2 with h|h <;> omega)
  have last := geo.endAddress
  have ptr := prefixEnd
  have saved := supplement_at_builder allocation seed r j emitted l next built lowFrame lowControl high
  refine MergeFields.ofPublished o next (readings r.val.2.2) geo row controls prefixEnd ?_ ?_ ?_ ?_ ?_
    bodies sizes reports[j] _ saved bindings supplement counters reportWords counterFit apart (geom.2.trans suppLo) suppHi
  · intro d
    exact read _ (desc.1.trans (Nat.le_add_right ..)) (by have := d.isLt; have := desc.2; omega)
  · intro d
    exact read _ (words.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le words.2)
  · intro d
    exact read _ (geom.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le geom.2)
  · intro k hk
    have low₀ := desc.1
    have high₀ := desc.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rw [←prefixEnd]
    exact read _ (by omega) (by omega)
  · intro u member b used
    obtain ⟨before,root,control⟩ := slot u member
    have bit := b.isLt
    have eqn := fromOutput (addr := o.placed.slot u+b.val) (by omega) (by rcases root with h|h <;> omega)
      (by rcases control with h|h <;> omega)
    exact eqn.trans (delivered u member b used)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryTables
section
/-! # The terminal site table for the native history-operand lookup

A single batched read decodes the terminal raw owner pins. The same decoded bus
feeds a segmented box-prefix scan whose per-site widths come from the public box
schedule. One address-view frame provides the bit starts and remains available
in full to the other consumers of terminal geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.TerminalTable

open Crossing Packing CellAddressCircuit CellAddresses Inherited FrozenTape CellSparse CellSparse.Packet
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private site from OAI.Fused.W0086

variable {a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

include F in
omit [Fintype σ] in
private theorem cellRoom : C ≤ 2^k := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective F.cells F.cells.injective

private def decoded (v : ℕ) : ℕ := ∑ c : Fin C, if (F.cells c).val=v then c.val else 0

omit [Fintype σ] in
private theorem decoded_at (c : Fin C) : decoded F (F.cells c).val = c.val := by
  classical
  simp [decoded,Fin.val_inj,F.cells.injective.eq_iff]

omit [Fintype σ] in
private theorem decoded_small (cpos : 0<C) (v : ℕ) : decoded F v < C := by
  by_cases valid : ∃ c, (F.cells c).val=v
  · obtain ⟨c,rfl⟩ := valid
    exact (decoded_at F c) ▸ c.isLt
  · have miss (c : Fin C) : (F.cells c).val≠v := fun h => valid ⟨c,h⟩
    simpa [decoded,miss] using cpos

/-- Finite cell of every raw padded site key. Missing cell codes decode to zero. -/
def cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) : Fin C :=
  ⟨decoded F (value (x ∘ F.owner i)),decoded_small F cpos _⟩

/-- Decode all site rows by querying the public cell-code directory once. -/
noncomputable def owners : Frame σ (Fin a × Fin k) :=
  queries (layout (Fin C) (Fin a)) (fun c => fixed (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j))

private theorem owner_value (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (owners F).eval x (i,j)) = (cell F cpos x i).val := by
  have fits (v : ℕ) : decoded F v < 2^k := (decoded_small F cpos v).trans_le (cellRoom F)
  simpa only [owners,cell,decoded,wordValue,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_castLE,Function.comp_def]
    using queries_value (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
      (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) x
      (by intro v; simpa only [decoded,fixed_value,Fin.val_castLE] using fits v) i

private theorem owners_size : (owners F).size ≤ lookupCost C a k k := by
  have h := queries_size (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [owners,lookupCost,Fintype.card_fin,Nat.mul_one] using h

private noncomputable def counts (boxes : Fin a → List (Source.Box Orig)) :
    Frame (Fin a × Fin k) (BankBoxOrdinal.Input a k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (ij.1,j))
    (fixed (Fin.ofNat (2^w) (boxes ij.1).length))

private theorem counts_size (boxes : Fin a → List (Source.Box Orig)) :
    (counts (k := k) (w := w) boxes).size ≤ a*(k+w) := by
  unfold counts
  apply (Frame.step_size_le _ _ 1 (fun ⟨i,j⟩ => by cases j <;> exact le_rfl)).trans
  simp [BankBoxOrdinal.Input]

private noncomputable def boxBank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ ((Fin a × Fin k) ⊕ (Fin a × Fin w)) :=
  (((BankBoxOrdinal.frame a k w).subst (counts boxes)).withInput).subst (owners F)

/-- Shared output bank for physical addresses, decoded owner keys and box ordinals. -/
abbrev Outputs (a m n C k w : ℕ) :=
  (CellAddressViews.View a m n C × Fin w) ⊕ ((Fin a × Fin k) ⊕ (Fin a × Fin w))

/-- Evaluate the actual address-view frame and the box-prefix frame from the same
terminal input. The address, port, and region views survive for downstream users. -/
noncomputable def bank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ (Outputs a m n C k w) := parallelFrame (CellAddressViews.frame F) (boxBank F boxes)

/-- Physical pin selection used as the table field of the history's native access. -/
def pin (i : Fin a) : Column k w → Outputs a m n C k w
  | .inl j => .inr (.inl (i,j))
  | .inr (false,j) => .inl (.inr (.inl i),j)
  | .inr (true,j) => .inr (.inr (i,j))

/-- Install the table-pin selection on the joint raw-plus-terminal frame used by
the native lookup. The immutable history, binding, scalar, and validity pins
are retained from the same upstream computation. -/
def access {R B U V E : Type} {h t : ℕ} (historical : Pins R B h → σ) (binding : Pins U V t → σ)
    (field : E × Fin w → σ) (valid zero : σ) :
    Access R B U V E (σ ⊕ Outputs a m n C k w) a h t k w where
  history z := .inl (historical z)
  binding z := .inl (binding z)
  table i z := .inr (pin i z)
  field z := .inl (field z)
  valid := .inl valid
  zero := .inl zero

variable (boxes : Fin a → List (Source.Box Orig))

/-- Reading the owner column identifies the actual real cell on every padded site ID. -/
theorem bank_cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inl j))) = (cell F cpos x i).val := by
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inl]
    using owner_value F cpos x i

/-- Actual bit-start operand of any table row, including the zero-width padded rows. -/
noncomputable def bitStart (x : σ → Bool) (i : Fin a) :=
  value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl i),j))

/-- The bit-start pin reads the terminal physical address scan at its stable site ID. -/
theorem bank_bits (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (false,j)))) = bitStart F x i := by
  simp only [bank,pin,parallelFrame_eval_inl,bitStart]

/-- The merged box prefix of the actual static one-copy tables at the decoded cell keys. -/
def boxStart (cpos : 0<C) (x : σ → Bool) (i : Fin a) :=
  BankBoxOrdinal.base (fun j => (cell F cpos x j).val) (fun j => (boxes j).length) i

private theorem counts_values (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w) :
    let z := (counts (w := w) boxes).eval ((owners F).eval x)
    (∀ i, BankBoxOrdinal.ownerWord z i = (cell F cpos x i).val) ∧
      ∀ i, BankBoxOrdinal.countWord (w := w) z i = (boxes i).length := by
  intro z
  constructor
  · intro i
    simpa only [z,counts,BankBoxOrdinal.ownerWord,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,
      Frame.initial_eval,id_eq] using owner_value F cpos x i
  · intro i
    have small := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin a => if (cell F cpos x u).val=(cell F cpos x i).val then (boxes u).length else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have fits := room (cell F cpos x i).val
    rw [BankBoxOrdinal.table_length] at fits
    have len : (boxes i).length < 2^w := (by simpa only [ite_true] using small : (boxes i).length ≤ _).trans_lt fits
    simp only [z,counts,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,
      value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt len]

/-- The physical box-prefix scan gives every padded site its true merged base,
using the raw owner inputs and the once-serialized box counts. -/
theorem bank_boxes (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w)
    (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (true,j)))) = boxStart F boxes cpos x i := by
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have sums (c : ℕ) : (∑ u, if BankBoxOrdinal.ownerWord z u = c then BankBoxOrdinal.countWord z u else 0) < 2^w := by
    simpa only [z,ho,hc,BankBoxOrdinal.table_length] using room c
  have pre := BankBoxOrdinal.frame_value z sums i
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,
    z,funext ho,funext hc,boxStart] using pre

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (actual : N.Site → Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (state : N.Site → Site) {x : σ → Bool}

omit [Fintype P] [Fintype σ] in
/-- On live sites, the raw physical representation identifies the decoded owner. -/
theorem cell_live (cpos : 0<C)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (v : N.Site) : cell F cpos x (siteID v) = actual v := by
  apply Fin.ext
  change decoded F (value (x ∘ F.owner (siteID v))) = _
  rw [physical.owner,decoded_at]

/-- The final typed private-bank address at a live site, expressed using the
natural cell names of the history initializer. -/
theorem bitStart_live
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (v : N.Site) : bitStart F x (siteID v) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ := by
  exact (CellAddressViews.site_value N actual _ siteID edgeID portID F physical fit v).trans
    (site N actual (actual v) siteID state ⟨v,rfl⟩).symm

omit [Fintype P] [Fintype σ] in
/-- For any resolved site table (in particular the original-box roster), the
computed merged prefix equals the one used by the genuine network's final cell. -/
theorem boxStart_live (cpos : 0<C) (x : σ → Bool) (fs : Orig → List CellSparse.Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (v : N.Site) :
    boxStart F boxes cpos x (siteID v) = FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  have len (i : Fin a) := congrArg List.length (resolved i)
  simp only [List.length_map] at len
  simp only [boxStart,FinalCell.firstBox,funext len]

/-- The three columns of the real terminal site table on a represented physical
branch. Box room is measured in the true occupied network-site roster. -/
theorem bank_live (cpos : 0<C) (fs : Orig → List CellSparse.Factor)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (boxFit : ∀ c, (BankBoxOrdinal.table (fun i => (cell F cpos x i).val)
      (FinalCell.slots siteID (fun v => (state v).boxes)) c).length < 2^w) (v : N.Site) :
    let read := (bank F boxes).eval x
    value (fun j => read (pin (siteID v) (.inl j))) = (actual v).val ∧
    value (fun j => read (pin (siteID v) (.inr (false,j)))) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ ∧
    value (fun j => read (pin (siteID v) (.inr (true,j)))) =
      FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  intro read
  refine ⟨(bank_cell F boxes cpos x _).trans (congrArg Fin.val (cell_live F N actual siteID edgeID portID state cpos physical v)),
    (bank_bits F boxes x _).trans (bitStart_live F N actual siteID edgeID portID state physical fit v),?_⟩
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  have len (i : Fin a) : (boxes i).length = (FinalCell.slots siteID (fun v => (state v).boxes) i).length := by
    simpa only [List.length_map] using congrArg List.length (resolved i)
  have room (c : ℕ) : (BankBoxOrdinal.table (fun i => (cell F cpos x i).val) boxes c).length < 2^w := by
    simpa only [BankBoxOrdinal.table_length,len] using boxFit c
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have scan := FinalCell.firstBox_frame siteID (fun i => (cell F cpos x i).val) state z ho
    (fun i => (hc i).trans (len i)) boxFit v
  simpa only [read,bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,z] using scan

/-- Gate count of the full physical table and its retained address views is
linear in the sewn site, edge, port, and cell rows times a cubic width factor. -/
theorem bank_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (bank F boxes).size ≤ 5500*R*(W+1)^3 := by
  have view := LayerRows.cellView_cubic F rows widths
  have addRows : C+a+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have sourceRows : a+1 ≤ R := by omega
  have wb := (Nat.clog_mono_right 2 (by omega : a ≤ R)).trans widths.2.2.2
  have wl := (Nat.clog_mono_right 2 (by omega : C+a ≤ R)).trans widths.2.2.2
  have own := (owners_size F).trans (lookupCost_cubic C a k k W wl widths.2.1 widths.2.1)
  have ownCap := own.trans (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 addRows))
  have per : BankBoxOrdinal.laneCost (Nat.clog 2 a) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by
        obtain ⟨_,hk,hw,_⟩ := widths; gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have boxCap := (BankBoxOrdinal.frame_size a k w).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 sourceRows) per) 2)
  have kw : k+w ≤ 2*(W+1)^3 := by
    obtain ⟨_,hk,hw,_⟩ := widths
    nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have cb := (counts_size (k := k) (w := w) boxes).trans (Nat.mul_le_mul (by omega : a≤R) kw)
  have unit : 1 ≤ R*((W+1)^3) := Nat.mul_le_mul (by omega : 1 ≤ R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [bank,parallelFrame_size,boxBank,Frame.subst_size,Frame.withInput_size]
  rw [show 2*R*(500*(W+1)^3) = 1000*(R*((W+1)^3)) by ring] at boxCap
  rw [show R*(2*(W+1)^3) = 2*(R*((W+1)^3)) by ring] at cb
  simp only [Nat.mul_assoc] at view ownCap ⊢
  omega

end CellPacketGeometry.History.Native.TerminalTable

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOpaqueTerminal
section
/-! # Reading original description addresses from the shared terminal table

The retained raw site-owner pins identify the receiving cell. The marker pins in
the shared terminal address view supply the actual cell sizes. Neither field
requires a RAM read of the completed private placement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited CellAddressCircuit CellAddresses CellSparse.Packet
open ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {J a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

private def wire (entry : Fin J → Fin a) : Input J C k w → σ ⊕ TerminalTable.Outputs a m n C k w
  | .inl (i,j) => .inl (F.owner (entry i) j)
  | .inr (c,b,j) => .inr (.inl (.inr (.inr (if b then 2 else 1,c)),j))

/-- Pointer producer on the joint input and terminal geometry pins. A caller can
attach it to a shared terminal frame while retaining that frame's other outputs. -/
noncomputable def fromBank (entry : Fin J → Fin a) (arena stride gap desc : ℕ) :
    Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (Fin J × Fin w) :=
  (frame F.cells (fun c => arena+stride*c.val+gap) desc).subst (Frame.initial (wire F entry))

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m)
variable (portID : P ↪ Fin n) {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include physical fit in
/-- Each genuine original key returns its absolute supplied-bank address at the
real retained terminal host, in the native private-placement row order. -/
theorem fromBank_live (boxes : Fin a → List (Source.Box Orig)) (entry : Fin J → Fin a) (host : Fin J → N.Site)
    (sites : ∀ i, entry i=siteID (host i)) (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)
    (arena stride gap desc : ℕ) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin J)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    value (fun j => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,j)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  let y := (Frame.initial (wire F entry)).eval ((TerminalTable.bank F boxes).withInput.eval x)
  have actual (j : Fin J) : value (fun b => y (.inl (j,b))) = (F.cells (cell (host j))).val := by
    simpa only [y,Frame.initial_eval,wire,Frame.withInput_eval_inl,sites,Function.comp_def] using physical.owner (host j)
  have width (c : Fin C) : extent y c = suppliedSize N cell c := by
    have supply := (SuppliedOffsets.size_value F x c).symm.trans
      (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F physical fit c)
    simpa only [extent,y,Frame.initial_eval,wire,Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,
      Frame.withInput_eval_inr,TerminalTable.bank,parallelFrame_eval_inl] using supply
  let base := fun c : Fin C => arena+stride*c.val+gap
  have within : base (cell (host i))+extent y (cell (host i))+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w := by rw [width]; dsimp [base]; omega
  have out := value_at F.cells base desc y (cell ∘ host) old owners actual hd room i within
  simp only [Function.comp_apply,base,width] at out
  rw [show arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap =
    arena+stride*(cell (host i)).val+gap+suppliedSize N cell (cell (host i)) by omega]
  simpa only [fromBank,Frame.subst_eval,y] using out

/-- Attaching the terminal pin selection costs no gates beyond the pointer frame. -/
theorem fromBank_cubic (entry : Fin J → Fin a) (arena stride gap desc R W : ℕ) (rows : C+J+1 ≤ R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (fromBank F entry arena stride gap desc).size ≤ 2500*R*(W+1)^3 := by
  simpa only [fromBank,Frame.subst_size,Frame.initial_size,zero_add] using
    frame_cubic (J:=J) (w:=w) F.cells (fun c => arena+stride*c.val+gap) desc R W rows widths

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOpaqueRuntime
section
/-! # Equality of the public opaque-address circuit and the native placement read -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing CellAddressCircuit CellAddresses CellSparse.Packet RoutingISA
open ParseBatchSort VPVNP.VerifierNetwork

private theorem count_room (l : PrivatePlacement.Layout) {w : ℕ} {before : ℕ → ℕ} (h : l.Fits w before)
    (n : ℕ) (hn : n≤l.entries) (c : ℕ) : PrivatePlacement.prefixCounts (l.owner before) l.desc n c < 2^w := by
  induction n with
  | zero => simp [PrivatePlacement.prefixCounts]
  | succ n ih =>
    by_cases key : l.owner before n=c
    · have value := (h.values n hn).2
      rw [key] at value
      simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] using value
    · simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_false,Nat.add_zero] using ih (by omega)

variable {D J a m n C d k w A : ℕ} {P σ Orig : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (F : Fields a m n C d k w σ) (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (entry : Fin J → Fin a) (host : Fin J → N.Site) (sites : ∀ i, entry i=siteID (host i))
variable (live : Fin A → P) (head origin arena stride gap desc : ℕ) (before placed mem : ℕ → ℕ)
local notation "place" => RoutingOutputs.privateLayout head origin m C J desc gap

include physical code fit sites in
/-- The Boolean slot column returns exactly the received absolute pointer in the
native frame. The placement run supplies all segmented count and description
width bounds, including for empty cells. -/
theorem fromBank_runtime (boxes : Fin a → List (Source.Box Orig))
    (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedImage : (place).Image before J placed) (placedFit : (place).Fits w before)
    (j : Fin J) (ptr : mem (head+64)=(place).raw)
    (row : Directory.ISA.placement mem (place).raw j=Directory.ISA.placement placed (place).raw j)
    (receive : mem (mem (head+72)+2*(cell (host j)).val+1)=arena+stride*(cell (host j)).val)
    (address : opaqueFrameSlot mem head j < 2^w) :
    value (fun b => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (j,b)) =
      opaqueFrameSlot mem head j := by
  have src := geo.placed N cell aux siteID edgeID portID F physical code fit host live origin before
  have own (i : Fin J) : (place).owner before i.val=(cell (host i)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (src.1 i)
  have totals (c : Fin C) : (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w := by
    have bound := count_room place placedFit J le_rfl c.val
    simp only [PrivatePlacement.prefixCounts,← Fin.sum_univ_eq_sum_range] at bound
    simpa only [own,Fin.val_inj,show (place).desc=desc from rfl] using bound
  have width := (placedFit.values j.val j.isLt).2
  have hd : desc < 2^w := (Nat.le_add_left _ _).trans_lt width
  have actual := geo.opaqueFrameSlot N cell aux siteID edgeID portID F physical code fit host live head origin desc gap
    before placed mem placedImage placedFit (fun c => arena+stride*c.val) j ptr row receive
  rw [actual] at address ⊢
  exact fromBank_live F N cell aux siteID edgeID portID physical fit boxes entry host sites ((place).owner before)
    own arena stride gap desc hd totals j address

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedFields
section
/-! # Physical private sizes, signed count addresses, and original one-copy source pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

private noncomputable def view : Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (CellAddressViews.View a m n C × Fin w) :=
  Frame.initial (Sum.inr ∘ Sum.inl)

/-- Both real report fields and source addresses read a single terminal
address bank. The finite-field variant can transpose the two report indices. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (Spare.fields view (OpaqueSlots.fromBank F entry arena stride gap desc)).subst (TerminalTable.bank F boxes).withInput

/-- The pointer column alone, useful for comparison with the actual returned
original site metadata. -/
noncomputable def pointers : Frame σ (Fin entries × Fin w) :=
  (OpaqueSlots.fromBank F entry arena stride gap desc).subst (TerminalTable.bank F boxes).withInput

/-- Sharing the terminal view preserves the real report generator and all
received-base pointer values, bit for bit. -/
theorem frame_eval (x : σ → Bool) :
    (frame F boxes entry arena stride gap desc g digits).eval x =
      (Spare.fields (g := g) (digits := digits) (CellAddressViews.frame F)
        (pointers F boxes entry arena stride gap desc)).eval x := by
  have views : (view (σ := σ) (k := k)).eval ((TerminalTable.bank F boxes).withInput.eval x) =
      (CellAddressViews.frame F).eval x := by
    funext p; simp [view,TerminalTable.bank]
  funext p
  rcases p with ⟨(_|f)|j,b⟩
  · simp [frame,Spare.fields_eval]
  · simp only [frame,Frame.subst_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some,FinalReports.frame,Frame.step_eval,views]
  · simp [frame,Spare.fields_eval,pointers]

/-- Sparse public gate cost, charging the terminal address bank once. -/
theorem frame_size :
    (frame F boxes entry arena stride gap desc g digits).size ≤ (TerminalTable.bank F boxes).size +
      (C+C*g*digits)*w*(100*(w+1)) + (OpaqueSlots.fromBank F entry arena stride gap desc).size+2 := by
  have h := Spare.fields_size (g := g) (digits := digits) (view (σ := σ) (k := k)) (OpaqueSlots.fromBank F entry arena stride gap desc)
  simp only [view,Frame.initial_size,zero_add] at h
  simp only [frame,Frame.subst_size,Frame.withInput_size,view]
  omega

theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C≤R)
    (originals : C+entries+1≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2 := by
  have core := frame_size F boxes entry arena stride gap desc g digits
  have one := TerminalTable.bank_cubic F boxes R W rows widths
  have two := OpaqueSlots.fromBank_cubic F entry arena stride gap desc R W originals widths.2
  simp only [Nat.mul_assoc] at one two core ⊢
  omega

/-- The actual original site pointer stored at the packet's public operand pin. -/
theorem pointer_bits (x : σ → Bool) (i : Fin entries) (b : Fin w) :
    (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b) =
      (OpaqueSlots.fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,b) := by
  simp [frame,Spare.fields_eval]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include physical sizeFit in
/-- The public descriptor's payload pointer is the true supplied-bank address
of its retained original, including the address-only gap and earlier originals. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc<2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0)<2^w)
    (i : Fin entries)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val<2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_live F N cell (fun v => (state v).size) sid edges ports physical sizeFit boxes
    entry host hosts old owners arena stride gap desc hd room i limit

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorGeometryFields
section
/-! # Actual bit-major field report pins and opaque original-site pointers

The shared terminal frame computes the private and supplied extents and all
opaque source pointers. Transposing the two count-address pins makes digit
the outer physical loop, while the report directory still groups bits by
field value. The skipped owner has zero private wires and no reports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator
open private zero_value from OAI.Fused.B0290
open RoutingISA
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]

/-- Input pin of a scalar address in the shared digit-major address frame. -/
def transpose {g digits : ℕ} : Spare.Field C g digits (Fin entries) → Spare.Field C digits g (Fin entries)
  | .inl none => .inl none
  | .inl (some (.inl c)) => .inl (some (.inl c))
  | .inl (some (.inr (c,v,j))) => .inl (some (.inr (c,j,v)))
  | .inr i => .inr i

/-- The immutable private-wire pin of a physical owner, or the hole's literal zero. -/
abbrev priv (g digits : ℕ) : Fin (C+1) → Spare.Field C g digits (Fin entries) := Spare.priv

/-- One vector of little-endian count addresses per actual scalar ID; the hole has none. -/
abbrev rep (g digits : ℕ) : Fin (C+1) → List (List (Spare.Field C g digits (Fin entries))) := Spare.reports

/-- Native absolute pointer for the one-copy opaque description. -/
def pointerField (g digits : ℕ) (i : Fin entries) : Spare.Field C g digits (Fin entries) := .inr i

variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The fully shared finite word frame, computing opaque pointers and
bit-major count addresses from the actual terminal geometry bank. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (SignedFields.frame F boxes entry arena stride gap desc digits g).select (fun p => (transpose p.1,p.2))

/-- The transposed bit selection costs no additional gates. -/
theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R) (originals : C+entries+1 ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*digits*g)*w*(100*(w+1))+2 :=
  SignedFields.frame_cubic F boxes entry arena stride gap desc digits g R W rows originals widths

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

/-- Numeric operand value decoded from the physically emitted word. -/
noncomputable def operand (p : Spare.Field C g digits (Fin entries)) :=
  value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (p,b))
local notation3 "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local notation3 "privateN" c => guessedSize N cell c+siteSize N cell c (fun v => (state v).size)
local notation3 "baseN" c => (privateN c)+suppliedSize N cell c

include physical sizeFit in
/-- The true private wire count from the terminal marker column. -/
theorem private_read (c : Fin C) : args ((priv g digits) c.castSucc)=privateN c := by
  simpa only [operand,priv,Spare.priv,Fin.lastCases_castSucc,frame,Frame.select_eval,transpose,SignedFields.frame_eval,
    Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.private_value (g:=digits) (digits:=g) N cell _ sid edges ports F physical sizeFit c

include physical sizeFit in
/-- The emitted count bit for scalar v at binary place j lives at true
private size plus supplied size plus j times the alphabet size plus v. -/
theorem address_read (c : Fin C) (v : Fin g) (j : Fin digits)
    (room : (baseN c)+j.val*g+v.val < 2^w) :
    args (.inl (some (.inr (c,v,j))))=(baseN c)+j.val*g+v.val := by
  simpa only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.address_value N cell _ sid edges ports F physical sizeFit c j v room

include physical sizeFit in
/-- Every one-copy source pointer is the actual private-placement address
in its retained host's receiving arena. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin entries) (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    args (pointerField g digits i)=arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simpa only [operand,frame,Frame.select_eval,pointerField,transpose] using
    SignedFields.pointer_read F boxes entry arena stride gap desc digits g N cell state sid edges ports x physical sizeFit
      host hosts old owners hd room i limit

variable {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => History.directory S L boxes sh lh (priv g digits) (rep g digits) args sx ly cells off box

private theorem countPins_major {g digits : ℕ} (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C)
    (base : ℕ) (atBit : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    (countPins (g:=g) (digits:=digits) c).map (List.map fun p => get (.inl (some p)))=Reports.fields base g digits := by
  simp only [countPins,Reports.fields,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext v
  apply congrArg List.ofFn
  funext j
  have h := atBit v j
  simpa [Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private theorem address_fit {base digits g bound : ℕ} (room : base+digits*g ≤ bound) (j : Fin digits) (v : Fin g) :
    base+j.val*g+v.val < bound := by
  have before := Nat.mul_le_mul_right g (show j.val+1 ≤ digits from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at before
  have pos := v.isLt
  omega

private theorem directory_from_fields (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C) (work base : ℕ)
    (privateWord : get ((priv g digits) c.castSucc)=work)
    (bits : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    let D := History.directory S L boxes sh lh (priv g digits) (rep g digits) get sx ly cells off box
    D.privateWires c.castSucc=work ∧ D.reports c.castSucc=Reports.fields base g digits := by
  intro D
  have given := Spare.directory_real (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes sh lh sx ly cells off box get c
  simp only [priv,Spare.priv,Fin.lastCases_castSucc] at privateWord
  exact ⟨given.1.trans privateWord,given.2.trans (countPins_major get c base bits)⟩

include physical sizeFit in
/-- Private width and bit-major report words in the real physical cell entry. -/
theorem directory_real (c : Fin C) (room : (baseN c)+digits*g ≤ 2^w) :
    (G₀).privateWires c.castSucc= (privateN c) ∧ (G₀).reports c.castSucc=Reports.fields (baseN c) g digits := by
  exact directory_from_fields boxes g digits S L sh lh sx ly cells off box args c (privateN c) (baseN c)
    (private_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c)
    (fun v j => address_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c v j
      (address_fit room j v))

/-- Native directory fields of the inactive sentinel. -/
theorem directory_hole :
    (G₀).privateWires (Fin.last C)=0 ∧ (G₀).reports (Fin.last C)=[] := by
  obtain ⟨size,empty⟩ := Spare.directory_spare S L boxes sh lh sx ly cells off box args
  refine ⟨size.trans ?_,empty⟩
  simp only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_none,zero_value]

/-- The exact sparse source volume, charging the opaque slot words, the
real cells' count addresses and one empty directory entry. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (rep (C:=C) (entries:=entries) g digits)=
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+entries)+(∑ i, (boxes i).length)+(∑ i, (SiteWords.boxWords (boxes i)).length)+
      (C*(1+g*(1+digits))+1) := by
  simpa only [rep,Fintype.card_fin] using
    (Spare.sourceVolume_eq (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOpaquePointerRange
section
/-! # The stored original-description pointer and its two protected native source regions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open scoped Classical

/-- The occupied prefix ending at this real original lies in the complete
description allocation of its own receiving cell. -/
theorem prefixCounts_entry {C J : ℕ} (actual : Fin J → Fin C) (old : ℕ → ℕ)
    (owners : ∀ i, old i.val=(actual i).val) (desc : ℕ) (i : Fin J) :
    prefixCounts old desc i.val (actual i).val + desc ≤
      ∑ j : Fin J, if actual j=actual i then desc else 0 := by
  let x := fun j => if old j=(actual i).val then desc else 0
  have finish : prefixCounts old desc i.val (actual i).val + desc = ∑ j ∈ Finset.range (i.val+1), x j := by
    rw [Finset.sum_range_succ]
    simp only [prefixCounts,x,owners i,ite_true]
  have whole : (∑ j ∈ Finset.range J, x j) = ∑ j : Fin J, if actual j=actual i then desc else 0 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp only [x,owners j,Fin.val_inj]
  rw [finish,←whole]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt) (fun _ _ _ => Nat.zero_le _)

end RoutingISA.PrivatePlacement

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

include physical sizeFit hosts owners in
/-- The genuine original-description address lies beyond the actual supplied
region and every bit of a returning report's reserved tail, while the whole
allocated description stays inside this same physical cell stride. -/
theorem pointer_report_gap (gap desc gadgets digits : ℕ)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    let c := cell (host i)
    let bank := a.cube.cellBank+a.cube.cellStride*c.val
    (∀ tail ≤ gap, bank+suppliedSize N cell c+tail ≤ slot) ∧ slot+desc ≤ bank+a.cube.cellStride ∧
      slot=bank+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old desc i.val c.val := by
  intro slot c bank
  let who := fun j : Fin entries => cell (host j)
  let head := a.cube.cellBank+a.cube.cellStride*c.val+suppliedSize N cell c+gap
  let prior := PrivatePlacement.prefixCounts old desc i.val c.val
  have bnd : prior+desc ≤ ∑ j, if who j=c then desc else 0 := PrivatePlacement.prefixCounts_entry who old owners desc i
  have cap := capacity c
  change suppliedSize N cell c+gap+(∑ j, if who j=c then desc else 0) ≤ a.cube.cellStride at cap
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have ending : head+prior+desc ≤ a.cube.stop := by
    change _ ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    dsimp only [head]
    omega
  have byCell (b : Fin a.cube.cells) : (∑ j, if cell (host j)=b then desc else 0) < 2^w := by
    have h := capacity b
    have stride := (Nat.le_mul_of_pos_left a.cube.cellStride (Nat.zero_lt_of_lt c.isLt)).trans
      (Nat.le_add_left (a.cube.cells*a.cube.cellStride) a.cube.cellBank)
    change a.cube.cellBank+a.cube.cells*a.cube.cellStride < _ at wordFit
    omega
  have limit : head+prior < 2^w := ((Nat.le_add_right _ desc).trans ending).trans_lt wordFit
  have eqn : slot = head+prior := pointer_read F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits
    N cell state sites edge port x physical sizeFit host hosts old owners (by omega) byCell i limit
  rw [eqn]
  refine ⟨fun tail le => ?_,?_,rfl⟩
  · change bank+suppliedSize N cell c+tail ≤ bank+suppliedSize N cell c+gap+prior
    omega
  · change bank+suppliedSize N cell c+gap+prior+desc ≤ bank+a.cube.cellStride
    omega

include physical sizeFit hosts owners in
/-- The actual frozen scalar-field producer places every opaque pointer and
its whole allocated description before the sparse external writer. Its source
range is disjoint from the marker and new merged-count control words. Only
the descriptions owned by each cell enter its stride inequality. -/
theorem pointer_bank (frameBase ctl gap desc gadgets digits : ℕ) (safe : a.SparsePlacement frameBase ctl)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    a.cube.cellBank ≤ slot ∧ slot+desc ≤ a.fragments.external ∧
      ∀ addr ≥ slot, addr ≠ frameBase+90 ∧ addr ≠ ctl+29 := by
  intro slot
  let c := cell (host i)
  let bank := a.cube.cellBank+a.cube.cellStride*c.val
  have inside := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    gap desc gadgets digits wordFit capacity i
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have bankEnd : bank+a.cube.cellStride ≤ a.cube.stop := by
    change a.cube.cellBank+a.cube.cellStride*c.val+a.cube.cellStride ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have ending : slot+desc ≤ a.cube.stop := inside.2.1.trans bankEnd
  have st := (a.sparse_order safe.cells).2.1
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have low : a.cube.cellBank ≤ slot := by
    have keep := inside.1 0 (Nat.zero_le gap)
    change bank+suppliedSize N cell c+0 ≤ slot at keep
    dsimp only [bank] at keep
    omega
  exact ⟨low,ending.trans (st.trans external),fun addr below => by
    have before := safe.beforeControl
    have after := safe.beforeBank
    omega⟩

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCandidateOriginalBitDelivery
section
/-! # Charging each finite private box bit to its occupied physical delivery row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Packing

/-- The candidate's actual received operand numbers and widths locate every
positive-length published source row, in the order used by its finite field plan. -/
noncomputable def rowLocations {D C e p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin p)
    (dir : Directory.Layout) (original : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ) (bounds : dir.DestinationBounds) :
    let list := rows N cell edgeID portID dir original live gap
    Directory.RowLocations list Fin.val (receiver N cell edgeID portID dir original live gap bounds)
      (fun i : Fin list.length => list[i.val].width) :=
  ⟨Function.Embedding.refl _,receiver_val N cell edgeID portID dir original live gap bounds,fun _ => rfl⟩

end Packing.RoutingOutputs.NativeDemands

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.RoutingOutputs
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry.History
open _root_.OAI.Computability.BorderVNP.Cube.TeamRowClock RoutingISA.CellPacket
open VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {a C D n e depth k w cap d t : ℕ} {P σ R B U V E : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin n) (state : N.Site → Site)
    (F : CellAddressCircuit.Fields a e n C depth k w σ) (z : σ → Bool) (cp : 0<C)
    (physical : CellAddressPhysical.Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
    (dir : Packing.Directory.Layout) (original : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V)
    (boxes : Fin a → List (Source.Box (Fin dir.entries))) (known : Fin a → List (List Factor))
    (roster : boxes = originalBoxes (original.trans siteID) known)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (arg : E → ℕ)
    (x : FrozenTape.Pins R B d → Bool) (y : FrozenTape.Pins U V t → Bool) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "cells" => TerminalTable.cell F cp z
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep arg x y cells off box
local notation3 (prettyPrint := false) "sent" => NativeDemands.rows N cell edgeID portID dir original live gap

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
include physical roster in
/-- On the measured finite terminal, every bit of every original private
box in a real cell injects into a bit of the emitted seven-word demand
directory at that same cell. Known public factors and unused sites do not
enter this charge. The split includes boxes spanning two processor tails. -/
noncomputable def originalBitDelivery {A G : Type} (recv : A → Fin C) (incoming : A → ℕ)
    (installed : Packing.Directory.RowLocations sent Fin.val recv incoming)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    {p h dest head : ℕ} (ptr : Fin dir.entries → G)
    (hf : (C+1)+(G₀).words.length+(C+1) ≤ 2^p)
    (hs : (C+1)+(Schema.coords ((G₀).referenceRows ptr).length).length+(C+1) ≤ 2^h)
    (mem : ℕ → ℕ) (slot : Fin dir.entries → ℕ) (fs : Fin dir.entries → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    let places := atRanges (dest := dest) (H := head) G₀ ptr hf hs mem slot fs ext scratch burst external
    BitDelivery (fun j : (c : Fin C) × Fin ((places ⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => dir.description) recv incoming := by
  subst boxes
  intro places
  let entry := original.trans siteID
  let row := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  let realDir := directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box
  let pos (c : Fin C) : (places ⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩).boxes =
      realDir.cellBoxes c.castSucc := by
    have idx : (⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (C+1))=c.castSucc :=
      Fin.ext (min_eq_left c.isLt.le)
    rw [idx]
    rfl
  let castRows (c : Fin C) :=
    finCongr (congrArg (fun l : List (Source.Box (Fin dir.entries)) => (l.filterMap Sum.getRight?).length) (pos c))
  let localIndex := (Equiv.sigmaCongrRight castRows).toEmbedding
  let pp := NativeDemands.privatePair N cell edgeID portID dir original live gap
  let lp := NativeDemands.livePair N cell edgeID portID dir original live gap
  apply dir.privateBitDelivery pp lp _ (localIndex.trans row) Fin.valEmbedding recv incoming installed _ tail short
  intro j
  let i := row (localIndex j)
  have received : cells (entry i) = j.1 :=
    originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box (localIndex j)
  have actual : cells (entry i)=cell (original i) :=
    TerminalTable.cell_live F N cell siteID edgeID portID state cp physical (original i)
  change (pp i.val).1 = j.1.val
  change (if h : i.val < dir.entries then _ else (0,0)).1 = _
  rw [dite_eq_left i.isLt]
  exact congrArg Fin.val (actual.symm.trans received)

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedRowLocations
section
/-! # The original demand ordinals in the installed private-placement output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (width : ∀ p, bits (live p)=dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before)
    (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "native" => rows N cell edgeID portID dir old live gap
local notation3 (prettyPrint := false) "recv" => receiver N cell edgeID portID dir old live gap bounds
local notation3 (prettyPrint := false) "span" => fun i : Fin (native).length => (native)[i.val].width
local notation3 (prettyPrint := false) "base" => bases origin ne C dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement after (base).privatePairs
local notation3 (prettyPrint := false) "lp" => ISA.placement after (base).livePairs

include net code fit width img run room in
/-- Recover the locations of the native operands in the directory emitted by this
geometry and private placement. Its compacted row numbers are the original demand
ordinals even when one opaque descriptor occupies several rows. -/
noncomputable def publishedRowLocations :
    RowLocations (dir.directory pp lp) Fin.val recv span := by
  let loc (emitted : List Row) := RowLocations emitted Fin.val recv span
  have same := rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room
  exact (congrArg loc same).mp (rowLocations N cell edgeID portID dir old live gap bounds)

private theorem sameOrdinal {source target : List Row} {receiver : Fin source.length → Fin C}
    {size : Fin source.length → ℕ} (same : source=target) (origin : RowLocations source Fin.val receiver size)
    (ordered : ∀ i, (origin.ordinal i).val=i.val) (i : Fin target.length) :
    (((congrArg (fun data => RowLocations data Fin.val receiver size) same).mp origin).ordinal i).val=i.val := by
  subst target
  exact ordered i

/-- The physical output uses the native order on the occupied delivery rows. -/
theorem publishedRowLocations_ordinal (i : Fin (dir.directory pp lp).length) :
    ((publishedRowLocations N cell edgeID portID dir old live gap aux siteID F x head origin before after
      net code fit width img run room bounds).ordinal i).val=i.val :=
  sameOrdinal (rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room) (rowLocations N cell edgeID portID dir old live gap bounds) (fun _ => rfl) i

include net code fit width img run room in
/-- The two words actually written for a private descriptor are its original
cell number and its bank-relative destination, including a zero-width descriptor
which contributes no occupied directory row. -/
theorem publishedPrivatePlacement (j : Fin dir.entries) :
    pp j.val = ((cell (old j)).val,(destination N cell edgeID portID dir old live gap (.inl j)).2) :=
  placed_destination N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit width img run room (.inl j)

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end
