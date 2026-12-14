-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0029
import OAI.Fused.B0312
import OAI.Fused.W0033
import OAI.Fused.W0048
import OAI.Fused.W0036
import OAI.Fused.W0025a
import OAI.Fused.W0049

-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockNativeInput
section
/-! # Registering physical source rows for the three native argument writers

The typed memory is obtained by executing the genuine sparse writer after
the supplemental stores. Its directory, span bits, and report tail therefore
have the same physical origin as the subsequent packed private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode
open CellPacket.Supplement.Batch

/-- Construct the complete private preparation input using the native word
image at the end of compression. The old geometric descriptors and original
chunks are the source fields that survive the sparse publications. -/
noncomputable def SparseCallInput.ofNative {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (controls : ℕ) (merge : ℕ → Cell) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task) (D : ℕ → Directory) (priv : ℕ → ℕ)
    (external : ℕ → SparseExterior.Field) (fp : (pub 0).val=l.frame) (frame : l.frame+92 < 2^w)
    (pointer : readings m (l.frame+92)+11 < 2^w) (len : readings m (l.frame+90)=l.count)
    (base : readings m (l.frame+89)=l.tasks) (ctrl : readings m (readings m (l.frame+92)+11)=controls)
    (space : l.tasks+7*l.count ≤ 2^w) (controlSpace : controls+4*l.count ≤ 2^w)
    (source : ∀ i < l.count, Stored (merge i) l.tasks controls i m ∧ Room (merge i) w)
    (apart : ∀ i < l.count, ∀ j < i, ∀ a ∈ (merge i).sources l.tasks controls i, (merge j).Outside a)
    (header : l.control+36 < 2^w) :
    let patched := written m merge l.count
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub patched
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    SparseExterior.Protected l owned original → readings patched (l.frame+30)=w →
    (∀ i < l.count, (original i).Stored patched l.tasks i ∧
      WordsAt (readings patched) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings patched)) →
    (∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k)) →
    (∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j)) →
    TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub patched tasks l.count →
    (∀ i < f.count, readings patched (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (priv i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) → SparseCallInput pub m := by
  intro patched tasks f loaded initial independent protect width prior registers owners allocation room control ordinals cap
  have produced : ∃ mt : Memory w, readings mt=SparseExterior.written l owned (readings patched) l.count := by
    obtain ⟨_,_,mt,_,_,post,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s patched l owned fp loaded frame
      header initial independent
    exact ⟨mt,post⟩
  let compressed := produced.choose
  have image : readings compressed=SparseExterior.written l owned (readings patched) l.count := produced.choose_spec
  have typed := (typedDirectory_of_sparseImage pub patched compressed l owned original D priv external fp loaded frame
    image protect width prior registers owners space allocation room control ordinals cap).1
  exact ⟨l.tasks,controls,l.count,n,merge,fp ▸ frame,fp ▸ pointer,fp ▸ len,fp ▸ base,fp ▸ ctrl,space,controlSpace,
    source,apart,l,owned,fp,header,loaded,initial,independent,compressed,image,tasks,_,typed⟩

private theorem codeWord_injective : Function.Injective RationalHitting.StackLanguage.codeWord := by
  intro a b
  induction a generalizing b with
  | nil => cases b <;> simp [RationalHitting.StackLanguage.codeWord]
  | cons x xs ih =>
    cases b with
    | nil => simp [RationalHitting.StackLanguage.codeWord]
    | cons y ys =>
      simp only [RationalHitting.StackLanguage.codeWord,List.cons.injEq,true_and]
      rintro ⟨rfl,h⟩
      exact ⟨rfl,ih h⟩

/-- The geometric and private sidecar fields determine the original packet
prefix, independently of the representation used for the exterior suffix. -/
theorem supplemented_packet {Site : Type} (l : CellPacket.Supplement.Layout) (p : Placed Site) (base : ℕ)
    (extra : List Record) :
    (CellPacket.Supplement.task l p base extra).packet =
      Packet.bits {p.directory with records:=p.rows++extra} p.privateWires := by
  have both := CellPacket.Supplement.payload_eq l p base extra
  apply codeWord_injective
  exact List.append_cancel_right both

/-- Each actual owned call word selects its unique compact task ordinal,
whose geometric prefix and sparse field correspond to that original cell. -/
theorem produced_ordinals {w : ℕ} {Site : Type} (pub : Arg → Word w) (patched : Memory w)
    (l : CellControlRows.Layout) (raw : ℕ → ℕ) (cells : ℕ → SparseExterior.Owned)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : OwnerTable pub patched ⟨l.team,l.calls,l.cells⟩ (l.owner raw)) :
    let original := fun i => (produced l raw p geom extra i).typed
    let owned := fun i => cells (TypedTaskBuilder.globalCell l.toLayout raw i)
    let f := Frame.ofMemory pub patched
    ∀ i < f.count, readings patched (f.address i)=f.team →
      ∃ j < l.before raw l.cells, (original j).callRow=f.address i ∧
        (original j).cell.packet=Packet.bits (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).directory
          (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).privateWires ∧ (owned j).field=(cells i).field := by
  intro original owned f i hi assigned
  have hf : f=⟨l.team,l.calls,l.cells⟩ := roster.frame
  rw [hf] at hi assigned ⊢
  have own : l.owner raw i=l.team := (roster.atRow i hi).symm.trans assigned
  refine ⟨l.before raw i,l.before_strict raw hi own,?_⟩
  have ordinal := TypedTaskBuilder.global_at l.toLayout raw hi own
  simp only [original,owned,produced,ordinal,Owned.typed,TypedTaskBuilder.augmentedInput]
  exact ⟨by simp [TypedTaskBuilder.Layout.call,Frame.address,Nat.add_comm,Nat.mul_comm],supplemented_packet ..,True.intro⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockProducedHeader
section
/-! # Control and width words retained by the actual supplemental writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellPacket.Supplement.Batch TypedTaskBuilder

variable {w : ℕ} {Site : Type} (l : CellControlRows.Layout) (raw : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (m : Memory w) (room : l.toLayout.Room raw w)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))

include room span

set_option quotPrecheck false

local notation "count" => l.before raw l.cells
local notation "owned" => produced l raw p geom extra
local notation "patched" => written m (fun j => (owned j).cell) count

/-- The native prepass and exterior encoder both load their actual public
controls and the published owned count. The occupied-count word written by
the earlier fragment emitter is outside this list of scalar inputs. -/
theorem produced_headers (a : SignedTaskArena.Layout) (fields : l.toLayout.Fields raw)
    (image : readings m=l.toLayout.published raw) (width : raw (l.frame+30)=w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (frameLow : l.frame+112 ≤ l.sorted ∧ l.frame+112 ≤ l.merged)
    (controlLo : l.frame+112 ≤ l.control) (controlHi : l.control+37 ≤ l.calls ∧ l.control+37 ≤ l.tasks)
    (ctrlSorted : l.control+37 ≤ l.sorted ∨ l.sorted+l.padded ≤ l.control)
    (ctrlMerged : l.control+37 ≤ l.merged ∨ l.merged+l.cells ≤ l.control) :
    let sl := SparseExterior.batchLayout a l.frame l.control count
    readings m (l.frame+92)=l.control ∧ readings m (l.frame+89)=sl.tasks ∧ readings m (l.frame+90)=count ∧
    readings m (l.control+11)=l.four ∧ sl.Loaded (readings patched) ∧ readings patched (l.frame+30)=w := by
  intro sl
  let patch : SignedTaskArena.SparsePatch (w:=w) Site l raw := ⟨m,p,geom,extra,room,image,span⟩
  have frameRead (j : ℕ) (hj : j<112) (ne : j≠90) : readings m (l.frame+j)=raw (l.frame+j) := by
    rw [image]; exact l.toLayout.published_field raw room ne hj
  have frameSame (j : ℕ) (hj : j<112) : readings patched (l.frame+j)=readings m (l.frame+j) :=
    patch.preserved (l.frame+j) (.inl (by omega)) (.inl (by omega))
  have ctrlRead (j : ℕ) (hj : j<37) : readings m (l.control+j)=raw (l.control+j) := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : l.control+j≠l.frame+90)]
    apply l.toLayout.image_outside raw _ le_rfl
    rintro (ha|⟨c,_,ha⟩|ha)
    · change l.tasks ≤ l.control+j ∧ _ at ha; omega
    · change l.control+j=l.calls+3*c at ha; omega
    · change l.control+j=l.frame+90 at ha; omega
  have ctrlSame (j : ℕ) (hj : j<37) : readings patched (l.control+j)=readings m (l.control+j) :=
    patch.preserved (l.control+j)
      (ctrlSorted.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
      (ctrlMerged.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
  have get (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : readings patched (l.control+j)=a.controls j := by
    have lt : j<37 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
    exact (ctrlSame j lt).trans ((ctrlRead j lt).trans (controller j hj))
  obtain ⟨_,_,_,_,_,_,taskBase,pointer⟩ := fields.outer
  have ptr := (frameRead 92 (by decide) (by decide)).trans pointer
  have tab : readings m (l.frame+89)=sl.tasks := (frameRead 89 (by decide) (by decide)).trans (taskBase.trans table)
  have num : readings m (l.frame+90)=count := by rw [image]; exact Function.update_self ..
  refine ⟨ptr,tab,num,(ctrlRead 11 (by decide)).trans ((controller 11 (by decide)).trans four.symm),?_,
    (frameSame 30 (by decide)).trans ((frameRead 30 (by decide) (by decide)).trans width)⟩
  exact ⟨(frameSame 90 (by decide)).trans num,(frameSame 89 (by decide)).trans tab,(frameSame 92 (by decide)).trans ptr,
    get 17 (by decide),get 31 (by decide),get 32 (by decide),get 34 (by decide),get 35 (by decide),get 36 (by decide)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockProducedInput
section
/-! # The private preparation source of the native owned-row producer

Each compact row indexes the original host cell chosen by the native owner
scan. The real report and sidecar sections give the supplemental input,
the occupied span and tail arrays give the encoder input, and the actual
fixed arenas give the later typed and call allocations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local notation "count" => l.before raw l.cells
local notation "src" => produced l raw p geom extra
local notation "merge" => (fun i => (src i).cell)
local notation "patched" => written m merge count
local notation "old" => (fun i => (src i).typed)
local notation "os" => (fun i => cells (globalCell l.toLayout raw i))
local notation "sl" => SparseExterior.batchLayout a l.frame l.control count
local notation "tasks" => (fun i => (os i).typed sl (old i))

/-- Register the actual native builder output on the owning team as the source for the three
argument passes. The packed extent and word inequalities concern real arrays
and live intervals. The sparse memory itself is obtained by execution. -/
noncomputable def SparseCallInput.ofOwned (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, l.owner raw c=l.team → (cells c).global=c)
    (extent : ∀ c < l.cells, l.owner raw c=l.team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, l.owner raw c=l.team → (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, l.owner raw c=l.team → (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, l.owner raw c=l.team → ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m := by
  have loaded := produced_headers l raw p geom extra m room span a fields image word table four controller frameLow
    controlLo controlHi ctrlSorted ctrlMerged
  have ptr := loaded.1
  have base := loaded.2.1
  have len := loaded.2.2.1
  have control := loaded.2.2.2.1
  have load := loaded.2.2.2.2.1
  have width := loaded.2.2.2.2.2
  have tableEq : (sl).tasks=l.tasks := table.symm
  have countFit : count≤l.cells := l.before_le raw l.cells
  have bounds := room.frame
  change l.frame+112 < 2^w at bounds
  have tbl := room.tasks
  change l.tasks+7*l.cells < 2^w at tbl
  have taskRoom : (sl).tasks+7*(sl).count ≤ 2^w := by change _+7*count≤_; rw [tableEq]; omega
  have selected (i : ℕ) (hi : i<count) : globalCell l.toLayout raw i<l.cells := (global_spec l.toLayout raw hi).1
  have mine (i : ℕ) (hi : i<count) : l.owner raw (globalCell l.toLayout raw i)=l.team := (global_spec l.toLayout raw hi).2.1
  have numbers (i : ℕ) (hi : i<count) : (os i).global=globalCell l.toLayout raw i := global _ (selected i hi) (mine i hi)
  have ids (i : ℕ) (hi : i<count) : (os i).global<a.fragments.cells := by
    rw [numbers i hi]; change _<a.cube.cells; exact cellCount ▸ selected i hi
  have lengths (i : ℕ) (hi : i<count) := extent _ (selected i hi) (mine i hi)
  have independent := SparseExterior.batch_independent a l.frame l.control count os (countFit.trans reportCount) ids
    (fun i hi => spans _ (selected i hi) (mine i hi)) lengths (fun i hi => tails _ (selected i hi) (mine i hi)) (fun i hi => inputs _ (selected i hi) (mine i hi))
  have distinct : Function.Injective (fun i : Fin count => (os i.val).global) := by
    apply StrictMono.injective
    intro i j lt
    change (os i.val).global<(os j.val).global
    rw [numbers _ i.isLt,numbers _ j.isLt]
    exact global_strict l.toLayout raw lt j.isLt
  have protect := SparseExterior.protected_from_arena a l.frame l.control count os old ids lengths distinct chunkRegion
  have roster := ownerTable_supplemented l raw p geom extra fp fields room image span
    (show l.frame+16≤l.sorted ∧ l.frame+16≤l.merged by omega) callsHigh
  have callPtr : (Frame.ofMemory pub patched).base=a.before.limit := (congrArg Frame.base roster.frame).trans callBase
  have total : (Frame.ofMemory pub patched).count≤a.cube.cells := (congrArg Frame.count roster.frame).le.trans cellCount.le
  have held := SparseExterior.frame_owners_outside a l.frame l.control count os
    (Frame.ofMemory pub patched) ids lengths early callPtr total
  have frameKept := held.1
  have ownerKept := held.2
  have allocation := TypedTaskBuilder.allocated l.toLayout raw room arenas
  have fits (i : ℕ) (hi : i<count) : (tasks i).callRow+2<2^w ∧ (tasks i).cell.Room w := by
    have addr := (arenas.starts i hi).1
    have hc := selected i hi
    have high := room.calls
    change l.calls+3*l.cells<2^w at high
    exact ⟨by rw [addr]; change l.calls+3*(globalCell l.toLayout raw i)+2<_; omega,
      TypedTaskBuilder.task_room l.toLayout raw room arenas hi⟩
  have controls := TypedTaskBuilder.control l.toLayout raw room arenas fp roster.frame
  let logical := TypedTaskBuilder.augmentedInput l.toLayout raw p extra
  apply SparseCallInput.ofNative (n:=n) pub mac s m l.four merge sl os old (fun i => (logical i).directory)
    (fun i => (logical i).privateWires) (fun i => (cells i).field) fp (by change l.frame+92<_; omega)
    (by change readings m (l.frame+92)+11<_; rw [ptr]; omega) len base
    (by change readings m (readings m (l.frame+92)+11)=_; rw [ptr]; exact control) taskRoom
    (by change l.four+4*count≤_; omega)
  · rw [tableEq]; exact fun i hi => ⟨(mergeFields i hi).scalar,(mergeFields i hi).room⟩
  · rw [tableEq]; exact ranges.scanReads
  · exact header
  · exact load
  · exact intervals
  · exact independent
  · exact protect
  · exact width
  · rw [tableEq]; exact ranges.sources m mergeFields
  · intro i hi k hk
    have small : k<112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact frameKept i hi k small
  · exact ownerKept
  · rw [tableEq]; exact allocation
  · exact fits
  · exact controls
  · exact produced_ordinals pub patched l raw cells p geom extra roster
  · exact cap

/-- A full array of bounded sparse sources can also be used by the owned scan. -/
noncomputable def SparseCallInput.ofProduced (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, (cells c).global=c)
    (extent : ∀ c < l.cells, (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m :=
  SparseCallInput.ofOwned pub mac s m a l raw p geom extra cells fp fields room image word header fourRoom table four
    callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted ctrlMerged early
    mergeFields ranges (fun c hc _ => global c hc) (fun c hc _ => extent c hc) (fun c hc _ => spans c hc)
    (fun c hc _ => tails c hc) (fun c hc _ => inputs c hc) intervals chunkRegion arenas cap

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProducedRoster
section
/-! # Occupied task rows on the physical signed sparse argument source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellPacket CellPacket.Supplement.Batch TypedTaskBuilder

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {Site : Type}

/-- The occupied rows and disjoint memory intervals of a native task source.
All equalities specify physical data produced by the builder and sparse writer. -/
structure ProducedRoster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (src : SparseCallInput pub m) : Prop where
  fields : l.toLayout.Fields raw
  room : l.toLayout.Room raw w
  span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3)
  frameLow : l.frame+16≤l.sorted ∧ l.frame+16≤l.merged
  callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls
  merge : src.merge=(fun i => (produced l raw p geom extra i).cell)
  count : src.count=l.before raw l.cells
  layout : src.layout=SparseExterior.batchLayout a l.frame l.control src.count
  globals : ∀ i < src.count, (src.owned i).global<a.fragments.cells
  widths : ∀ i < src.count, (src.owned i).field.bytes.length≤a.fragments.stride
  early : l.frame+112≤a.fragments.external
  /-- Physical starts of the compressed tasks' call, scratch and burst arrays. -/
  taskArena : l.toLayout.Arenas raw w src.tasks

/-- Every source obtained by the native supplemental and compressed-row constructor
has the roster it actually encoded. Compact ordinals are decoded in the original
global order by the task producer. -/
theorem SparseCallInput.ofOwned_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) := by
  refine ⟨fields,room,span,⟨by omega,by omega⟩,callsHigh,rfl,rfl,rfl,?_,?_,early,arenas⟩
  · intro i hi
    have h := (global_spec l.toLayout raw hi).1
    change (cells (globalCell l.toLayout raw i)).global<a.cube.cells
    rw [global _ h (global_spec l.toLayout raw hi).2.1,←cellCount]
    exact h
  · intro i hi
    exact extent _ (global_spec l.toLayout raw hi).1 (global_spec l.toLayout raw hi).2.1

/-- The same compact global ordinals for a fully populated source array. -/
theorem SparseCallInput.ofProduced_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofProduced (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) :=
  SparseCallInput.ofOwned_roster a l raw p geom extra cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryScheduleBudget
section
/-! # Sparse arrays throughout the calibrated history of the actual bottom grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual reserved rectangle at the boundary below outer level t. -/
noncomputable def boundary (start t : ℕ) : Shape :=
  epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t

/-- Both boundaries and every input subdivision fit the processor address range. -/
theorem eventually_boundaries {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs s.τ n
      (∀ t ≤ T, (boundary S start t).volume V ≤ r*n) ∧
      ∀ t < T, ((boundary S start t).subdivide (interiors S)).volume V ≤ r*n := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gr : (s.τ:ℝ)*Real.logb 2 g ≤ (s.α:ℝ)/10 := s.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have all := eventually_rectangle_range s.alpha_small hτ.le hg gr (dirs+3)
  filter_upwards [all, eventually_grid_volume (Cube D) dirs, eventually_ranges S s (fun _ => 0) (fun _ => 0)]
    with n hmax hbottom hrange
  intro r hr start V T
  have hs := (hrange r hr).1
  have cap : g^T*(bottom (D := D) start).volume V ≤ r*n := hmax r _ (hbottom r hr)
  constructor
  · intro t ht
    exact (epochRows_le e S.positiveFanIn _ _ V _ _ hs (bottom (D := D) start) t).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht)).trans cap)
  · intro t ht
    let sub := (boundary S start t).subdivide (interiors S)
    have bound : (sub.parallel S.fanIn).volume V ≤ g^T*(bottom (D:=D) start).volume V :=
      joinedRows_le e S.positiveFanIn _ _ V _ _ hs _ ht S.rounds_pos
    have hsite := Nat.le_mul_of_pos_left sub.sites S.positiveFanIn
    have hedge := Nat.le_mul_of_pos_left sub.edges S.positiveFanIn
    have mono : sub.volume V ≤ (sub.parallel S.fanIn).volume V := by
      dsimp only [Shape.volume,Shape.parallel]
      omega
    exact mono.trans (bound.trans cap)

/-- On the fixed site schedule the actual calibrated copy and rectangular
growth rates pay for the entire accepted-word circuit and all of its count
pins, including every boundary pass and every repeated bottom input. -/
theorem eventually_schedule_history {a x : ℕ} (s : EpochScales S a x) (C exponent Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps S.fanIn S.rounds (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (S.fanIn^S.rounds) × O t) (Fin (S.fanIn^S.rounds) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (S.fanIn^S.rounds) × O t) ⊕ W t S.rounds) (O (t+1))),
        RectangleWork e (interiors S) V (logWidth r n) C exponent (seedCount S start) (bottom (D:=D) start) f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (S.fanIn^S.rounds) f T)).size +
          Fintype.card (Slot (S.fanIn^S.rounds) (fun t => Slot S.fanIn (G t) S.rounds) T) : ℕ) : ℝ) <
          r*(n:ℝ)^(92/100:ℝ) := by
  have hτ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have growth := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  have ht : (s.τ:ℝ)*Real.logb 2 (S.fanIn^S.rounds : ℕ) ≤ (s.α:ℝ) :=
    copies.trans (by linarith [show 0 < (s.α:ℝ) by exact_mod_cast s.alpha_pos])
  obtain ⟨ω,hω,work⟩ := eventually_rectangular_history_92 e (interiors S) (bins S) C exponent Q
    s.alpha_small hτ s.tau_small S.positiveFanIn ht growth
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  refine ⟨ω,hω,?_⟩
  filter_upwards [work (dirs+3) (by positivity),eventually_grid_volume (Cube D) dirs,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n bound bottomBound ranges
  intro r hr hr' T start V
  exact bound r hr hr' V (seedCount S start) (bottom (D:=D) start) (ranges r hr).1 (bottomBound r hr)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end
