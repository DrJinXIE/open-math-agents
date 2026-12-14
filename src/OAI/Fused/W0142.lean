-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0126
import OAI.Fused.W0125
import OAI.Fused.W0130
import OAI.Fused.W0122
import OAI.Fused.W0124
import OAI.Fused.W0121
import OAI.Fused.W0106
import OAI.Computability.BorderVNP.DiagonalSignedReferenceFrame
import OAI.Fused.W0084
import OAI.Fused.W0118
import OAI.Fused.W0038
import OAI.Fused.B0364
import OAI.Fused.W0080
import OAI.Fused.W0077
import OAI.Fused.W0092
import OAI.Fused.W0127b

-- SOURCE OAI.Computability.BorderVNP.DiagonalForwardReachedReportCells
section
/-! # The sparse source on a returning jointly prepared team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1200000 in
/-- Transfer the authentic row, report bank and ownership record from the actual
typed construction into the private generator on the same prefix. -/
theorem SparseEmission.source_at_reached {u v k description : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (facts : ReachedReportCells (n:=n) e patch row description) (address : patch.built=(stages).2.1.val.2.2) :
    ∃ native : PinStart.SparseSource id U p, native.logicalAt=logical ∧
      native.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source ∧
      native.source.count=num ∧ native.source.owned=os ∧ native.source.tasks=task ∧
      (∀ i : Fin num, native.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) := by
  obtain ⟨arg,decoded,inputs,bytes,roster,len,owners,tasks,here,_⟩ :=
    e.signed_call_input mac bank patch row place geo limit fp word controls taskFields facts.ownerOrder facts.rank
      facts.publicEnd facts.geometry description facts.originals facts.sup facts.stored facts.sizes facts.paid
  let saved := fun (m : Memory w) (a : SparseCallInput pub m) =>
    a.count=num ∧ a.owned=os ∧ a.tasks=task ∧ ∀ i : Fin num, a.owned i.val=(row i).owned (fit:=fit) (cells:=cells)
  exact PinStart.source_of_recorded_launch id U p address arg decoded _ _ inputs bytes a R raw patch.placed patch.geometry
    patch.extra roster saved ⟨len,owners,tasks,here⟩

end RoutingISA.FragmentRows

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena FragmentRows CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {T n w dim b h K symbols : ℕ} (id : TableEntry dim b h K symbols → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    (a : SignedTaskArena.Layout) {qin qgu qg team offsets ctl live ports : ℕ} {Site : Type}
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "V" => visits id U p
local notation3 (prettyPrint := false) "s" => (V).reports.val.2.1
local notation3 (prettyPrint := false) "m" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "mem" => readings m
local notation3 (prettyPrint := false) "head" => readings pub 0
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head mem
local notation3 (prettyPrint := false) "R" => a.controlRows team head offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac s m).symm (V).arguments

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3200000 in
/-- The forward source and roster use exactly the emitter, compact typed return and rows
that construct the bare report inverse. The check applies before any private-cell result. -/
theorem source_of_reached_reports (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w qin qgu qg<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team)) (description : ℕ)
    (saved : (e : SparseEmission a f m fit cellCount.symm) → SparsePatch (w:=w) Site (R) (readings e.output) →
      (data : ℕ → ℕ → Bool) → ((i : Fin ((R).before (readings e.output) (R).cells)) → SparseCell a f m data i.val) → Prop)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ patch : SparsePatch (w:=w) Site (R) (readings e.output), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (row : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch row description ∧ saved e patch data row) :
    ∃ (e : SparseEmission a f m fit cellCount.symm), e.bank=(parts).1.val.2.1 ∧ e.output=(parts).1.val.2.2 ∧
      ∃ patch : SparsePatch (w:=w) Site (R) (readings e.output), patch.built=(parts).2.1.val.2.2 ∧
      ∃ (data : ℕ → ℕ → Bool) (row : (i : Fin ((R).before (readings e.output) (R).cells)) →
          SparseCell a f m data i.val) (native : SparseSource id U p),
        let field := e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) row
        let ordinal := globalCell (R).toLayout (readings e.output)
        let inputs := Batch.produced (R) (readings e.output) patch.placed patch.geometry patch.extra
        let layout := batchLayout a head ctl ((R).before (readings e.output) (R).cells)
        let logical := fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field
        ReachedReportCells (n:=n) e patch row description ∧ saved e patch data row ∧ native.logicalAt=logical ∧
        native.bytesAt=(fun c => Packet.input (logical c).directory (logical c).privateWires (field c).field.bytes) ∧
        ProducedRoster a (R) (readings e.output) patch.placed patch.geometry patch.extra native.source ∧
        native.source.count=(R).before (readings e.output) (R).cells ∧
        native.source.owned=(fun i => field (ordinal i)) ∧
        native.source.tasks=(fun i => (field (ordinal i)).typed layout (inputs i).typed) ∧
        (∀ i, native.source.owned i.val=(row i).owned (fit:=fit) (cells:=cellCount.symm)) := by
  have order := a.sparse_order place.cells
  have low := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,hb,hm⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl low cables raw cellCount high
    (parts).1.property
  let next : Returns TypedTaskBuilder.program pub mac e.bank e.output :=
    ⟨(parts).2.1.val,by simpa only [hb,hm] using (parts).2.1.property⟩
  have fields := e.task_fields ptr place outer calls tasks words
  have room := e.task_room_owned (team:=team) ptr place geometry high
  obtain ⟨_,_,_,typed,_,image⟩ := TypedTaskBuilder.program_run pub mac e.bank e.output (R).toLayout rfl fields room
  have imageAt := (congrArg readings (next.property.unique_of_deterministic (by decide) typed).2.2).trans image
  obtain ⟨patch,built,data,row,facts,tracked⟩ := reached (parts).1 e hb hm next imageAt
  obtain ⟨native,logical,bytes,roster,count,owners,taskRows,owned⟩ := SparseEmission.source_at_reached id U p e patch row
    place geo high rfl word words fields facts built
  exact ⟨e,hb,hm,patch,built,data,row,native,facts,tracked,logical,bytes,roster,count,owners,taskRows,owned⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeInputAt
section
/-! # The actual sparse input and its original reported cells on one prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
/-- The single input issued by this returned sparse builder. Its logical
graph, transferred bytes and compact ordinals refer to the same actual
pre-call prefix, before any private evaluator acceptance. -/
structure SparseEmission.NativeInputAt (description : ℕ) where
  /-- Selected argument source at the physical call memory. -/
  native : PinStart.SparseSource id U p
  /-- The emitted typed array ends at the actual recorded builder return. -/
  address : patch.built=(stages).2.1.val.2.2
  /-- Verified physical geometry, ordering and payload bounds on this patch. -/
  facts : ReachedReportCells (n:=n) e patch row description
  /-- The compact directory is obtained from the actual cell order. -/
  roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source
  count : native.source.count=num
  owned : native.source.owned=os
  tasks : native.source.tasks=task
  /-- Global logical cell before dispatch compaction. -/
  logicalAt : native.logicalAt=logical
  /-- Packed original bit payload in the emitted sparse directory. -/
  bytesAt : native.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)
  /-- The private dispatcher materializes the same graph and bytes. -/
  generated : ∃ out : Evaluator.GeneratedCells SparseExterior.driver n pub p.2.val.2.2,
    out.cell=native.logicalAt ∧ out.payload=native.bytesAt

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
/-- Read the selected issued source directly from the real producer and its
end address, retaining both the compact and uncompressed representations. -/
noncomputable def SparseEmission.nativeInputAt {u v k description : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (facts : ReachedReportCells (n:=n) e patch row description) (address : patch.built=(stages).2.1.val.2.2) :
    SparseEmission.NativeInputAt id U p e patch row description := by
  classical
  let selected := e.source_at_reached id U p patch row place geo limit fp word controls taskFields facts address
  let native := selected.choose
  obtain ⟨logicalRows,packedRows,roster,counted,owned,taskRows,_⟩ := selected.choose_spec
  exact ⟨native,address,facts,roster,counted,owned,taskRows,logicalRows,packedRows,native.generated id U⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedRosterOnVisits
section
/-! # The funded roster on the actual sparse argument visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

local notation3 (prettyPrint := false) "R" => a.controlRows team frame offsets ctl live ports
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)

/-- Read the roster and the call input from the same funded launch after
identifying the physical memory at the end of fragment generation. -/
theorem SparseEmission.NativeInputAt.rosterOnVisits {description : ℕ}
    (launch : SparseEmission.NativeInputAt id U p e patch row description)
    (atMemory : e.output=(stages).1.val.2.2) :
    ProducedRoster a R (readings (stages).1.val.2.2) patch.placed patch.geometry patch.extra launch.native.source :=
  congrArg (fun mem : Memory w =>
    ProducedRoster a R (readings mem) patch.placed patch.geometry patch.extra launch.native.source) atMemory ▸ launch.roster

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSavedPlacement
section
/-! # Retaining the same sparse source's public placement on a booted calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in

open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History.Native

/-- Reveal the original returned geometric shape, added records, and field of
the exact launched native source. These are held for the original cell-bank
readback, on the same emitter used to certify each owned private call. -/
theorem SparseEmission.NativeInputAt.savedPlacement {description tags cellsN : ℕ}
    {directory : BorderVNP.CellPacketGeometry.SiteWords.Directory (Fin tags) Site (cellsN+1)} (launch : SparseEmission.NativeInputAt id U p e patch row description)
    (shape : ∃ pl : Fin (cellsN+1) → Placed Site, TypedBatch.SourceShape pl directory ∧ patch.placed=BorderVNP.CellPacketGeometry.History.Native.Terminal.placeAt pl) :
    ∃ (pl : Fin (cellsN+1) → Placed Site) (extra : ℕ → List Record) (view : ℕ → SparseExterior.Field),
      TypedBatch.SourceShape pl directory ∧ launch.native.logicalAt =
        fun c => SparseExterior.logicalCell (BorderVNP.CellPacketGeometry.History.Native.Terminal.placeAt pl c) (extra c) (view c) := by
  obtain ⟨pl,emitted,atOrdinal⟩ := shape
  refine ⟨pl,patch.extra,fun c => (field c).field,emitted,?_⟩
  rw [←atOrdinal]
  exact launch.logicalAt

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSewnProgramLoad
section
/-! # The private sorted cell load on the selected signed exterior wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited Inherited.WorkWords PhysicalEpochs CellAddresses
open BorderVNP.Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)

local notation "state" => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" => Pack.layout (flattenPack T (EnrichedOuter.State.pack state))
local notation "sewn" => enrichedSewnLayout G axes gridDepth order position count M bottom installed q
local notation "adapt" => enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q

local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth

/-- All immutable row words, guard nodes, factor visits, private work and the
new sewn incidences in this region fit in a fixed multiple of the original
pre-sew region. The fixed multiple includes the new interval guards. -/
theorem enrichedSewn_programLoad (short : block ≤ link) (old : Site.Programs network)
    (test : (network).Site → Prop) :
    let pr := adapt old
    localRecords sewn true pr.fullFields.prior pr.fullFields.payload test ≤
      1042*localRecords network true old.fullFields.prior old.fullFields.payload test := by
  intro pr
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  let data : RecordData (state).pack.layout := ⟨old.fullFields.prior,old.fullFields.payload⟩
  have stage := SewnField.sewnPrograms_region network lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state).rows.edge oldPort
    (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp (state).rows.edge) finProdFinEquiv.toEmbedding old test
  have geom := enrichedSewn_records G axes gridDepth order position count M bottom installed hp.block short q true data test
  have inc := region_amount_le network old.fullFields.prior old.fullFields.payload (incoming network)
    (fun v => wireCapacity_le network id v _ _) test
  change localRecords sewn true pr.fullFields.prior pr.fullFields.payload test ≤
    localRecords sewn true old.fullFields.prior old.fullFields.payload test+1035*testedWidth (incoming network) test at stage
  change localRecords sewn true old.fullFields.prior old.fullFields.payload test ≤
    7*localRecords network true old.fullFields.prior old.fullFields.payload test at geom
  exact stage.trans ((Nat.add_le_add geom (Nat.mul_le_mul_left 1035 inc)).trans_eq (by ring))

/-- Both pre- and post-expansion local quantities of the selected cell are
charged against the same propagated mass as the actual signed seed. -/
theorem enrichedSewn_programTile {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (base : Site.Programs bottom.val.pack.layout)
    (B : ℕ) (cap : SiteCap bottom.val.route base.fullFields true B) (short : block ≤ link)
    (c : C) (ex : Bool) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    let pr := adapt (M.terminalPrivatePrograms rows number bottom base q)
    localRecords sewn ex pr.fullFields.prior pr.fullFields.payload (fun v => cell v=c) ≤
      1042*(S.publicProgramFactor^T*B) := by
  intro cell pr
  let old := M.terminalPrivatePrograms rows number bottom base q
  have before := M.terminalPrivatePrograms_fullCap rows number bottom base true B cap q
  have tile : localRecords network true old.fullFields.prior old.fullFields.payload (fun v => cell v=c) ≤
      S.publicProgramFactor^T*B := by
    have eq : (fun v : (network).Site => cell v=c) = fun v => reduceMove (depth S start T) ((state).route.origin v)=code.symm c := by
      funext v
      exact propext code.eq_symm_apply.symm
    rw [eq]
    exact (Nat.le_add_left _ 1).trans (before (code.symm c))
  exact (localRecords_le_true sewn ex pr.fullFields.prior pr.fullFields.payload _).trans
    ((enrichedSewn_programLoad G axes gridDepth order position count M bottom installed oldPort hp q short old _).trans
      (Nat.mul_le_mul_left 1042 tile))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSewnSourceNumbers
section
/-! # Compiled signed cell loads and marked operand bounds on one concrete seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open InheritedBank

/-- Use the original verifier's own two site accounts. The same installed
program supplies both load bounds, and one global numeric limit bounds every
marked operand without charging an unoccupied private interval. -/
theorem signedSewn_sourceNumbers (hm : 0 < m) (dB : ℕ) (q : (packHistory
    (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    {Cells : Type} (cellID : (Cube D → Deck (depth S (d+1) T+1)) ≃ Cells)
    (short : inputBlockWidth r n axes d ≤ link) :
    let degree := Fintype.card (Direction axes)
    let cap₀ := seedBoxCapacity n r axes d degree
    let mass := baseMass degree cap₀ (seedChannelWidth n r axes d) copies dB
    let L := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := max (max 2 (max copies cap₀)) (max (coeff*(L+1)) (max 1 (15*L)))
    let state := ((packHistory leaf C.machine.epoch T).term q).val
    let cell := fun v => cellID (reduceMove (depth S (d+1) T) (state.route.origin v))
    let N := enrichedSewnLayout real axes d order pos count C.machine leaf placed q
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q)
    (∀ c ex, localRecords N ex pr.fullFields.prior pr.fullFields.payload (fun v => cell v=c) ≤ 1042*L) ∧
      (∀ v, (pr v).program.ScalarBound Z) := by
  intro degree cap₀ mass L coeff Z state cell N pr
  have full := (wiredSeedStatePrograms_bounds S W pos tag sites edges ports copies table words dB).2.1
  have bank : SiteCap (leaf).val.route (src).bankFields true mass := by
    intro tile
    have cap' := bankRecords_le (leaf).val.pack.layout src (src).fullFields true
      (fun v => ⟨(src v).program.publicNodes_le_staticNodes,le_rfl⟩)
      (fun v => reduceMove (depth S (d+1) 0) ((leaf).val.route.origin v) = tile)
    exact (Nat.add_le_add_left cap' 1).trans (full tile)
  constructor
  · exact enrichedSewn_programTile real axes d order pos count C.machine leaf placed lastPorts hp q cellID
      dir number src mass full short
  · have sizes := enrichedSewn_address_capacity real axes d order pos count C.machine leaf placed lastPorts hp q
      dir number src cellID mass bank
    intro v tagWord inSet
    have num := signedSewn_markedWords W pos tag sites edges ports table C words good seeds ids number real count hp placed
      hm mass bank q v tagWord inSet
    have size : (pr v).program.size ≤ 15*L := sizes.2 v
    change tagWord.2 ≤ max (max (max 2 (max copies cap₀)) (coeff*(L+1))) (max 1 (pr v).program.size) at num
    change tagWord.2 ≤ max (max 2 (max copies cap₀)) (max (coeff*(L+1)) (max 1 (15*L)))
    omega

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointWriterProfile
section
/-! # The reference writer on the physical profile of a joint signed return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open Routing RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally
open private schedule_native from OAI.Fused.W0018a

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} {header : List Bool} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {pin : Fin d → Bool}
variable {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w} {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w} {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (x : HeaderExterior wire header) {hardware : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (B : ∀ u, BootedPinStart SparseExterior.driver G (pub x) hardware args pin x.val u)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
variable (a : PinStart.JointPrefix id (fun i => (B i).start))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
variable (installed : ∀ u, mac x u=install SparseExterior.driver n (B u).start.routines)
    (start : ∀ u, (reg x u,mem x u)=((B u).pins (a u).1).val.2)

include installed start in
/-- On its own substituted pins, the chronological joint return executes the
frame's silent schedule with exactly the same trace, registers, and memory. -/
theorem PreparationFrame.jointProfile (u : Fin (R+1)) :
    (F.schedule x u).val=(vst(u)).profile.val := by
  let actual : Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (reg x u) (mem x u) :=
    ⟨(vst(u)).profile.val,by
      have regs : reg x u=((B u).pins (a u).1).val.2.1 := congrArg Prod.fst (start u)
      have ram : mem x u=((B u).pins (a u).1).val.2.2 := congrArg Prod.snd (start u)
      rw [installed u,regs,ram]
      exact (vst(u)).profile.property⟩
  exact congrArg Subtype.val (SignedPrep.return_eq_of_empty (pub x u) (mac x u) (schedule_native ..)
    (F.schedule x u) actual (F.empty x u))

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ y u, Returns epochPlacement (pub y u) (mac y u) (reg y u) (mem y u)}
    {published : ∀ y u, Returns Packing.Directory.ISA.program (pub y u) (mac y u)
      (epoch y u).val.2.1 (epoch y u).val.2.2}
    {endReg : HeaderExterior wire header → Fin (R+1) → Bank w} {out : HeaderExterior wire header → Fin (R+1) → Memory w}
    {events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ y u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub y u) (mac y u)
      (published y u).val.2.1 (published y u).val.2.2 (events y u) (endReg y u) (out y u)}
    (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "shared" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries

include chosen installed start in
/-- The reference frame's physical table is ready on the actual memory seen
by every team in this joint prefix. Its emitted shared words come from the
original writer, with the same records and source pointers. -/
theorem PreparationFrame.WriterProjection.jointInitialized :
    SharedRoutePrepared G pin x.val wire D pp lp owner ar.cellBank ar.cellStride tab row (pub x)
      (fun u => (vst(u)).profile.val.2.2) dst ib hb sb guess ∧
    ∀ u, (vst(u)).profile.val.2=(endReg x u,out x u) ∧
      (shared).Emitted (readings (W x u).sharedInput) (readings (vst(u)).profile.val.2.2) := by
  have profile := F.jointProfile x B id a installed start
  have memory := funext fun u => congrArg (fun z => z.2.2) (profile u)
  constructor
  · simpa only [chosen.directory,chosen.privatePairs,chosen.livePairs,chosen.owned,chosen.origin,chosen.stride,
      chosen.table,chosen.slot,chosen.destination,chosen.input,chosen.column,chosen.reference,chosen.guesses,memory]
      using F.initialized x
  · intro u
    constructor
    · rw [←profile u,chosen.stages]
      rfl
    · simpa only [chosen.shared,chosen.image,profile] using F.emitted x u

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCompiledSeedPathUse
section
/-! # Chronological operand values of the compiled, exterior-sewn verifier

A passing original site's recorded operand is evaluated on its own cube-path
endpoint. Its authentic birth-bank interval supplies the ordered incidence lanes
at the original grouped grid, including the same row-major leaf and copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP Site.Lineage
open Diagonal.ExternalSew.RowTrace EnrichedOuter EnrichedOuter.Boundary BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
local notation3 (prettyPrint := false) "ok₀" => EnrichedOuter.Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*inputBlockWidth r (k+1) axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf₀" => seedMember (G := G₀) (order := order) (copies := copies) (budget := budget) S position table words good
local notation "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local notation "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local notation "grid₀" => seedBundle G₀ axes d order position copies
local notation "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D := D) d))
local notation "dir₀" => C.privateSiteRows key₀ seeds
local notation "port₀" => privatePorts S key₀
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "src₀" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf₀ rfl
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (seedState S (tapeTemplate p fit pins) d order position copies table words) good) C.machine.epoch T).Index) (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
local notation3 (prettyPrint := false) "state₀" => ((packHistory (Pack := Admissible ok₀) (K := fan S) leaf₀ C.machine.epoch T).term q).val
local notation "last₀" => C.machine.terminalPrivatePrograms dir₀ number leaf₀ prog₀ q
local notation "net₀" => EnrichedTape.network p fit position free count C.machine leaf₀ rfl q
local notation "prog₁" => enrichedSewnPrograms G₁ axes d order position count C.machine leaf₀ rfl
  (Flat.portRows T (port₀ T)) hp q last₀
/-- Use the row-major nested team enumeration of the terminal tagged replay. -/
noncomputable local instance compiledSeedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local notation "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local notation3 (prettyPrint := false) "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local notation "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell] {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Cell}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))

open EnrichedTape DiagonalTallyCellReports Site.Programs
attribute [local instance] WiredWitness.reportDeckEq

variable {N : ℕ} (origin : Fin N ≃ Fin ((fan S)^T) × (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
    {cellsN : ℕ} (owner : Fin N → Fin cellsN) (team : Fin cellsN → ℕ) (current : ℕ)
    {l : ReportLayout} (reports : List (ReportCell l)) (cells : Fin reports.length ≃ {c : Fin cellsN // team c = current})
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code siteID edgeID portID chan₀ group₀ boxSlot offset physical
variable (grouped : ∀ i : Fin reports.length, reports[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
  (W.retainedBundle (copies := copies) position origin code siteID edgeID portID
    (groupedGridRows (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).edge
    (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d))).toEmbedding boxSlot offset physical))
local notation3 (prettyPrint := false) "source₀" => W.reportUseEquiv position origin code siteID edgeID portID start₀ bundle₀ (fun _ => rfl)
  owner team current reports cells grouped (fun _ => rfl)
local notation "tag₀" => tags p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z

private theorem cast_power_owner {D exp : ℕ} {P Team Param Gadget : Type}
    [Fintype Team] [Fintype Param] {pb : P → ℕ} {N M : Network D P pb} (he : N=M)
    (t : Tracked Team Param Gadget exp N) (w0 : PowerSlot Team Param exp) :
    (t.castLayout he).words.site w0 = Eq.mp (congrArg Network.Site he) (t.words.site w0) := by
  subst M
  rfl

/-- The private receipt at a particular live vertex, in the native
directory's original sparse edge and grouped-port numbering. -/
def Compiled.sourceRecordAt (l : ReportLayout) (j : Fin N) (v : (net₀).Site) : Prop :=
  let pr := prog₁ v
  let x := atPathHost net₀ slot path bank v
  let seen := inputWords net₀ edges₁ ports₁ v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast pr.size
  ∃ work : Fin pr.birth.work → Bool, Nonempty (W.CheckedBirthData position code siteID edgeID portID chan₀ group₀
    (origin j).2 (physical j) (boxSlot j) (offset j) (z (origin j).1) l (bits work (pr.retention.readInput seen)))

local notation3 (prettyPrint := false) "record₀" => C.sourceRecordAt p fit W position code siteID edgeID portID table
  words good seeds number free count hp q z slot path bank origin boxSlot offset physical

/-- The chronological source carries real guard and report observations on the
original checker work followed by the input restored at its actual compiled host. -/
def Compiled.PassingSeedAt (l : ReportLayout) (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) : Prop :=
  let mark := W.sidecarEquiv position code siteID edgeID portID (origin j).2 (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let v := (terminal₀).words.site w0
  record₀ l j v

/-- A single observed original vertex suffices for every one of its marked
copies. The selected history preserves the mark's original owner. -/
theorem Compiled.passingSeedAt_of_source (j : Fin N) (atHost : record₀ l j ((enrichedOuterHosts C.machine leaf₀ q).site ⟨(origin j).1,(origin j).2⟩))
    (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
    C.PassingSeedAt p fit W position code siteID edgeID portID table words good seeds number free count
      y hy pos hp q z slot path bank origin boxSlot offset physical l j h i := by
  let mark := W.sidecarEquiv position code siteID edgeID portID (origin j).2 (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let idx := portEquiv (fan S) (Fin copies × Unit) T
  have hi : idx w0.1 = ((origin j).1,i,()) := idx.apply_symm_apply _
  let seed : Tracked Unit (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) (W.seedGrid position) :=
    ⟨W.seedTags position (z (origin j).1 i),W.seedWords position (z (origin j).1 i)⟩
  have hc : (src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2) = (origin j).2 := by
    rw [hi]
    exact (cast_power_owner (W.seedGrid_eq position) seed ((),mark.val)).trans mark.property
  have dest := EnrichedOuterReplay.terminal_power_site y hy pos C.machine leaf₀ src₀ q z w0
  change (terminal₀).words.site w0 = (enrichedOuterHosts C.machine leaf₀ q).site
    ⟨(idx w0.1).1,(src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2)⟩ at dest
  rw [hc,hi] at dest
  exact (congrArg (record₀ l j) dest).mpr atHost

private theorem read_same_address {actual expected : ℕ → Bool} {a b : ℕ} (same : a=b) (j : ℕ)
    (read : actual (b+j)=expected (b+j)) : actual (a+j)=expected (a+j) := same.symm ▸ read

/-- The observed physical birth record at this current copy supplies all the
original incidence lanes on precisely the selected cube endpoint. -/
theorem Compiled.wiredSeed_sourceObserved (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies)
    (passing : C.PassingSeedAt p fit W position code siteID edgeID portID table words good seeds number free count
      y hy pos hp q z slot path bank origin boxSlot offset physical l j h i) :
    ∃ source : W.PassingSeedSource position code siteID edgeID portID chan₀ group₀ (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank
        origin code siteID edgeID portID chan₀ group₀ boxSlot offset physical j h i source := by
  let tile := (origin j).2
  let mark := W.sidecarEquiv position code siteID edgeID portID tile (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let idx := portEquiv (fan S) (Fin copies × Unit) T
  have hi : idx w0.1 = ((origin j).1,i,()) := idx.apply_symm_apply _
  let seed : Tracked Unit (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) (W.seedGrid position) :=
    ⟨W.seedTags position (z (origin j).1 i),W.seedWords position (z (origin j).1 i)⟩
  have hc : (src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2) = tile := by
    rw [hi]
    exact (cast_power_owner (W.seedGrid_eq position) seed ((),mark.val)).trans mark.property
  obtain ⟨work,⟨data⟩⟩ := passing
  refine ⟨data.passingSource,?_⟩
  have shape := C.wiredSeed_path_birthShape p fit W position code siteID edgeID portID table words good seeds number free
    count y hy pos hp q z w0
  have hw := shape.1.trans (congrArg (fun c => copies*(W.seedSlab position code siteID edgeID portID c).stride) hc)
  have hi' := shape.2.trans (congrArg (incoming grid₀) hc)
  have actual := C.wiredSeed_path_birthSuffix p fit W position code siteID edgeID portID table words good seeds number free
    count y hy pos hp q z slot path bank w0 work data.passingSource.birthBank
    (fun f => read_same_address hw f.val (data.passingSource_input (Fin.cast hi' f)))
  change ∀ f : Fin (incoming grid₀ ((src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2))), _ at actual
  rw [hc] at actual
  exact actual

include grouped in
/-- On genuine passing original sites, the emitted numerical operand uses
the exact parameter, place, and power bit of the terminal compiled cube path.
The real birth checks and cell report windows supply all input-lane equalities. -/
theorem Compiled.wiredSeed_occurrencePair (passing : ∀ j h i, C.PassingSeedAt p fit W position code siteID edgeID portID
    table words good seeds number free count y hy pos hp q z slot path bank origin boxSlot offset physical l j h i)
    (u : UseOccurrence reports) :
    let a := source₀ u
    let w0 := reportPathSlot (fan S) T a.2.val.1 a.1 a.2.val.2
    occurrencePair reports u = (code a.2.val.2.1, if (tag₀).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 then 2^a.2.val.2.2.val else 0) := by
  refine occurrencePair_pathUse p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank origin code
    siteID edgeID portID chan₀ group₀ boxSlot offset physical owner team current reports cells grouped ?_ u
  intro j h i
  exact C.wiredSeed_sourceObserved p fit W position code siteID edgeID portID table words good seeds number
    free count y hy pos hp q z slot path bank origin boxSlot offset physical j h i (passing j h i)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenNumberedSeedObserved
section
/-! # All copied parameter observations on one frozen numbered history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP Site.Lineage
open Diagonal.ExternalSew.RowTrace EnrichedOuter EnrichedOuter.Boundary BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
local notation3 (prettyPrint := false) "ok₀" => EnrichedOuter.Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*inputBlockWidth r (k+1) axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf₀" => seedMember (G := G₀) (order := order) (copies := copies) (budget := budget) S position table words good
local notation "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local notation "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local notation "grid₀" => seedBundle G₀ axes d order position copies
local notation "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D := D) d))
local notation "dir₀" => C.privateSiteRows key₀ seeds
local notation "port₀" => privatePorts S key₀
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "src₀" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf₀ rfl
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (seedState S (tapeTemplate p fit pins) d order position copies table words) good) C.machine.epoch T).Index) (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
local notation3 (prettyPrint := false) "state₀" => ((packHistory (Pack := Admissible ok₀) (K := fan S) leaf₀ C.machine.epoch T).term q).val
local notation "last₀" => C.machine.terminalPrivatePrograms dir₀ number leaf₀ prog₀ q
local notation "net₀" => EnrichedTape.network p fit position free count C.machine leaf₀ rfl q
local notation "prog₁" => enrichedSewnPrograms G₁ axes d order position count C.machine leaf₀ rfl
  (Flat.portRows T (port₀ T)) hp q last₀
/-- Use the row-major nested team enumeration of the terminal tagged replay. -/
noncomputable local instance frozenNumberedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local notation "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local notation3 (prettyPrint := false) "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local notation "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs cells : ℕ} {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Fin cells}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))


open EnrichedTape DiagonalTallyCellReports
attribute [local instance] WiredWitness.reportDeckEq

/-- The actual report record at each original retained host certifies all
parameter-place observations of the numbered ledger on this same path. -/
theorem Compiled.frozenNumberedSeedObserved {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters)
    {N : ℕ} (origin : Fin N ≃ Fin ((fan S)^T) × (Fin axes → Deck (d+2))) (boxSlot offset : Fin N → ℕ)
    (physical : Fin N → ℕ → Bool)
    (received : ∀ j,C.sourceRecordAt p fit W position (param.toEmbedding.trans Fin.valEmbedding) siteID edgeID portID
      table words good seeds number free count hp q z slot path bank origin boxSlot offset physical l j
      ((enrichedOuterHosts C.machine leaf₀ q).site ⟨(origin j).1,(origin j).2⟩)) :
    EnrichedTape.SeedReportObserved (l := l) p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z
      slot path bank origin param siteID edgeID portID chan₀ group₀ boxSlot offset physical := by
  intro j h i
  let code := param.toEmbedding.trans Fin.valEmbedding
  have passed := C.passingSeedAt_of_source p fit W position code siteID edgeID portID table words good seeds number
    free count y hy pos hp q z slot path bank origin boxSlot offset physical j (received j) h i
  exact C.wiredSeed_sourceObserved p fit W position code siteID edgeID portID table words good seeds number
    free count y hy pos hp q z slot path bank origin boxSlot offset physical j h i passed

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCheckedBirthWindow
section
/-! # Original work and observations inside a passing physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing CellAddresses BottomReports Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports DeckGrid.WiredWitness
open scoped Classical
open private bits_left from OAI.Fused.B0349x0
open private read_prefix off_fits from OAI.Computability.BorderVNP.PackedInheritedMergeRows

variable {D N₀ ns ne np n d blocks b h K s : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {widths : P → ℕ} (N : Network D P widths) (cell : N.Site → Fin N₀)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports widths)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin N₀) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (ok : CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model q raw)

local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 (prettyPrint := false) "z₀" => extractBottom N cell siteID size owners slabs mult
  (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j) q raw
local notation3 (prettyPrint := false) "g₀" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "u₀" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "path₀" => rawPath N cell edgeID state owners q raw

include ok in
/-- Read the successful original observation on this precise recovered routed
path, using the original work in the raw physical cell before picking its report. -/
theorem CorePassed.raw_birth_observed (v : N.Site) :
    let L := state v
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast L.size
    let work := rawBirth N cell siteID state raw v
    (L.birth.observe (bits work (L.retention.readInput input))).isSome = true := by
  intro L input work
  let c := cell v
  let u : {v : N.Site // cell v=c} := ⟨v,rfl⟩
  let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z₀ q c (g₀ c) u
  let localInput := Placement.canonical N cell c edgeID portID u (g₀ c) (supply q c) ∘ Fin.cast L.size
  obtain ⟨alive,placed⟩ := ok.2 c u
  have same : work = read.work :=
    (congrArg L.originalWord placed).trans (L.originalWord_complete localInput read.work)
  have observed := (read.read read.work read.observations read.chosen).mpr ⟨alive,rfl,rfl⟩
  have localWords : localInput = input := by
    change (inputWords N edgeID portID v (localWire N cell edgeID portID owners supply q c (g₀ c) u)
      (localPort N cell edgeID portID owners supply q c u)) ∘ Fin.cast L.size = _
    rw [localWire_path,localPort_path]
  rw [same,←localWords,observed]
  rfl

/-- Every original work bit is read from its physical site interval in the
whole cell bank, including when the validator has appended the report tape. -/
theorem raw_birth_lookup (v : N.Site) (supplyBits : Fin (suppliedSize N cell (cell v)) → Bool)
    (tail : List Bool) (k : Fin (state v).birth.work) :
    let c := cell v
    let physical := bank N cell c size (g₀ c) (u₀ c) supplyBits ++ tail
    lookup physical (siteBase N cell c siteID size ⟨v,rfl⟩ + k.val) =
      rawBirth N cell siteID state raw v k := by
  intro c physical
  let u : {j : N.Site // cell j=c} := ⟨v,rfl⟩
  let L := state v
  let i := (k.castLE L.retention.work_le).castAdd L.program.incoming
  have bound := (Nat.add_lt_add_left i.isLt (siteBase N cell c siteID size u)).trans_le
    (off_fits N cell c siteID (fun j => (state j).program) u)
  exact (read_prefix N cell c (fun j => (state j).program) (g₀ c) (u₀ c) supplyBits tail _ bound).trans
    (site_at N cell c size siteID (g₀ c) (u₀ c) supplyBits u i)

include birthWidth in
/-- Each retained original verifier copy reads its actual physical private
region, including all staged uses, and its independent bottom digits. The
extra tape and the pulled-back incidence inputs may be arbitrary here. -/
theorem raw_birth_copy_window (j : J) (tail : List Bool)
    (input : Fin (state (host j)).birth.incoming → Bool) :
    let v := host j
    let c := cell v
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let physical := lookup (bank N cell c size (g₀ c) (u₀ c) (supply q c) ++ tail)
    let original := bits (rawBirth N cell siteID state raw v) input
    (∀ (i : Fin (mult j)) (k : Fin (slabs j).stride),
      physical (base+i.val*(slabs j).stride+k.val) = original (i.val*(slabs j).stride+k.val)) ∧
    (∀ (i : Fin (mult j)) (k : Fin (slabs j).guessed),
      original (i.val*(slabs j).stride+k.val)=z₀ j i k) := by
  intro v c base physical original
  have digit {k : ℕ} (hk : k < (slabs j).stride) (i : Fin (mult j)) :
      i.val*(slabs j).stride+k < (state v).birth.work := by
    rw [birthWidth]
    exact (Nat.add_lt_add_left hk _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt)
  constructor
  · intro i k
    let a : Fin (state v).birth.work := ⟨_,digit k.isLt i⟩
    rw [Nat.add_assoc]
    exact (raw_birth_lookup N cell siteID state raw v (supply q c) tail a).trans
      (bits_left (rawBirth N cell siteID state raw v) input a).symm
  · intro i k
    have hs : k.val < (slabs j).stride := by
      have fit := (slabs j).fineFits
      have hk := k.isLt
      simp only [Slab.stride,Slab.orig,bottomStride]
      omega
    let a : Fin (state v).birth.work := ⟨_,digit hs i⟩
    have eq := extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw v j rfl i k
    rw [extendWork,dite_eq_left a.isLt] at eq
    exact (bits_left (rawBirth N cell siteID state raw v) input a).trans eq

include ok in
/-- A full returning private core and a physically passing checked report
supply the immutable observation and every rebased report row of this original
host on the decoded path. The original work is read from the actual raw bits. -/
noncomputable def CorePassed.retainedReport (j : J) (D₀ : Directory) (b₀ : Bundle)
    {l : ReportLayout} (out : ReportCell l) (preRows postRows : List Bundle)
    (record : ReportBundle) (before after : List ReportBundle) (parts : out.bundles=before++record::after)
    (prefixCount : (preRows.map Bundle.useBits).sum=(before.map ReportBundle.useCount).sum) :
    let v := host j
    let c := cell v
    let pre := bank N cell c size (g₀ c) (u₀ c) (supply q c)
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast (state v).size
    let original := bits (rawBirth N cell siteID state raw v) ((state v).retention.readInput input)
    pre.length=out.privateWires+out.supplied →
    b₀.header.boxBase=base ∧ b₀.header.orig=(slabs j).orig ∧ b₀.header.cap=(slabs j).capReport ∧
      b₀.header.copies=mult j →
    ∀ obs, (appendRows D₀ (supplements (pre.length+l.gadgets*l.countWidth) (preRows++b₀::postRows))).guardedObservations
      (lookup (pre++out.bits))=some obs →
    SeedBirthReceipt (mult j) base (slabs j) (state v).birth b₀.factors record (lookup (pre++out.bits)) (z₀ j) l original := by
  intro v c pre base input original extent header obs accepted
  obtain ⟨window,digits⟩ := raw_birth_copy_window N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
    q raw j out.bits ((state v).retention.readInput input)
  exact SeedBirthReceipt.ofDirectory record out before after parts pre extent D₀ preRows postRows b₀ header rfl prefixCount
    accepted (z₀ j) original window digits
    (CorePassed.raw_birth_observed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
      number tags model q raw ok v)

include ok in
/-- Obtain the receipt at any original row of the decoded stable global
directory. Its chronological neighbors and cursor follow from the original
row enumeration, also when two bundles have identical contents. -/
theorem CorePassed.groupedSeedReport {M₀ : ℕ} (origin : Fin M₀ → J) (j : Fin M₀)
    (D₀ : Directory) (source : Fin M₀ → Bundle) (record : Fin M₀ → ReportBundle)
    {l : ReportLayout} (out : ReportCell l) (width : ∀ a,(record a).useCount=(source a).useBits) :
    let v := host (origin j)
    let c := cell v
    let pre := bank N cell c size (g₀ c) (u₀ c) (supply q c)
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let sourceRows := BundleDirectory.sourceRows (fun a => cell (host (origin a))) c.val
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast (state v).size
    let original := bits (rawBirth N cell siteID state raw v) ((state v).retention.readInput input)
    out.bundles=sourceRows.map record → pre.length=out.privateWires+out.supplied →
    (source j).header.boxBase=base ∧ (source j).header.orig=(slabs (origin j)).orig ∧
      (source j).header.cap=(slabs (origin j)).capReport ∧ (source j).header.copies=mult (origin j) →
    ∀ obs, (appendRows D₀ (supplements (pre.length+l.gadgets*l.countWidth) (sourceRows.map source))).guardedObservations
      (lookup (pre++out.bits))=some obs →
    Nonempty (SeedBirthReceipt (mult (origin j)) base (slabs (origin j)) (state v).birth (source j).factors (record j)
      (lookup (pre++out.bits)) (z₀ (origin j)) l original) := by
  intro v c pre base order input original grouped extent header obs accepted
  have member : j ∈ order := BundleDirectory.mem_sourceRows.mpr rfl
  obtain ⟨prior,later,split⟩ := List.append_of_mem member
  have parts : out.bundles=prior.map record++record j::later.map record := by
    rw [grouped,split,List.map_append,List.map_cons]
  have sizes : ((prior.map source).map Bundle.useBits).sum=((prior.map record).map ReportBundle.useCount).sum := by
    simp only [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun _ _ => (width _).symm)
  refine ⟨CorePassed.retainedReport N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number
    tags model q raw ok (origin j) D₀ (source j) out (prior.map source) (later.map source) (record j)
    (prior.map record) (later.map record) parts sizes extent header obs ?_⟩
  simpa only [split,List.map_append,List.map_cons] using accepted

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPrefixAdmission
section
/-! # Admission of the directory reached by a joint signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open RoutingISA.LocalRow PackedHistoryCircuit Packing Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start)) (u : Fin (R+1))
local notation3 (prettyPrint := false) "lib" => install SparseExterior.driver n (B u).start.routines
local notation3 (prettyPrint := false) "frame₀" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)
variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar dir pp lp pins (pub u) mid base host key width)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (word : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap) (X : ℕ)
    (input : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=mid) (base:=base)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls word claims pad raw R X)

local notation3 (prettyPrint := false) "dd" => dir.directory pp lp
local notation3 (prettyPrint := false) "pubMem" => Directory.ISA.publish mid (pub u 0).val base dd
local notation3 (prettyPrint := false) "sizes" => fun i : Fin (dd).length => (dd)[i.val].width

include writer input in
set_option maxRecDepth 5500 in
/-- A team's own substitution and pre-call trace authenticate its reached
directory, including the decoded coordinate, minimum test and per-team capacity.
The directory's full profile return is precisely the dictionary entry at this pin. -/
theorem joint_published_admission
    (profile : (Fin (B u).start.guessWidth → Bool) ≃ Full)
    (spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (a u).1)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) lib ret.val.2.1 ret.val.2.2)
    (stored : scan.val.2.2=pubMem)
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} (N : Network dim Names bits)
    (tile : N.Site → Fin ar.cells) (recv : Fin (dd).length → Fin ar.cells)
    (placed : PublishedRowPlacement N tile recv sizes (pub u 0).val scan.val.2.2) (hd : 0<ar.header.d) :
    let label := meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd
    let decl : LengthDeclaration ar.n ar.header.d := (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1),
      fun pair j => readCode (ar.header.cap+1) (raw.2 pair j))
    let mass := declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv sizes
    let group := fun j : Fin ar.header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<ar.cells then group (label ⟨c,h⟩ decl.1) else 0
    profile (a u).1=ret ∧ declarationInRange raw ∧
      broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv sizes raw ∧
      Nonempty (HeaderWriterReceipt ar dir pp lp owner decl group pins frame₀ (pub u) lib scan.val.2.1 scan.val.2.2) := by
  intro label decl mass group owner
  have same : profile (a u).1=ret := by
    obtain ⟨v,hv⟩ := profile.surjective ret
    have tape := spelling v
    rw [hv] at tape
    exact (List.ofFn_injective (tape.symm.trans digits)) ▸ hv
  have directory : Runs (pub u) lib (.seq PrivatePlacement.program Directory.ISA.program)
      (profile (a u).1).val.2.1 (profile (a u).1).val.2.2 scan.val.1 scan.val.2.1 pubMem := by
    rw [same,←stored]
    exact scan.property
  have boot := (B u).boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  rw [stored] at placed
  obtain ⟨_,_,_,_,placement⟩ := placed
  have permitted := prepared_allowed frame₀ boot (B u).stable (B u).positive (B u).pins (fun v => ((B u).outputs v).1)
    profile spelling writer old fresh gates outputs bitWidth off ell controls word claims pad raw R X input
    id (a u).1 (a u).2 directory N tile recv sizes placement hd
  refine ⟨same,permitted.1,permitted.2,?_⟩
  exact ⟨SignedPrep.geometricHeaderReceipt (mac:=lib) (reg:=scan.val.2.1) writer frame₀ old fresh gates outputs
    bitWidth off ell controls word claims pad raw input N tile recv sizes placement permitted.1 permitted.2
    writer.placement (fun _ => rfl) scan.val.2.2 stored⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
