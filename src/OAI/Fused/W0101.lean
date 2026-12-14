-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0076
import OAI.Fused.W0088
import OAI.Fused.W0087
import OAI.Fused.W0080
import OAI.Fused.W0055
import OAI.Fused.B0384a
import OAI.Fused.B0374x0
import OAI.Fused.W0054
import OAI.Fused.W0069
import OAI.Fused.W0059
import OAI.Fused.W0020
import OAI.Fused.W0079
import OAI.Fused.W0075
import OAI.Fused.W0078
import OAI.Fused.W0007
import OAI.Fused.W0091
import OAI.Fused.W0046

-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReportPacketMemory
section
/-! # The published original cell packet at each actual signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : RoutingISA.Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A public packet occupies the same addresses in any later RAM that
preserves its ordinary and reserved descriptor interval. -/
theorem CellMemory.at_checkpoint {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    {old newMem : ℕ → ℕ} (memory : CellMemory cell geometry last old)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi)
    (keep : ∀ addr, lo≤addr → addr<hi → newMem addr=old addr) :
    CellMemory cell geometry last newMem := by
  have retain (a : ℕ) (xs : List ℕ) (h₁ : lo≤a) (h₂ : a+xs.length≤hi) (stored : WordsAt old a xs) :
      WordsAt newMem a xs := by
    intro i
    exact (keep (a+i.val) (h₁.trans (Nat.le_add_right ..)) ((Nat.add_lt_add_left i.isLt a).trans_le h₂)).trans (stored i)
  have limits := memory.endAddress
  refine ⟨retain _ _ descriptors.1 (by have := descriptors.2; omega) memory.prefixDescriptors,
    retain _ _ words.1 words.2 memory.prefixWords,retain _ _ geom.1 geom.2 memory.geometry,?_,?_,limits⟩
  · apply (keep _ geom.1 ?_).trans memory.count
    have endAt := geom.2
    simp only [List.length_append,fieldList,List.length_cons] at endAt
    omega
  · apply retain _ _ (descriptors.1.trans (Nat.le_add_right ..)) _ memory.tail
    change cell.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks cell)).length+12≤hi
    exact limits ▸ descriptors.2


/-- Reading the original published packet through the count/use guesser gives
the same descriptor, public payload, geometry count and four reserved triples.
The proof applies to every native report return, including arbitrary count guesses. -/
theorem CellMemory.report_return {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    (memory : CellMemory cell geometry last (readings m))
    (allocation : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (r : Returns prepareCellReports pub mac s m)
    (envelope : l.frame+35<lo ∧ hi≤banks.bankStart)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi) :
    CellMemory cell geometry last (readings r.val.2.2) := by
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  have keep (addr : ℕ) (lower : lo≤addr) (upper : addr<hi) : readings r.val.2.2 addr=readings m addr := by
    rw [image]
    exact (allocation.tape _ _).prepare_geometry_word _ addr (upper.trans_le envelope.2) (by have := envelope.1; omega)
  exact memory.at_checkpoint descriptors words geom keep

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedGlobalSparseLaunch
section
/-! # Physical signed report rows in the global call directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA FragmentRows SparseExterior DiagonalTallyAllocation Diagonal.ExternalSew.Fragments

/-- The signed scanner has already written the exact bit tail and tail width.
Appending these returned words to the routed physical spans constructs the
live row consumed by the sparse exterior encoder. -/
noncomputable def ReportCell.BindingReadback.sparseRow {w i : ℕ} {orig : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor} (readback : report.BindingReadback cursor (readings orig))
    (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (data : ℕ → ℕ → Bool)
    (cell : report.number < a.fragments.cells) (sameWidth : a.before.tailWidths=l.tailWidths)
    (bank : readings orig (f.host.cells+2*report.number+1)=report.external)
    (placed : report.external=a.cube.cellBank+report.number*a.cube.cellStride)
    (width : readings orig (f.supplied+report.number)=report.supplied)
    (full : report.supplied+report.tailWidth≤a.cube.cellStride)
    (six : readings orig (a.before.six+6*i)=report.number ∧ readings orig (a.before.six+6*i+2)=report.supplied)
    (ordered : Ordered report.supplied 0 (spans (f.stream (readings orig)) data report.number))
    (sources : ∀ z ∈ spans (f.stream (readings orig)) data report.number, z.Reads orig)
    (extent : (encode report.supplied report.bits 0 (spans (f.stream (readings orig)) data report.number)).length≤a.fragments.stride) :
    SparseCell a f orig data i := by
  refine ⟨⟨report.number,cell⟩,report.bits,bank.trans placed,?_,six.1,six.2.trans width.symm,?_,?_,sources,?_,?_⟩
  · simpa only [width,ReportCell.bits_length] using full
  · simpa only [sameWidth,ReportCell.bits_length] using readback.width
  · simpa only [width] using ordered
  · intro j hj
    change readings orig (readings orig (f.host.cells+2*report.number+1)+readings orig (f.supplied+report.number)+j) = _
    rw [bank,width]
    have read := readback.bits (⟨j,by simpa using hj⟩ : Fin (report.bits.map Bool.toNat).length)
    simpa only [List.getElem_map] using read
  · simpa only [width] using extent

end DiagonalTallyCellReports

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena SparseExterior TypedTaskBuilder
open Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)

variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)

/-- Label the actual compact received rows by their global cells. Values
outside this team's owner scan never enter a call on that processor. -/
noncomputable def SparseEmission.globalCells : ℕ → SparseExterior.Owned :=
  Function.extend (fun i : Fin num => idx i.val) (fun i => (rows i).owned (fit:=fit) (cells:=cells))
    (fun c => ⟨c,0,0,⟨0,[],[]⟩⟩)

/-- Looking up a compact task by its genuine global cell recovers its physical sparse row. -/
theorem SparseEmission.globalCells_at (i : Fin num) :
    e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
      rows (idx i.val) = (rows i).owned (fit:=fit) (cells:=cells) := by
  apply Function.Injective.extend_apply
  apply StrictMono.injective
  intro j k lt
  exact global_strict (R).toLayout (readings e.output) lt k.isLt

local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e rows

include ownerOrder in
/-- The actual bucket bounds, dense bank and received report imply all five
per-cell word/area obligations of the signed argument producer at each
global cell assigned to this team, including on nonpassing reports. -/
theorem SparseEmission.globalCells_bounds (c : ℕ) (hc : c < (R).cells) (belongs : (R).owner (readings e.output) c=(R).team) :
    let z := field c
    z.global=c ∧ z.field.bytes.length≤a.fragments.stride ∧ z.first+z.field.spans.length≤a.fragments.capacity ∧
      z.dense+z.field.width+z.field.tail.length≤a.fragments.start ∧
      ∀ r ∈ z.field.spans, r.source+r.bits.length≤a.fragments.start := by
  let i := (R).before (readings e.output) c
  have hi : i<num := (R).toLayout.before_strict (readings e.output) hc belongs
  let j : Fin num := ⟨i,hi⟩
  have atCell : idx j.val=c := global_at (R).toLayout (readings e.output) hc belongs
  have atRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j
  rw [atCell] at atRow
  simp only [atRow]
  let row := rows j
  have src := owned_bank_bounds a f (readings orig) row.number data row.tail row.bank row.full row.ordered
  exact ⟨(ownerOrder j).trans atCell,row.extent,e.triples_bound data row.number,src.2,src.1⟩

include ownerOrder in
/-- At every compact task the sparse writer starts on the real post-patch
memory with precisely the record indexed by the global call directory. -/
theorem SparseEmission.globalCells_initial {Site : Type} {u v k : ℕ}
    (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (placement : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) :
    ∀ i < num, (field (idx i)).Initial (batchLayout a frame ctl num) i patch.memory := by
  intro i hi
  let j : Fin num := ⟨i,hi⟩
  change (field (idx j.val)).Initial _ _ _
  rw [e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j]
  exact e.initial_in_patch patch placement geo high hi (rows j) (ownerOrder j)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparseReportSources
section
/-! # The actual signed fragment rows in the native report and cell clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local notation "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- Read the occupied source stream, packet width, sorted intervals and sampled tail on the
unique compact row of a global cell. The tail can contain any guess that reached the writer. -/
theorem SparseEmission.reportFields (length : Fin a.cube.cells → ℕ)
    (counts : ∀ i, (rows i).tail.length=length (rows i).number)
    (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    let z := (owned c.val).field
    z.spans=spans (f.stream (readings orig)) data c.val ∧ Ordered z.width 0 z.spans ∧ z.width<2^w ∧ z.tail.length=length c := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  dsimp only
  rw [cellRow]
  refine ⟨?_,(rows i).ordered,((orig (f.supplied+(rows i).number.val)).isLt),?_⟩
  · change spans _ _ (rows i).number.val=_
    rw [number]
  · exact (counts i).trans (congrArg length number)

end RoutingISA.FragmentRows

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch

variable {Site E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local notation "a" => arena.cube
local notation "rows₀" => arena.controlRows team frame offsets ctl live ports
local notation "mem" => readings e.output
local notation "bank" => readings orig
local notation "cells" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B description : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local notation "owner" => scheduledCellOwner arena.cube D label assigned

include ownerOrder in
set_option maxHeartbeats 1800000 in
/-- The returning fragment emitter and actual seven-word sparse producer supply all
cell counts, clocks' indexed source arrays, report widths and sorted spans. The
remaining inputs are the selected network's crossing and delivery bounds, its
public count fields, and the native scanner's occupied binding and bundle rows. -/
noncomputable def SparseReportSources.ofEmitted
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (located : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I Site ns (arena.cube.cells+1)) (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (L : ReportLayout) (rs : Fin arena.cube.cells → ReportCell L) (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(rs (rows j).number).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (digits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (hidden : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (sent : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin (rs c).bundles.length => j.1) (fun _ => description) recv incoming)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=team → extra c.val=bindingRows (rs c).bundles (cursor c))
    (bundles : ∀ c, owner c=team → bundleInputs w L description (rs c).bundles (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=team}) × UsePositions (rs c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    SparseReportSources Site E I P a D label recv incoming assigned team description p d R H B src f bank rows₀ mem := by
  have reads (c : Fin arena.cube.cells) (hc : owner c=team) := e.reportFields rows ownerOrder (fun j => (rs j).tailWidth) rowTail c
    ((owners c).trans hc)
  have ownerTable := roster.compressed pub built arena rows₀ mem places geom extra fp image rfl le_rfl
  have countFit : src.layout.count=(rows₀).before mem (rows₀).cells := by rw [roster.layout]; exact roster.count
  exact ⟨z,bits,N,host,ne,np,nc,edge,port,ord,cables,located,pairBound,cells,places,geom,extra,rfl,rfl,roster.count,countFit,
    data,fun c h => (reads c h).1,fun c h => (reads c h).2.1,fun c h => (reads c h).2.2.1,
    ns,template,site,arg,emit,shape,pubRoom,descRoom,L,rs,cursor,base,source,counts,digits,fun c h => (reads c h).2.2.2,
    hidden,sent,congrArg CellDispatch.Frame.count ownerTable.frame,body,owners,bind,bundles,marked,ownedRows,typed⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedMeasuredField
section
/-! # Measured native fields of an arbitrary owned signed call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local notation "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- At each true global owned cell the physical compressed field reads the
scanner's supplied-width scalar and the actual selected report tail. Each
span has a positive bit extent before any private generator has run. -/
theorem SparseEmission.measuredField (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    ∃ i : Fin num, (rows i).number=c ∧
    let field := (owned c.val).field
    field.width=readings orig (f.supplied+c.val) ∧ field.tail=(rows i).tail ∧
      Ordered field.width 0 field.spans ∧ ∀ span∈field.spans, 0<span.bits.length := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  refine ⟨i,number,?_⟩
  dsimp only
  rw [cellRow]
  refine ⟨?_,rfl,(rows i).ordered,fun s hs => stream_positive _ _ _ _ _ _ _ hs⟩
  change readings orig (f.supplied+(rows i).number.val)=_
  rw [number]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparsePreparedReports
section
/-! # The charged report scanner on the selected global source-cell order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA
open private redecode redecodeCell from OAI.Fused.B0374x0

/-- Changing the sampled digits of a report assignment preserves every input
condition at the scanner entry, even when the new digits will fail in the cell. -/
theorem PreparedReportInput.of_same {w description : ℕ} {L : ReportLayout} {pub : Arg → Word w}
    {m : Memory w} {cs ds : List (ReportCell L)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (same : eraseReportBits cs=eraseReportBits ds) :
    PreparedReportInput pub m ds q description := by
  have count : cs.length=ds.length := by
    simpa only [eraseReportBits,tapeCells_length] using congrArg List.length same
  refine ⟨seed.framePointer,seed.first,count ▸ seed.seeded,seed.frameRoom,seed.controlRoom,count ▸ seed.headerRoom,
    seed.rawRoom,?_⟩
  intro tape
  have words : tapeCells tape 0 cs=tapeCells tape 0 ds := by
    simpa only [eraseReportBits,redecode] using congrArg (tapeCells tape 0) same
  exact words ▸ seed.inputs tape

/-- The erasure used by the native report scanner ignores an independently
chosen input tape and offset at every cell of the selected list. -/
theorem eraseReportBits_localTapes {α : Type*} {L : ReportLayout} (indices : List α) (source : α → ReportCell L)
    (tape : α → ℕ → Bool) (start : α → ℕ) :
    eraseReportBits (indices.map fun i => (source i).withTape (tape i) (start i)) =
      eraseReportBits (indices.map source) := by
  have aux (p : ℕ) : tapeCells (fun _ => false) p (indices.map fun i => (source i).withTape (tape i) (start i)) =
      tapeCells (fun _ => false) p (indices.map source) := by
    induction indices generalizing p with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,tapeCells,redecodeCell,ReportCell.withTape_tailWidth,ih]
  exact aux 0

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory TypedTaskBuilder

variable {Site E I P A : Type} [Fintype P] {w : ℕ} {a : CubeArena.Layout}
    {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {assigned : ℕ → ℕ}
    {r description p d R H B : ℕ} {team : Fin (r+1)} {pub : Arg → Word w} {m : Memory w}
    {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ} {l : CellControlRows.Layout} {mem : ℕ → ℕ}

variable {inputs : A → ℕ}
    (S : SparseReportSources Site E I P a D label recv inputs assigned team.val description p d R H B src f bank l mem)

local notation "owner" => scheduledCellOwner a D label assigned

/-- Read the arrays of the same sparse submission after transporting its
existential witness across a reached prefix. The native scanner's rows retain
both their candidate values and their original allocation shapes. -/
structure SparseReportSources.LocalReadback (geometry : ℕ → ℕ) (places : ℕ → CellPacket.Placed Site)
    (extra : ℕ → List CellSparse.Record) (submitted : ℕ → SparseExterior.Owned) {layout : ReportLayout}
    (atCell : Fin a.cells → ReportCell layout) (original sampled : List (ReportCell layout)) : Prop where
  /-- The selected scanner's native count and use field layout. -/
  layoutEq : S.layout=layout
  /-- Global placed sparse packets, before compaction by owner. -/
  placedEq : S.places=places
  /-- Addresses of the original public geometry. -/
  geometryEq : S.geometry=geometry
  /-- Exact emitted supplemental records. -/
  extraEq : S.extra=extra
  /-- Raw physical field proposal at every owned global ordinal. -/
  cellsEq : S.cells=submitted
  /-- All sampled report digits on the underlying uncompressed cell array. -/
  reportsEq : HEq S.reports atCell
  /-- The local scanner enumerates the same candidate sequence as the typed packets. -/
  sampledEq : HEq (S.reportRows (team:=team)) sampled
  /-- The original report allocation is valid on this exact selected array. -/
  same : HEq (eraseReportBits original) (eraseReportBits (S.reportRows (team:=team)))

/-- The charged scanner sees the increasing global-cell list produced by its
actual owner scan. Only the entries retained in this team enter the list. -/
theorem SparseReportSources.reportRows_scan (atCell : ℕ → ReportCell S.layout) (who : ℕ → ℕ)
    (names : ∀ c : Fin a.cells, who c.val=owner c)
    (rows : ∀ c, owner c=team.val → S.reports c=atCell c.val) :
    S.reportRows=((List.range a.cells).filter (fun c => decide (who c=team.val))).map atCell := by
  let ord := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  let ids := List.ofFn fun i : Fin (l.before mem l.cells) => globalCell l.toLayout mem i.val
  have same : S.reportRows=ids.map atCell := by
    simp only [SparseReportSources.reportRows,ids,List.map_ofFn,Function.comp_def]
    apply congrArg List.ofFn
    funext i
    exact (rows (ord i).val (ord i).property).trans (congrArg atCell
      (SparseExterior.programOrder_val l mem owner team.val S.cellCount S.teamID S.owners i))
  apply same.trans
  apply congrArg (List.map atCell)
  apply (globalCell_prefix l.toLayout mem l.cells le_rfl).trans
  rw [S.cellCount]
  apply List.filter_congr
  intro c hc
  have bound : c<a.cells := List.mem_range.mp hc
  rw [S.teamID,show l.owner mem c=who c from (S.owners ⟨c,bound⟩).trans (names ⟨c,bound⟩).symm]

/-- If the cell list of the charged native scan is a sampled version of the
returned physical source list, it uses that source's actual scanner input. -/
theorem SparseReportSources.preparedReports {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (cs : List (ReportCell S.layout)) (seed : PreparedReportInput pub buf cs q description)
    (picked : ∀ c, owner c=team.val → S.reports c=source c.val)
    (same : eraseReportBits cs=eraseReportBits (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source)) :
    PreparedReportInput pub buf S.reportRows q description := by
  apply seed.of_same
  rw [S.reportRows_scan source who names picked]
  exact same

/-- On a genuine sampled cell list the four controls and all its candidate-
dependent inputs are those of the source scan, in its original global order. -/
theorem SparseReportSources.preparedAtLocalTapes {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (seed : PreparedReportInput pub buf (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source) q description)
    (tape : ℕ → ℕ → Bool) (start : ℕ → ℕ)
    (picked : ∀ c, owner c=team.val → S.reports c=(source c.val).withTape (tape c.val) (start c.val)) :
    PreparedReportInput pub buf S.reportRows q description := by
  exact S.preparedReports (fun i => (source i).withTape (tape i) (start i)) who names _ seed picked
    (eraseReportBits_localTapes _ source tape start).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalSparseReportLaunch
section
/-! # The sparse and report clocks on one actual native report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch
open Packing.BundleDirectory DiagonalTallyCellReports.ReportDirectory

variable {E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {r : ℕ} (u : Fin (r+1)) {frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows u.val frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows u.val frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (dir : Packing.Directory.Layout)
    (places : ℕ → Placed (Fin dir.entries)) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local notation "a" => arena.cube
local notation "rows₀" => arena.controlRows u.val frame offsets ctl live ports
local notation "mem" => readings e.output
local notation "bank" => readings orig
local notation "cells" => e.globalCells (team:=u.val) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local notation "owner" => scheduledCellOwner arena.cube D label assigned

variable {J : ℕ} (L : ReportLayout) (home : Fin J → Fin arena.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    (tape : ℕ → Bool) (position : ℕ → ℕ)
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "sample" => fun c : Fin arena.cube.cells => (baseRow c.val).withTape tape (position c.val)

include ownerOrder in
omit [Fintype A] in
set_option maxHeartbeats 1800000 in
/-- On this particular native report proposal, the physical private-entry table
pays for the placed opaque boxes and the source report rows. The same increasing
global owner scan supplies the scanner input, for all sampled count and use
bits and the corresponding per-cell tape positions. -/
theorem SparseReportSources.localLaunch
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range f.count).map (f.row bank)=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin arena.cube.cells => places c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (arena.cube.cells+1))
    (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(baseRow (rows j).number.val).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ dir.description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=u.val → extra c.val=bindingRows (((sample) c).bundles) (cursor c))
    (bundles : ∀ c, owner c=u.val → bundleInputs w L dir.description (((sample) c).bundles) (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=u.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    {buf : Memory w} {q : ReportCursor}
    (seed : PreparedReportInput pub buf
      (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) q dir.description) :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a D label recv incoming assigned u.val dir.description p d R H B src f bank rows₀ mem,
      S.LocalReadback (team:=u) geom places extra cells (sample)
        (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits)
        (((List.range arena.cube.cells).filter (fun c => decide ((rows₀).owner mem c=u.val))).map
          (fun c => (baseRow c).withTape tape (position c))) ∧
      PreparedReportInput pub buf (S.reportRows (team:=u)) q dir.description := by
  let hidden := dir.privateBitDelivery pp lp _ boxRows.entry Fin.valEmbedding recv incoming located boxRows.received literal descriptionFits
  have groupCount (c : Fin arena.cube.cells) : (((sample) c).bundles).length=(sourceRows home c.val).length := by
    simp only [ReportCell.withTape,tapeBundles_length,sourceCell,List.length_map]
  let reports := dir.reportBitDelivery pp lp home _ groupCount bundleEntry sentTo recv incoming located literal descriptionFits
  have tails (j) : (rows j).tail.length=(((sample) (rows j).number).tailWidth) :=
    (rowTail j).trans (ReportCell.withTape_tailWidth ..).symm
  let S := SparseReportSources.ofEmitted e rows ownerOrder pub built places geom extra D label recv incoming assigned
    src roster fp image ownedRows typed N host edge port ord cables (physicalRows ▸ located) pairBound template site arg emit
    shape pubRoom descRoom L (sample) cursor base source tails counts fieldDigits hidden reports body owners bind bundles marked
  let atCell := fun c => (baseRow c).withTape tape (position c)
  have scanned := S.reportRows_scan (team:=u) atCell ((rows₀).owner mem) owners (fun _ _ => rfl)
  have shape : eraseReportBits (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) =
      eraseReportBits (S.reportRows (team:=u)) := by
    rw [scanned]
    exact (eraseReportBits_localTapes _ baseRow (fun _ => tape) position).symm
  refine ⟨S,⟨rfl,rfl,rfl,rfl,rfl,heq_of_eq rfl,heq_of_eq scanned,heq_of_eq shape⟩,?_⟩
  exact S.preparedAtLocalTapes (team:=u) baseRow ((rows₀).owner mem) owners seed (fun _ => tape) position (fun _ _ => rfl)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedReportOwner
section
/-! # The actual numbered processor of each reported original power slot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance filteredReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

/-- The actual final cell receiving the original named sidecar, obtained by
tracking this source tile through all selected public compression stages. -/
noncomputable def originalReportCell (j : Fin N) : Fin C :=
  cell ((enrichedOuterHosts M bottom q).site ⟨(origin j).1,Eq.mpr (congrArg Network.Site installed) (origin j).2⟩)

/-- The numbered tally and the actual native source map assign this occurrence
to the same processor on the current path, including selector-dependent labels. -/
theorem numbered_report_owner (i : Fin copies) (u : Fin (fan₀^T) × WeightSites (k+1) _ r (Fin.last k)) :
    let j := numberedOriginalReportSlots count param (i,u)
    let words := (tag₀).words.number batch₀ param scalar
    routedPowerOwner (numberTables param scalar (tag₀).tags) words label owners path j =
      owners (label (originalReportCell (cell := cell) p fit position free count M bottom installed q origin
        (W.weightRow position origin u)) (chosen cb cs path.2.2.2.1)) := by
  let old := originalReportSlots fan₀ T copies (Nat.clog 2 (r*(2*k+1)+1)) (i,u)
  let base₀ := base (Gadget := Gadget) p fit W position bottom installed
  let source := GridPlacement.cell position W.route (W.routedPowerSite position u.2)
  have named : origin (W.weightRow position origin u) = (u.1,source) := origin.apply_symm_apply _
  have where₀ : (base₀ (z u.1)).words.site ((i,()),u.2) = Eq.mpr (congrArg Network.Site installed) source :=
    (Tracked.castLayout_power_site installed.symm (W.bundle position copies (z u.1)) ((i,()),u.2)).trans
      (congrArg (Eq.mpr (congrArg Network.Site installed)) (W.bundle_power_site position (z u.1) i u.2))
  have here := enrichedSewn_power_owner (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos base₀ hg q z (cell := cell) path label owners old
  have idx := (portEquiv fan₀ (Fin copies × Unit) T).apply_symm_apply (u.1,i,())
  change pathOwner label owners path (.inl ((tag₀).words.site ((numberSlot batch₀ param).symm (numberSlot batch₀ param old)))) = _
  rw [Equiv.symm_apply_apply]
  let process (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :=
    owners (label (cell v) (chosen cb cs path.2.2.2.1))
  let kept := (enrichedOuterHosts M bottom q).site
  let address (b : Fin (fan₀^T) × (Fin copies × Unit)) :=
    process (kept ⟨b.1,(base₀ (z b.1)).words.site (b.2,u.2)⟩)
  let original (b : Fin (fan₀^T) × (Fin axes → Deck (gridDepth+2))) :=
    process (kept ⟨b.1,Eq.mpr (congrArg Network.Site installed) b.2⟩)
  have where' := congrArg (fun v : bottom.val.pack.layout.Site => process (kept ⟨u.1,v⟩)) where₀
  exact here.trans ((congrArg address idx).trans (where'.trans (congrArg original named).symm))


end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubePrimitiveScales
section
/-! # Scaled operands of the selected cube's native memory allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The rounded alphabet, exterior volume and block count used by the native
header installation have positive size. Its million-scaled team budget fits
the actual arithmetic word. -/
theorem JointSchedule.eventually_cube_primitives {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ξ r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      1 ≤ symbols ∧ symbols ≤ n ∧ R ≤ n ∧ 1 ≤ X ∧ X ≤ (r*n+1)^2 ∧
        0 < blocks ∧ 1000000 < 2^b.physical.word n ∧ 1000000*X < 2^b.physical.word n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1000000 2,eventually_ge_atTop 1]
    with n lengths room hn
  intro r R ξ symbols X blocks
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xpos : 0 < 1-ξ := by dsimp only [ξ]; linarith only [s.alpha_small,s.tau_small]
  have sy : 0 < symbols := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _)
  have sb : symbols ≤ n := Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le one
    (by linarith only [s.alpha_small] : 3*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have teams : R ≤ n := by
    have bounded := lengths.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast bounded
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
      (by dsimp only [ξ]; linarith only [τpos] : 1-ξ ≤ 1))
    simpa [TeamScales.width] using upper
  have lanePos : 1 ≤ TeamScales.width n (1-ξ) := Nat.le_floor (by simpa using Real.one_le_rpow one xpos.le)
  have hr := stretch_one b.ρ n
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hr lanePos)
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have size : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (teams.trans nn) ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _))
  have blockPos : 0 < blocks := Nat.ceil_pos.mpr (div_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.mul_pos cube.block_pos (pow_pos (pow_pos sy _) _))))
  have million := (Nat.mul_le_mul_left 1000000 size).trans_lt room.2.2.1
  exact ⟨sy,sb,teams,xp,size,blockPos,(Nat.le_mul_of_pos_right _ xp).trans_lt million,million⟩

/-- The actual fixed cube allocates at least one endpoint bit in each packet
bank, including a packet whose selector or supply width is zero. -/
theorem FixedCube.packet_bank_pos {K : Type*} [Field K] (cube : FixedCube K) :
    0 < Cube.Tally.bankWidth cube.pred cube.b cube.h cube.copies cube.width := by
  have ends : 0 < Fintype.card (Cube.Ends cube.pred)*(cube.h*cube.b) :=
    Nat.mul_pos Fintype.card_pos cube.block_pos
  unfold Cube.Tally.bankWidth Cube.Tally.supplyBase
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeSelectedWorkspace
section
/-! # The selected native cube allocation on the real rounded terminal arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open GeometryAdvice

/-- The demand stream is reserved before the geometry packet. Its candidate
count therefore fits the already checked geometry end, including empty rows. -/
theorem candidates_le_geometry_stop (dir : Packing.Directory.Layout) (next profile gates outputs width w : ℕ) :
    dir.candidates ≤ Allocation.stop (next+7*dir.candidates) profile gates outputs width w := by
  dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp]
  omega

/-- Primitive arrays of the concrete arena. The native router has one possible
row per candidate and one per strict symbol pair. The cell stride covers all
supplied bits, the report interval and the opaque descriptions. -/
def selectedSizes (base symbols traffic cells cables candidates teams r n profile : ℕ) : Sizes :=
  ⟨base,symbols,traffic,cells,cables,candidates+symbols.choose 2,teams,3*(r*n)^2+1,profile⟩

theorem selectedSizes_bound {base symbols traffic cells cables candidates teams r n profile : ℕ}
    (hr : 1 ≤ r) (baseFit : base ≤ 2*r*n) (sy : symbols ≤ n) (volume : traffic ≤ (r*n+1)^2)
    (cs : cells ≤ r*n) (es : cables ≤ r*n) (cand : candidates ≤ base) (team : teams ≤ n) :
    (selectedSizes base symbols traffic cells cables candidates teams r n profile).Le (4*(r*n+1)^2) := by
  have rn : n ≤ r*n := Nat.le_mul_of_pos_left _ hr
  have sq : r*n ≤ (r*n+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have pair : symbols.choose 2 ≤ (r*n+1)^2 := by
    rw [Nat.choose_two_right,pow_two]
    apply (Nat.div_le_self _ _).trans
    exact Nat.mul_le_mul ((sy.trans rn).trans (Nat.le_succ _)) ((Nat.sub_le symbols 1).trans ((sy.trans rn).trans (Nat.le_succ _)))
  have stride : (r*n)^2 ≤ (r*n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ (r*n)) 2
  have pos : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  dsimp only [selectedSizes,Sizes.Le]
  rw [Nat.mul_assoc] at baseFit
  omega

end RoutingISA.CubeArena

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- On the actual terminal cell and cable counts, one address word accommodates
the entire selected arena. The only placement input is the end of the concrete
geometry workspace, bounded by the selected cover workspace theorem. The row
extent covers the true compact directory for every placement. -/
theorem JointSchedule.eventually_selected_cube_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        0 < arena.header.d ∧ 0 < arena.header.blocks ∧ 1000000 < 2^w ∧ 1000000*X < 2^w ∧
          arena.stop < 2^w ∧ ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    eventually_selected_word cube.pred cube.b cube.h cube.copies cube.width 4 2 E,eventually_ge_atTop 1]
    with n scalars geometry selected hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  refine ⟨scalars.1,scalars.2.2.2.2.2.1,scalars.2.2.2.2.2.2.1,scalars.2.2.2.2.2.2.2,
    ?_,fun pp lp => Nat.add_le_add_right (dir.directory_length_le pp lp) _⟩
  exact selected r sizes hr tuple

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeHistogramRoom
section
/-! # Word room for every candidate histogram on the selected geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- Uniform accumulator room for all raw in-range declarations, including candidates that the
capacity or subsequent row checks reject. The independent data budget is the three live source
fields of the literal directory. -/
theorem JointSchedule.eventually_selected_histogram_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        1000000*(arena.stop+3*R*(r*n))+2*arena.stop < 2^w := by
  obtain ⟨e,fit⟩ := uniform_exponent cube.pred cube.b cube.h cube.copies cube.width
  let degree := max (2*e) 2
  let factor := 1000002*6^e+3000000
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    b.eventually_word_capacity factor degree,eventually_ge_atTop 1] with n scalars geometry words hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  let z := r*n+1
  have zz : 1 ≤ z^2 := Nat.one_le_pow _ _ (by omega)
  have six : 4*z^2+2 ≤ 6*z^2 := by omega
  have ar : arena.stop ≤ 6^e*z^(2*e) := by
    have p := (fit _ sizes tuple).trans (Nat.pow_le_pow_left six e)
    simpa only [mul_pow,← pow_mul] using p
  have roomE : z^(2*e) ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_left ..)
  have roomD : z^2 ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_right ..)
  have rb : R ≤ z := (scalars.2.2.1).trans ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _))
  have product : R*(r*n) ≤ z^2 := by rw [pow_two]; exact Nat.mul_le_mul rb (Nat.le_succ _)
  have stop := ar.trans (Nat.mul_le_mul_left _ roomE)
  have data := product.trans roomD
  apply lt_of_le_of_lt _ words.2.2.1
  dsimp only [factor]
  rw [Nat.add_mul]
  calc
    _ = 1000002*arena.stop+3000000*(R*(r*n)) := by ring
    _ ≤ 1000002*(6^e*z^degree)+3000000*z^degree := Nat.add_le_add (Nat.mul_le_mul_left _ stop) (Nat.mul_le_mul_left _ data)
    _ = _ := by ring

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedEpochTags
section
/-! # Private birth observations after one entire compiled enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (F : Epoch.{u} deep ht good V w) (rows : F.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (layout : F.FieldRows rows oldPort nextPort)
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)


include layout in
/-- All retained private tapes in the active outer epoch implement the
specialized tag on every local input, while enforcing precisely the original
independent choices at its retained child hosts. -/
theorem privatePrograms_tagModels (tag : ∀ j : Fin (fan S), @Tracked _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j : Fin (fan S), (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge oldPort (old j) (@Tracked.tags _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp _ (tag j)) num (pred j)) (q : F.F.Hist (F.run c).flat) :
    TagModels (F.term c q).val.pack.layout (F.term c q).val.rows.edge nextPort
      (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num
      (carryPred (enrichedEpochHosts (F.run c) F.saveNames q).site (fun v => pred v.1 v.2)) := by
  let : Fintype (Port (fan S) Team t) := Replay.batchFinite (fan S) Team t
  let : Fintype (Port (fan S) Team (t+1)) := Replay.batchFinite (fan S) Team (t+1)
  let run := F.run c
  let initial := F.installedPrivatePrograms rows c old
  let input i := EnrichedSiteReplay.installed run i (tag i)
  let kept i := enrichedInstalledHosts run.flat run.initialSites run.originalPack i
  let p i := carryPred (kept i).site (pred i)
  have model := F.F.flatPrivatePrograms_tagModels F.saveNames rows layout.layout y hy pos num run.flat initial input p
    (F.installedPrivatePrograms_tagModels rows oldPort nextPort layout c old num tag pred prior) q
  let keep := normalizedHosts F.F (namesStorage F.F F.saveNames) run.flat q
  have joint : carryPred keep.site (fun v => p v.1 v.2) =
      carryPred (enrichedEpochHosts run F.saveNames q).site (fun v => pred v.1 v.2) :=
    (congrArg (carryPred keep.site) (carryPred_parallel kept (fun v => pred v.1 v.2)).symm).trans
      (carryPred_trans (Retains.parallel kept).site keep.site (fun v => pred v.1 v.2))
  have changed := TagModels.changePrivate (instFintypeProd (Fin (fan S)) (Port (fan S) P t))
    (portFintype (k:=fan S) (P:=P) (b:=t+1)) (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q))
    (Flat.portRows S.rounds (rows.ports S.rounds)) (F.F.flatPrivatePrograms F.saveNames rows (num ∘ pos) run.flat initial q)
    (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ model
  have result := TagModels.renumber (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q)) (Flat.portRows S.rounds (rows.ports S.rounds))
    (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ changed
    (F.term c q).val.rows.edge nextPort layout.outputCap layout.outputPortCap (layout.outputRows c q) layout.outputPorts
  intro v
  exact (result v).congrPred fun g => Iff.of_eq (congrFun (congrFun joint v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end
