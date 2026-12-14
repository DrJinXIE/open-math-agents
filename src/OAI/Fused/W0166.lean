-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0154
import OAI.Fused.W0152
import OAI.Fused.W0146
import OAI.Fused.W0117
import OAI.Fused.W0106
import OAI.Fused.W0142
import OAI.Fused.W0156
import OAI.Fused.W0012

-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredWriterFacts
section
/-! # The writer certificate on the exact registered source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

/-- The writer returned by the selected lookup has the publication frame's
directory, both placements, owner map, group map and pin addresses. -/
theorem PreparationFrame.SelectedLookupSites.returnedSiteWriters
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :
    ReturnedWriters task.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) (chosen.returnedSite x u).receipt.history := by
  have p := chosen.projection
  rw [p.directory,p.privatePairs,p.livePairs,p.owned,p.groupNumber,p.input,p.column,p.reference]
  exact (chosen.returnedSite x u).receipt.done

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedSparseReportSource
section
/-! # A saved physical argument source on the particular attained public owner schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5200 in
/-- Bind the native sparse input to the owner array selected by this actual
public weight run. The pre-scan records and original marks use only the genuine
physical grouping. The report and argument share a source with the caller's
previously recovered private-cell roster. -/
theorem SparseEmission.sourcesOnScheduledPrefix
    (native : PinStart.SparseSource id U p)
    (roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source)
    (owned : native.source.owned=os) (tasks : native.source.tasks=task)
    (facts : ReachedReportCells (n:=n) e patch row dir.description) (address : patch.built=(stages).2.1.val.2.2)
    {profile : ℕ → ℕ} {group : Fin a.cube.header.d → Fin (teams+1)}
    {family : TeamRows.Returns (Fin (teams+1)) a.cube w} {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    (schedule : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube frame D.1.val) (LocalRow.teamLayout a.cube teams) profile assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube frame D.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h D label recv incoming)
    {headerBits : ℕ} (header : Fin J → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port (f).host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (a.cube.cells+1))
    (site : Fin ns → Fin (a.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit))
    (pubRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1) ≤ 2^wp)
    (descRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1) ≤ 2^wd)
    (counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (R).cells, (R).owner raw c=(R).team → ∀ j,
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length ≤ dir.description)
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q)
    (sourceMarks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B) :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
      wp wd copies H B native.source f (readings orig) R raw,
      ProducedRoster a R raw S.places S.geometry S.extra native.source ∧
      PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
      S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports := by
  have axis : chosen a.cube.b a.cube.s assignment.1=D.1 := congrArg Prod.fst observed.observed.1
  have source (c : Fin a.cube.cells) : readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(group (label c D.1)).val := by
    rw [ownerWord c,axis,observed.allocation]
  have real := (v).scheduledOwners_at_emission a home header label recv incoming observed schedule image
    room place ready seed alloc e ptr source
  have legal : passesLengths a.cube.b a.cube.s assignment.1 D := (passesLengths_iff ..).mpr observed.observed.1.symm
  have scheduleOwner : scheduledCellOwner a.cube D label assigned=(fun c => (group (label c D.1)).val) := by
    funext c
    exact (greedyOwner_stored schedule assignment.1 legal label recv incoming image (label c D.1)).trans
      (congrArg (fun h => (h (label c D.1)).val) observed.allocation)
  have marks : ((c : {c : Fin a.cube.cells // scheduledCellOwner a.cube D label assigned c=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B := scheduleOwner ▸ sourceMarks
  obtain ⟨S,scanned,prepared⟩ := SparseReportSources.reachedFromRoster id U p e dir patch row D label recv incoming assigned
    L home payload eb supply privateWidth digits tape position seed rfl facts address N host edge port ord cables pp lp physicalRows
    located boxRows bundleEntry sentTo literal descriptionFits pairBound template site arg emit shape pubRoom descRoom counts fieldDigits
    body real rfl tailTable alloc emitExtras marks native roster owned tasks
  exact ⟨S,SparseReportSources.LocalReadback.returnedRoster S patch.placed patch.geometry patch.extra field baseRow seed (v).reports
    (visitedReportRows_scan R raw baseRow).symm roster prepared scanned⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedArgumentWindow
section
/-! # The clock and the private report roster on the same attained schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5500 in
/-- Physical data saved when the signed arguments were produced on this very
prefix. Its packet, source rows and original marks are independent of the RAM
word array subsequently used to charge their public ownership schedule. -/
structure SparseEmission.IssuedReportData where
  /-- The sparse input retained from this actual argument prefix. -/
  native : PinStart.SparseSource id U p
  /-- The source compiler's original placed cells on this very input. -/
  roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source
  /-- Exact compressed inputs of the compact producer. -/
  owned : native.source.owned=os
  /-- Exact tasks submitted to the native dispatcher. -/
  tasks : native.source.tasks=task
  /-- Order, range, layout and private bounds of the emitted cell packets. -/
  facts : ReachedReportCells (n:=n) e patch row dir.description
  /-- The patched word image at the true typed-arguments cut. -/
  address : patch.built=(stages).2.1.val.2.2
  /-- Original observed processor of each frozen group. -/
  group : Fin a.cube.header.d → Fin (teams+1)
  /-- Native family of all owned-group program returns. -/
  family : TeamRows.Returns (Fin (teams+1)) a.cube w
  /-- The symbols shared by the physical processor histories. -/
  rowBits : Symbols a.cube.header.d → List Bool
  /-- The actual selected route and its source-side observations. -/
  assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner
  /-- That route has the observed declaration, group owners and tape lengths. -/
  observed : ObservedOwned a.cube D group family physOwner rowBits assignment
  /-- Bit width of the report's physically opened source header. -/
  headerBits : ℕ
  /-- The header of each original bundled source. -/
  header : Fin J → Packing.BottomReports.BundleHeader
  /-- The opened controls and report array fit the selected native arena. -/
  room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w
  /-- Authentic control placement before the returned reports. -/
  place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    a.cube a.before frame (readings (v).owned.val.2.2)
  /-- Physical opened input at the owned program return. -/
  ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    frame (readings (v).owned.val.2.2) w
  /-- Published control pointer read by the sparse emitter. -/
  pointer : readings orig (frame+92)=ctl
  /-- Owner numbers read from the pinned host, before the sparse compiler runs. -/
  ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
    ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val
  /-- Dimension of the actual sewn network. -/
  dim : ℕ
  /-- Number of static public geometry slots. -/
  sites : ℕ
  /-- Range of the supplied edge numbering. -/
  edges : ℕ
  /-- Range of the supplied port numbering. -/
  portCount : ℕ
  /-- Number of crossing cables in the allocated order. -/
  crossings : ℕ
  /-- Native bit width at each port. -/
  bits : P → ℕ
  /-- The network underlying the transmitted rows. -/
  network : Network dim P bits
  /-- Cell containing each site. -/
  host : network.Site → Fin a.cube.cells
  /-- The physical index of each edge. -/
  edge : network.Edge ↪ Fin edges
  /-- The physical index of each port. -/
  port : P ↪ Fin portCount
  /-- Stable enumeration of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin crossings
  /-- The native cable rows represent the same numbered network. -/
  cables : CableRows network host edge port (f).host (readings orig)
  /-- Original private-entry placement read by the native directory. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Live-entry placement read by the same directory. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- The serialized physical raw rows of the fragment emitter. -/
  physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory privatePlacement livePlacement
  /-- Every transmitted bit has its real target and width in the directory. -/
  locations : RowLocations (dir.directory privatePlacement livePlacement) (Fin.val : Fin a.cube.cells → ℕ) recv incoming
  /-- Distinct hidden boxes occupy distinct original input entries. -/
  boxRows : dir.OriginalBoxRows privatePlacement (fun c : Fin a.cube.cells => patch.placed c.val)
  /-- The original source ordinal of each reported bundle. -/
  bundleEntry : Fin J ↪ Fin dir.entries
  /-- A source bundle is delivered to the cell housing its actual site. -/
  sentTo : ∀ j, (privatePlacement (bundleEntry j).val).1=(home j).val
  /-- Positive literal capacity in the transmitted private input. -/
  literal : 0<dir.literal/2
  /-- Original descriptions fit their literal slot. -/
  descriptionFits : dir.description≤dir.literal/2
  /-- Crossing bits fit each selected block of the true host group pair. -/
  pairBound : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair≤a.cube.header.blocks*(a.cube.h*a.cube.b)
  /-- The real public template, including its physically allocated spare row. -/
  template : LiveWords.Template E I (Fin dir.entries) sites (a.cube.cells+1)
  /-- Cell location of each native public template slot. -/
  site : Fin sites → Fin (a.cube.cells+1)
  /-- Actual values of ordinary geometry parameters. -/
  arg : E → ℕ
  /-- Values of the emitted static operands. -/
  emit : Fin sites → I → ℕ
  /-- Source packets agree with the complete published template. -/
  shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit)
  /-- Both sentinels and the full public word sort fit this depth. -/
  publicRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1)≤2^wp
  /-- Both sentinels and all geometry descriptors fit their sort depth. -/
  descriptorRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1)≤2^wd
  /-- Every cell has the declared gadget count vector. -/
  counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets
  /-- Its published count fields have the native width. -/
  digitsFit : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth
  /-- Original box descriptions fit the submitted source rows. -/
  body : ∀ c < (R).cells, (R).owner raw c=(R).team → ∀ j,
    (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤dir.description
  /-- Sparse and report programs address the same tail-width table. -/
  tailTable : a.before.tailWidths=L.tailWidths
  /-- Native pre-scan allocation on the physical original rows. -/
  allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q
  /-- Exact supplemental records emitted from these original report sources. -/
  extras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q
  /-- Each use on an original selected cell belongs to its unique marked power slot. -/
  marks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions
    (((baseRow c.val.val).withTape (seed.returnedTape (PinStart.visits id U p).reports) (position c.val.val)).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B

variable {X budget : ℕ}
    (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies) (H:=H) (B:=B)
      a id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a id U p D label recv incoming X dir.description wp wd copies H B
      (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output) budget)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The funded receipt on the fixed published grouping, fixed public owner RAM,
and fixed saved sparse source. Their other readbacks remain available directly. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_at_publication :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming published.assigned agent.val dir.description
        wp wd copies H B issued.native.source f (readings orig) R raw,
      ProducedRoster a R raw S.places S.geometry S.extra issued.native.source ∧
      PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
      S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
      traceCost (PinStart.afterRoute id U p).val.1+
        privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source⟩ := SparseEmission.sourcesOnScheduledPrefix a id U p e dir patch row D label recv incoming
    published.assigned L home payload eb supply privateWidth digits seed issued.native issued.roster issued.owned issued.tasks
    issued.facts issued.address issued.observed published.scheduled published.image issued.header issued.room issued.place
    issued.ready issued.pointer issued.ownerWord issued.network issued.host issued.edge issued.port issued.order issued.cables
    issued.privatePlacement issued.livePlacement issued.physicalRows issued.locations issued.boxRows issued.bundleEntry
    issued.sentTo issued.literal issued.descriptionFits issued.pairBound issued.template issued.site issued.arg issued.emit
    issued.shape issued.publicRoom issued.descriptorRoom issued.counts issued.digitsFit issued.body issued.tailTable
    issued.allocation issued.extras issued.marks
  exact ⟨S,roster,prepared,source,published.charge (Fin dir.entries) E I P issued.native S roster q prepared⟩

include issued published in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The schedule, sparse packet, report assignment and argument cost belong to
one reached branch of the pinned native computation. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_on_pinned_prefix :
    ∃ prof assigned : ℕ → ℕ, ∃ native : PinStart.SparseSource id U p,
      ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
        wp wd copies H B native.source f (readings orig) R raw,
        GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube frame D.1.val) (LocalRow.teamLayout a.cube teams) prof assigned ∧
        GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube frame D.1.val) prof a.cube.header.blocks
          a.cube.b a.cube.K a.cube.h D label recv incoming ∧
        (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned ∧
        ProducedRoster a R raw S.places S.geometry S.extra native.source ∧
        PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
        S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
        traceCost (PinStart.afterRoute id U p).val.1+
          privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source,cost⟩ := PinStart.issued_argument_at_publication a id U p e dir patch row D label recv
    incoming L home payload eb supply privateWidth digits seed issued published
  exact ⟨published.profile,published.assigned,issued.native,S,published.scheduled,published.image,published.pass,roster,
    prepared,source,cost⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedReportTransport
section
/-! # Relabelling the report issued on one actual argument prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix a.id)
    (dir : Packing.Directory.Layout) (offsets ctl live ports : ℕ) (E I P A : Type)
    [Fintype P] [Fintype A] (wp wd B J : ℕ)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "vis" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (vis).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings orig)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val ((U u).pub 0).val offsets ctl live ports
local notation3 (prettyPrint := false) "stages" =>
  (argumentVisitsEquiv (U u).pub (CompactMachine.install SparseExterior.driver n (U u).routines)
    (vis).reports.val.2.1 orig).symm (vis).arguments

/-- The report issuer's actual emitter and its dependent operands, including the
original report seed and the roster returned at that emitter's argument cut. -/
structure EmittedReport where
  /-- The returned memory fits the fragment layout decoded from its own controls. -/
  fit : (fr).Fits w (readings orig)
  /-- The decoded layout has exactly the cells reserved by the signed arena. -/
  cells : a.fragments.cells=(fr).cells
  /-- The actual emitter and bucket program on the returned reports. -/
  emission : SparseEmission a fr orig fit cells
  /-- Physical bit function read to build the sparse cell rows. -/
  data : ℕ → ℕ → Bool
  /-- The placed cells and packet bodies installed by this emitter. -/
  patch : SparsePatch (w:=w) (Fin dir.entries) scan (readings emission.output)
  /-- Original cell inputs in the native compressed order. -/
  row : (i : Fin ((scan).toLayout.before (readings emission.output) a.cube.cells)) →
    SparseCell a fr orig data i.val
  /-- Lengths of the rows in the original public declaration. -/
  declaration : LengthDeclaration a.cube.n a.cube.header.d
  /-- The group labels of the original physical cells. -/
  label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d
  /-- Receiving cell for each physical incidence. -/
  recv : A → Fin a.cube.cells
  /-- Width of each incoming incidence. -/
  incoming : A → ℕ
  /-- Layout in which the original reports were formed. -/
  layout : ReportLayout
  /-- The receiving cell of each input bundle. -/
  home : Fin J → Fin a.cube.cells
  /-- The original bundles in source order. -/
  payload : Fin J → ReportBundle
  /-- The external bits counted at each source cell. -/
  external : ℕ → ℕ
  /-- The supplied bits counted at each source cell. -/
  supply : ℕ → ℕ
  /-- Width of the private argument at each source cell. -/
  privateWidth : ℕ → ℕ
  /-- Scalar report bits indexed by their original positions. -/
  digits : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool
  /-- The cursor used to open the original report tape. -/
  cursor : ReportCursor
  /-- The tape seed on the exact owned cell list scanned by the emitter. -/
  seed : PreparedReportInput (U u).pub (vis).controls.val.2.2
    (sourceCells layout home payload u.val ((scan).owner (readings emission.output)) external supply privateWidth digits)
    cursor dir.description
  /-- The input returned by the native sparse argument builder. -/
  launch : SparseEmission.NativeInputAt (team:=u.val) (frame:=((U u).pub 0).val) (offsets:=offsets) (ctl:=ctl)
    (live:=live) (ports:=ports) a.id U p emission patch row dir.description
  /-- The physical report assembled for that same input. -/
  issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=a.cube.teams)
    (H:=a.p.parameters) (B:=B) a a.id U p emission dir patch row declaration label recv incoming
    layout home payload external supply privateWidth digits seed
  /-- Issuer and argument builder observed exactly the same native source. -/
  native_eq : issued.native=launch.native
  /-- The bucket registers equal the registers at the actual returned stage. -/
  bank_eq : emission.bank=(stages).1.val.2.1
  /-- The bucket RAM equals the RAM at the actual returned stage. -/
  output_eq : emission.output=(stages).1.val.2.2

variable {a U u p dir offsets ctl live ports E I P A wp wd B J}
local notation3 (prettyPrint := false) "rowAt(" task "," run ")" =>
  EmittedReport task U u run dir offsets ctl live ports E I P A wp wd B J

/-- The argument window uses the word array produced by this report's emitter. -/
abbrev EmittedReport.Window (d : rowAt(a,p)) (X budget : ℕ) :=
  PinStart.PublishedArgumentWindow a a.id U p d.declaration d.label d.recv d.incoming X dir.description
    wp wd a.cube.teams a.p.parameters B fr scan (readings d.emission.output) budget

/-- Relabel every operand together at an equal layout on the same recorded prefix. -/
def EmittedReport.reindex (d : rowAt(a,p)) {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (q : (U u).Prefix b.id) (same : HEq p q) : rowAt(b,q) := by
  subst b
  obtain rfl := eq_of_heq same
  exact d

/-- Any further dependent observation on the report, including the published window
with its specified profile and assignment, travels with the same emitter. -/
def EmittedReport.reindexWith (d : rowAt(a,p))
    (Q : (b : SignedTaskArena.Layout) → (q : (U u).Prefix b.id) → rowAt(b,q) → Sort*)
    {b : SignedTaskArena.Layout} (layoutEq : a=b) (q : (U u).Prefix b.id) (same : HEq p q)
    (observed : Q a p d) : Q b q (d.reindex layoutEq q same) := by
  subst b
  obtain rfl := eq_of_heq same
  exact observed

/-- The report's original seed, launch, issued data and roster all have their
original values after relabelling. The untyped RAM outputs are literally equal. -/
theorem EmittedReport.reindex_observations (d : rowAt(a,p)) {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (q : (U u).Prefix b.id) (same : HEq p q) :
    let d' := d.reindex layoutEq q same
    d'.emission.output=d.emission.output ∧ d'.emission.bank=d.emission.bank ∧
      d'.layout=d.layout ∧ d'.payload=d.payload ∧ HEq d'.seed d.seed ∧
      HEq d'.launch d.launch ∧ HEq d'.issued d.issued ∧ HEq d'.issued.roster d.issued.roster := by
  subst b
  obtain rfl := eq_of_heq same
  exact ⟨rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

section Publication

variable (dir : Packing.Directory.Layout) (origin : ℕ)
local notation3 (prettyPrint := false) "offsetAt(" c ")" =>
  (Packing.RoutingOutputs.bases origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries).ends
local notation3 (prettyPrint := false) "controlAt(" c ")" =>
  Packing.RoutingOutputs.controlsBase origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries ports
local notation3 (prettyPrint := false) "liveAt(" c ")" =>
  (Packing.RoutingOutputs.bases origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries).livePairs
local notation3 (prettyPrint := false) "publishedRow(" c "," run ")" =>
  EmittedReport (c : SignedTaskArena.Layout × ℕ × ℕ).1 U u run dir offsetAt(c) controlAt(c) liveAt(c)
    ports E I P A wp wd B J

/-- Relabel the task and the physical rectangle used for the three row
addresses together, preserving any observation on the original report. -/
def EmittedReport.reindexPublication {before after : SignedTaskArena.Layout × ℕ × ℕ}
    {source : (U u).Prefix before.1.id} (d : publishedRow(before,source))
    (Q : (c : SignedTaskArena.Layout × ℕ × ℕ) → (q : (U u).Prefix c.1.id) → publishedRow(c,q) → Sort*)
    (eq : before=after) (q : (U u).Prefix after.1.id) (same : HEq source q)
    (observed : Q before source d) : (report : publishedRow(after,q)) ×' Q after q report := by
  subst after
  obtain rfl := eq_of_heq same
  exact ⟨d,observed⟩

/-- Even when the report addresses are rewritten with the network rectangle,
the emitter, issued source, native roster and its attached witness are precisely
the ones originally returned on this prefix. -/
theorem EmittedReport.reindexPublication_preserves {before after : SignedTaskArena.Layout × ℕ × ℕ}
    {source : (U u).Prefix before.1.id} (d : publishedRow(before,source))
    (Q : (c : SignedTaskArena.Layout × ℕ × ℕ) → (q : (U u).Prefix c.1.id) → publishedRow(c,q) → Sort*)
    (eq : before=after) (q : (U u).Prefix after.1.id) (same : HEq source q)
    (observed : Q before source d) :
    let moved := d.reindexPublication dir origin Q eq q same observed
    moved.1.emission.output=d.emission.output ∧ moved.1.emission.bank=d.emission.bank ∧
      HEq moved.1.seed d.seed ∧ HEq moved.1.launch d.launch ∧ HEq moved.1.issued.roster d.issued.roster ∧
      HEq moved.2 observed := by
  subst after
  obtain rfl := eq_of_heq same
  exact ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

end Publication

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedWindowTransport
section
/-! # The charged window on the very same relabelled emitter return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

/-- The original public-directory return and assignment still certify the
window on the jointly relabelled emitter, seed, native launch and report data.
Both observations are retained on that report's emitted words. -/
theorem EmittedReport.reindex_issued_window
    {teams n w X budget offsets ctl live ports wp wd B J : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A Z : Type} [Fintype P] [Fintype A] (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    (layout : a=b) (same : HEq p q) (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : ∃ z assigned, observed z assigned ∧ ∃ win : d.Window X budget,
      win.profile=profile z ∧ win.assigned=assigned) :
    ∃ z assigned, observed z assigned ∧ ∃ win : (d.reindex layout q same).Window X budget,
      win.profile=profile z ∧ win.assigned=assigned := by
  obtain ⟨z,assigned,ran,win,auth⟩ := source
  let next := d.reindexWith (fun _ _ report =>
    {payment : report.Window X budget // payment.profile=profile z ∧ payment.assigned=assigned})
    layout q same ⟨win,auth⟩
  exact ⟨z,assigned,ran,next.val,next.property⟩

/-- Attach a registered window at the construction of the real report. The
declaration and three native packet arrays are those used in its issued data,
and the relabelled window refers to its very same emitted RAM. -/
theorem EmittedReport.reindex_issued_packet
    {teams n w X budget offsets ctl live ports wp wd B J : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A Z : Type} [Fintype P] [Fintype A] (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    (layout : a=b) (same : HEq p q) {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : ∃ z assigned, observed z assigned ∧ ∃ win :
      PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd a.cube.teams a.p.parameters B
        (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget,
        win.profile=profile z ∧ win.assigned=assigned) :
    ∃ z assigned, observed z assigned ∧
      (∃ win : d.Window X budget, win.profile=profile z ∧ win.assigned=assigned) ∧
      ∃ win : (d.reindex layout q same).Window X budget, win.profile=profile z ∧ win.assigned=assigned := by
  obtain ⟨declAt,rest⟩ := Prod.mk.inj coordinates
  obtain ⟨labelAt,rest⟩ := Prod.mk.inj rest
  obtain ⟨recvAt,widthAt⟩ := Prod.mk.inj rest
  subst decl
  subst label
  subst recv
  subst incoming
  obtain ⟨z,assigned,runs,win,auth⟩ := source
  let next := d.reindexWith (fun _ _ report =>
    {payment : report.Window X budget // payment.profile=profile z ∧ payment.assigned=assigned})
    layout q same ⟨win,auth⟩
  exact ⟨z,assigned,runs,⟨win,auth⟩,next.val,next.property⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPairedIssuedWindow
section
/-! # The original schedule and the window on its jointly deployed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

variable {teams n w offsets ctl live ports wp wd B J os' ctl' live' ports' : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A : Type} [Fintype P] [Fintype A]

local notation3 (prettyPrint := false) "old" => EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J
local notation3 (prettyPrint := false) "new" => EmittedReport b U u q dir os' ctl' live' ports' E I P A wp wd B J

/-- The emitter, patched bank, issued rows and the full native issue record
belong to the initial report, including their dependent indices. -/
structure EmittedReport.OriginalPackets (d : old) (placed : new) : Prop where
  emission : HEq placed.emission d.emission
  patch : HEq placed.patch d.patch
  rows : HEq placed.row d.row
  issued : HEq placed.issued d.issued

/-- Both allocations use the original report return and the same replayed
directory assignment. The executable operands remain those of the original
report through the change of layout and of the three public addresses. -/
def EmittedReport.WindowPair (d : old) (placed : new) (X budget : ℕ) {Z : Type}
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop) : Prop :=
  placed.emission.output=d.emission.output ∧ placed.emission.bank=d.emission.bank ∧
  HEq placed.seed d.seed ∧ HEq placed.launch d.launch ∧ HEq placed.issued.roster d.issued.roster ∧
  ∃ z assigned, observed z assigned ∧
    (∃ win : d.Window X budget, win.profile=profile z ∧ win.assigned=assigned) ∧
    ∃ win : placed.Window X budget, win.profile=profile z ∧ win.assigned=assigned ∧ d.OriginalPackets placed

/-- The original report's argument return fits the selected budget. -/
theorem EmittedReport.WindowPair.plannerWindow {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : Nonempty (d.Window X budget) := by
  obtain ⟨_,_,_,⟨win,_⟩,_⟩ := pair.2.2.2.2.2
  exact ⟨win⟩

/-- The jointly deployed report has the same charged argument window. -/
theorem EmittedReport.WindowPair.deployedWindow {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : Nonempty (placed.Window X budget) := by
  obtain ⟨_,_,_,_,win,_⟩ := pair.2.2.2.2.2
  exact ⟨win⟩

/-- The window pair retains the complete named emitter and report inputs. -/
theorem EmittedReport.WindowPair.originalPackets {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : d.OriginalPackets placed := by
  obtain ⟨_,_,_,_,_,_,_,same⟩ := pair.2.2.2.2.2
  exact same

/-- The charged directory and its observations on a particular emitted bank. -/
def EmittedReport.CandidateWindow (d : old) (X budget : ℕ) {Z : Type}
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop) : Prop :=
  ∃ z assigned, observed z assigned ∧ ∃ win :
      PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd a.cube.teams a.p.parameters B
        (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget,
        win.profile=profile z ∧ win.assigned=assigned

/-- Supply the registered native charge to the genuine joint report transport,
after identifying the four coordinate fields of the funded source packet. -/
theorem EmittedReport.deploy_issued_packet (d : old) {X budget : ℕ} {Z : Type}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : d.CandidateWindow X budget decl label recv incoming profile observed)
    (move : ∀ {T : Type} (header : T → ℕ → ℕ) (returned : T → (ℕ → ℕ) → Prop),
      d.WindowPair d X budget header returned → (placed : new) ×' d.WindowPair placed X budget header returned) :
    Nonempty ((placed : new) ×' d.WindowPair placed X budget profile observed) := by
  obtain ⟨z,assigned,ran,paid,_⟩ := d.reindex_issued_packet (q:=p) rfl HEq.rfl coordinates profile observed source
  obtain ⟨win,headerAt,assignedAt⟩ := paid
  exact ⟨move profile observed ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,z,assigned,ran,⟨win,headerAt,assignedAt⟩,
    win,headerAt,assignedAt,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩⟩

section Rectangle

variable (dir : Packing.Directory.Layout) (base : ℕ) {before after : SignedTaskArena.Layout × ℕ × ℕ}
local notation3 (prettyPrint := false) "table(" c ")" => Packing.RoutingOutputs.bases base c.2.2 c.2.1 dir.entries
local notation3 (prettyPrint := false) "ctrl(" c ")" =>
  Packing.RoutingOutputs.controlsBase base c.2.2 c.2.1 dir.entries ports
local notation3 (prettyPrint := false) "row(" c "," run ")" =>
  EmittedReport c.1 U u run dir (table(c)).ends ctrl(c) (table(c)).livePairs ports E I P A wp wd B J

/-- Deploy the authentic issued window with the true report when both the task
and the physical rectangle feeding its addresses are relabelled. -/
theorem EmittedReport.deploy_issued_rectangle {p₀ : (U u).Prefix before.1.id} {p₁ : (U u).Prefix after.1.id}
    (d : row(before,p₀)) (rect : before=after) (samePrefix : HEq p₀ p₁)
    {X budget : ℕ} {Z : Type} {decl : LengthDeclaration before.1.cube.n before.1.cube.header.d}
    {label : Fin before.1.cube.cells → Cube.Label (before.1.cube.n+1) before.1.cube.header.d}
    {recv : A → Fin before.1.cube.cells} {incoming : A → ℕ}
    (coords : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (charged : d.CandidateWindow X budget decl label recv incoming profile observed) :
    Nonempty ((placed : row(after,p₁)) ×' d.WindowPair placed X budget profile observed) :=
  d.deploy_issued_packet coords profile observed charged (fun headerAt returned starting =>
    EmittedReport.reindexPublication (before:=before) (after:=after) dir base d
      (fun _ _ report => d.WindowPair report X budget headerAt returned) rect p₁ samePrefix starting)

end Rectangle

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedNativeWindow
section
/-! # The paid window on the original emitted report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

variable {teams n w offsets ctl live ports wp wd B J X budget charge : ℕ}
    {a : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {dir : Packing.Directory.Layout}
    {E I P A : Type} [Fintype P] [Fintype A]

/-- A window measured on the candidate's actual output gives the original
report's window at the issuer's rate. The four coordinates identify the same
declaration, cell labels, receiving cells and incoming widths. -/
def EmittedReport.windowFromNative
    (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (rate : budget=charge)
    (window : PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B
      (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
      (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget) :
    d.Window X charge := by
  obtain ⟨declAt,rest⟩ := Prod.mk.inj coordinates
  obtain ⟨labelAt,rest⟩ := Prod.mk.inj rest
  obtain ⟨recvAt,widthAt⟩ := Prod.mk.inj rest
  subst decl label recv incoming charge
  exact window

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedReportAddresses
section
/-! # Relabelling the addresses of an already funded original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

/-- The original source facts in the funded report constructor. The emitted
RAM, original seed, issued call and saved placement use the same witness. -/
abbrev EmittedReport.FundedFacts (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    (decl : LengthDeclaration a.cube.n a.cube.header.d) (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells)
    (layout : ReportLayout) (payload : Fin J → ReportBundle) {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)) :=
  d.declaration=decl ∧ d.label=label ∧ d.recv=recv ∧ d.incoming=incoming ∧
    d.emission=emission ∧ d.home=home ∧ d.layout=layout ∧ d.payload=payload ∧ HEq d.seed seed ∧
    d.launch.native=native ∧ OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner ∧
    (∀ i,d.launch.native.logicalAt (index i)=want i) ∧ Nonempty (SavedSparsePlacement directory d.launch.native.logicalAt)

local notation3 (prettyPrint := false) "report(" idx ")" =>
  EmittedReport a U u p dir (idx : ℕ × ℕ × ℕ).1 idx.2.1 idx.2.2 ports E I P A wp wd B J

/-- The original report and any dependent observation of it survive equal
offset, control, and live table addresses on the same task and prefix. -/
def EmittedReport.reindexExactAddressesWith {before after : ℕ × ℕ × ℕ} (same : before=after)
    (Q : (k : ℕ × ℕ × ℕ) → report(k) → Sort*) (d : report(before)) (receipt : Q before d) :
    (moved : report(after)) ×' Q after moved := by
  subst after
  exact ⟨d,receipt⟩

/-- In particular the moved emitter and its seed, launch, patch, issued
roster and the accompanying receipt are the ones in the original return. -/
theorem EmittedReport.reindexExactAddressesWith_keeps {before after : ℕ × ℕ × ℕ} (same : before=after)
    (Q : (k : ℕ × ℕ × ℕ) → report(k) → Sort*) (d : report(before)) (receipt : Q before d) :
    let moved := d.reindexExactAddressesWith same Q receipt
    moved.1.emission=d.emission ∧ HEq moved.1.seed d.seed ∧ HEq moved.1.patch d.patch ∧
      HEq moved.1.launch d.launch ∧ HEq moved.1.issued.roster d.issued.roster ∧ HEq moved.2 receipt := by
  subst after
  exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

/-- Move the complete result of the funded issuer to its equal reader
addresses, with each original source read and geometric assignment intact. -/
def EmittedReport.atReportAddresses (a : SignedTaskArena.Layout) (dir : Packing.Directory.Layout)
    (before after : ℕ × ℕ × ℕ) (ports : ℕ) (same : before=after)
    {teams n w : ℕ} {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)}
    {p : (U u).Prefix a.id} {E I P A : Type} [Fintype P] [Fintype A] {wp wd B J : ℕ}
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    {emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ} {home : Fin J → Fin a.cube.cells}
    {layout : ReportLayout} {payload : Fin J → ReportBundle} {Seed : Prop} {seed : Seed}
    {native : PinStart.SparseSource a.id U p} {owner : ℕ → ℕ} {Index : Type*} {index : Index → ℕ}
    {want : Index → CellInput} {tags rows : ℕ} {directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)}
    (source : {d : EmittedReport a U u p dir before.1 before.2.1 before.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory}) :
    {d : EmittedReport a U u p dir after.1 after.2.1 after.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory} := by
  subst after
  exact source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStoredOriginalFieldFacts
section
/-! # Coordinates, layout and payload of an original funded report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams + 1) → PinStart SparseExterior.driver n w} {u : Fin (teams + 1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

local notation "report" => EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J

/-- The original funding receipt supplies the report coordinates, its layout in the chart,
and the saved payload used to bound its marks. -/
theorem EmittedReport.payStoredOriginalFields
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n + 1) a.cube.header.d) (recv : A → Fin a.cube.cells)
    (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells) (layout chart : ReportLayout) (payload : Fin J → ReportBundle)
    (coordinates marks : report → Prop)
    (paysCoordinates : ∀ d : report, d.declaration = decl → d.label = label →
      d.recv = recv → d.incoming = incoming → coordinates d)
    (paysMarks : ∀ d : report, d.payload = payload → marks d)
    (atChart : layout = chart)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells = (fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows + 1))
    (original : {d : report // d.FundedFacts emission decl label recv incoming home layout payload
      seed native owner index want directory})
    : coordinates original.val ∧ original.val.layout = chart ∧ marks original.val := by
  obtain ⟨hDecl, hLabel, hRecv, hIncoming, _, _, hLayout, hPayload, _⟩ := original.property
  exact ⟨paysCoordinates original.val hDecl hLabel hRecv hIncoming,
    hLayout.trans atChart, paysMarks original.val hPayload⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedOriginalDemandRows
section
/-! # The same funded report on the original demand row indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

open Packing.RoutingOutputs

private theorem rowFibre_eq {C : ℕ} {before after : List Packing.Directory.Row}
    (same : before=after) {src : Fin before.length → Fin C} {dst : Fin after.length → Fin C}
    (sameReceiver : HEq src dst)
    (Family : (rows : List Packing.Directory.Row) → (Fin rows.length → Fin C) → Type*) :
    Family before src=Family after dst := by
  subst after
  obtain rfl := eq_of_heq sameReceiver
  rfl

/-- Removing the cable-count cast in the original seven-word demand table
reindexes its receiver and width together. The funded report, its native
source and saved placement all come from the same physical input. -/
noncomputable def EmittedReport.atOriginalDemandRows (a : SignedTaskArena.Layout) {dim edgeCount physicalCount portCount : ℕ}
    {Port : Type} [Fintype Port] {width : Port → ℕ} (network : Network dim Port width)
    (cell : network.Site → Fin a.cube.cells) (edge : network.Edge ↪ Fin edgeCount)
    (bound : edgeCount=physicalCount) (port : Port ↪ Fin portCount) (dir : Packing.Directory.Layout)
    (original : Fin dir.entries ↪ network.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ Port) (gap : ℕ)
    {teams n w : ℕ} {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)}
    {p : (U u).Prefix a.id} {E I P : Type} [Fintype P] {wp wd B J offsets ctl start ports : ℕ}
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    {emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
     {home : Fin J → Fin a.cube.cells}
    {layout : ReportLayout} {payload : Fin J → ReportBundle} {Seed : Prop} {seed : Seed}
    {native : PinStart.SparseSource a.id U p} {owner : ℕ → ℕ} {Index : Type*} {index : Index → ℕ}
    {want : Index → CellInput} {tags rows : ℕ} {directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)}
    {destination : dir.DestinationBounds} :
  let padded := edge.trans (finCongr bound).toEmbedding
  let reportAt (rs : List Packing.Directory.Row) (receiver : Fin rs.length → Fin a.cube.cells) :=
    {d : EmittedReport a U u p dir offsets ctl start ports E I P (Fin rs.length) wp wd B J //
      d.FundedFacts emission decl label receiver (fun i => rs[i.val].width) home layout payload seed
        native owner index want directory}
  let originalReceiver := NativeDemands.receiver network cell edge port dir original live gap destination
  let paddedReceiver := NativeDemands.receiver network cell padded port dir original live gap destination
  reportAt (NativeDemands.rows network cell padded port dir original live gap) paddedReceiver →
    reportAt (NativeDemands.rows network cell edge port dir original live gap) originalReceiver := by
  intro padded reportAt originalReceiver paddedReceiver source
  have same := NativeDemands.rows_cast_cables network cell edge bound port dir original live gap
  have receivers : HEq paddedReceiver originalReceiver := by subst physicalCount; rfl
  exact cast (rowFibre_eq same receivers reportAt) source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedEmittedReport
section
/-! # Carrying the selected original call and its geometric receipt together -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix a.id)
    (dir : Packing.Directory.Layout) (offsets ctl live ports : ℕ) (E I P A : Type)
    [Fintype P] [Fintype A] (wp wd B J : ℕ)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "vis" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (vis).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings orig)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val ((U u).pub 0).val offsets ctl live ports
local notation3 (prettyPrint := false) "stages" =>
  (argumentVisitsEquiv (U u).pub (CompactMachine.install SparseExterior.driver n (U u).routines)
    (vis).reports.val.2.1 orig).symm (vis).arguments


open CompactMachine CellMacro.Generator

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6500 in
/-- Package the same selected launch, issued input and two native return
banks. The geometric data and the original source reads remain attached to
the packet before the whole task is reindexed onto the physical arena. -/
noncomputable def EmittedReport.fromFundedSite
    {fit : (fr).Fits w (readings orig)} {cells : a.fragments.cells=(fr).cells}
    (emission : SparseEmission a fr orig fit cells)
    {data : ℕ → ℕ → Bool} (patch : SparsePatch (w:=w) (Fin dir.entries) scan (readings emission.output))
    (row : (i : Fin ((scan).toLayout.before (readings emission.output) a.cube.cells)) → SparseCell a fr orig data i.val)
    (declaration : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (layout : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (external supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (cursor : ReportCursor)
    (seed : PreparedReportInput (U u).pub (vis).controls.val.2.2
      (sourceCells layout home payload u.val ((scan).owner (readings emission.output)) external supply privateWidth digits)
      cursor dir.description)
    (launch : SparseEmission.NativeInputAt (a:=a) (team:=u.val) (frame:=((U u).pub 0).val) (offsets:=offsets)
      (ctl:=ctl) (live:=live) (ports:=ports) a.id U p emission patch row dir.description)
    {copies parameters : ℕ}
    (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies)
      (H:=parameters) (B:=B) a a.id U p emission dir patch row declaration label recv incoming layout home payload
      external supply privateWidth digits seed)
    (same : issued.native=launch.native) (banked : emission.bank=(stages).1.val.2.1)
    (emitted : emission.output=(stages).1.val.2.2) (copyCount : copies=a.cube.teams) (parameterCount : parameters=a.p.parameters)
    {tags rows₀ : ℕ} (originalDirectory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows₀+1))
    (shape : ∃ pl, TypedBatch.SourceShape pl originalDirectory ∧ patch.placed=History.Native.Terminal.placeAt pl)
    (owner : ℕ → ℕ) (owned : OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner)
    {Index : Type*} (index : Index → ℕ) (want : Index → CellInput)
    (atCell : ∀ i, launch.native.logicalAt (index i)=want i) :
    {report : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J //
      report.declaration=declaration ∧ report.label=label ∧ report.recv=recv ∧ report.incoming=incoming ∧
      report.emission=emission ∧ report.home=home ∧ report.layout=layout ∧ report.payload=payload ∧
      HEq report.seed seed ∧ report.launch.native=launch.native ∧
      OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner ∧
      (∀ i,report.launch.native.logicalAt (index i)=want i) ∧
      Nonempty (SavedSparsePlacement originalDirectory report.launch.native.logicalAt)} := by
  subst copies
  subst parameters
  let report : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J :=
    ⟨fit,cells,emission,data,patch,row,declaration,label,recv,incoming,layout,home,payload,external,supply,privateWidth,
      digits,cursor,seed,launch,issued,same,banked,emitted⟩
  refine ⟨report,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl,rfl,owned,atCell,⟨⟨?_⟩⟩⟩
  exact SparseEmission.NativeInputAt.savedPlacement a.id U p emission patch row launch shape

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end
