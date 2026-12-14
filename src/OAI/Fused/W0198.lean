-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0166
import OAI.Fused.W0186
import OAI.Fused.W0173
import OAI.Fused.W0172
import OAI.Fused.W0128
import OAI.Fused.W0176

-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPrefixPhysicalPost
section
/-! # Passing the native issued report and published election to the actual post-call bound -/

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
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix a.id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits a.id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
      (PinStart.visits a.id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (PinStart.visits a.id U p).reports.val.2.2 data i.val)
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
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits a.id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {r t d link inner : ℕ} {Edge : Type} {G : Wiring teams r t d link inner n Edge} {col : Fin d → Bool}
  {wire : WireLayout (teams+1) r link} {common : List Bool}
  {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
  {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
  {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
  {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
  (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
  (origin : HeaderExterior wire common) (ext : Exterior teams r link → Bool)
  {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
  (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) (greedyOwner teams a.cube.b a.cube.s label recv incoming))
  (active : PinStart.JointPrefix a.id U)
  (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) U active))

include owned in
/-- The submitted argument and the native post-call executions share the same
original grouped source, in the order in which the local scanner actually
issued it. No check of a proposed report or subtotal is needed before its
post-call clock is charged. -/
theorem obtained_issued_post (thisPrefix : p=active agent)
    {X budget : ℕ} (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=a.cube.teams) (H:=a.p.parameters) (B:=B) a a.id U p e dir patch row D label recv incoming
      L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a a.id U p D label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B f R raw budget)
    (banked : e.output=(stages).1.val.2.2)
    (physicalLayout : L=reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=dir)
    (marked : ∀ x∈baseReports, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (reported : IssuedReportFrame a pub (v).reports.val.2.2 offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length)
    {reserve axes groups cap query guesses gates indexWidth parameters scalars : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w)
    (headEq : frame=startup.frame) (demand : ℕ)
    {boot : Memory w}
    (sourceWords : (ReaderKept startup (6+3*gates+query) indexWidth boot ((U agent).pins p.1).val.2.2 (v).owned.val.2.2 ∧
       SignedTaskArena.HeaderSeed a fields pub (SignedTaskArena.rawAddress startup reserve axes groups cap) agent.val
         (v).owned.val.2.2) ∧ ∀ count, LookupPointers (a.lookupFrame count) a.after.ids frame (F.source origin agent))
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (sf : a.DeployedFeasiblePost startup dir ctl reserve axes groups cap w query guesses gates indexWidth batch wp wd B X
      ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊
    let F₀ := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    traceCost (PinStart.afterRoute a.id U p).val.1+privateDirectoryTicks pub (PinStart.afterRoute a.id U p).val.2.2≤budget ∧
      ReaderKept startup (6+3*gates+query) indexWidth boot ((U agent).pins p.1).val.2.2 p.2.val.2.2 ∧
      ∀ (call : Returns callOwnedCells pub mac p.2.val.2.1 p.2.val.2.2)
        (run : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
        Nonempty (PinStart.PhysicalPost (d:=parameters+scalars) (width:=w) agent a P₀ L₀ F₀ H₀ pub mac call.val.2.1 call.val.2.2 run) := by
  subst p
  let reached := PinStart.issued_argument_on_pinned_prefix a a.id U (active agent) e dir patch row D
    label recv incoming L home payload eb supply privateWidth digits seed issued published
  have numbers : L.zeroAddr=a.cube.stop ∧ L.countWidth=w ∧ L.parameters=a.p.parameters ∧ L.gadgets=a.p.report.gadgets := by
    rw [physicalLayout]
    exact sf.report frame
  have directoryRoom : (F.dataDir.directory F.privatePlacement F.livePlacement).length ≤ a.cube.maxRows := by
    rw [directory]
    exact (Nat.le_add_right _ _).trans (sf.directories _ _)
  obtain ⟨argCost,protectedWords,finish⟩ := PinStart.post_on_issued_sources a U active sf.teamCount agent offsets ctl live ports F origin ext route owned
    home issued.header D.1 rfl X sf.positive sf.alphabet budget banked reached issued.allocation demand sourceWords.2
    issued.place issued.ready numbers.1 numbers.2.1.le marked reported directoryRoom startup sf.addresses fields headEq numbers.2.2
    sourceWords.1 sf.readerCopied sf.readerIndices sf.windows
  exact ⟨argCost,protectedWords,fun call run => (finish call run).map (fun paid => paid.reindex rfl sf.dimension rfl)⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedIssuedPrefixPost
section
/-! # The native frozen publication and its original tuple's pre-call and post-call clocks -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2)).Fits w
      (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2))
      (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val (((fun i => (nodes i).start) agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val (((fun i => (nodes i).start) agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2))
        (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2 data i.val)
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
variable (seed : PreparedReportInput (((fun i => (nodes i).start) agent).pub) (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val (((fun i => (nodes i).start) agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
  {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
  {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
  {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
  {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
  (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
  (origin : HeaderExterior wire common)
  {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
  (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) (greedyOwner teams a.cube.b a.cube.s label recv incoming))
  (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))

include owned in
/-- The submitted argument and the native post-call executions share the same
original grouped source, in the order in which the local scanner actually
issued it. No check of a proposed report or subtotal is needed before its
post-call clock is charged. -/
theorem obtained_published_post
    {X budget : ℕ} (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=a.cube.teams) (H:=a.p.parameters) (B:=B) a a.id (fun i => (nodes i).start) (active agent) e dir patch row D label recv incoming
      L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a a.id (fun i => (nodes i).start) (active agent) D label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B f R raw budget)
    (banked : e.output=(stages).1.val.2.2)
    (physicalLayout : L=reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=dir)
    (marked : ∀ x∈baseReports, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (reported : IssuedReportFrame a pub (v).reports.val.2.2 offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length)
    {reserve axes groups cap query guesses gates indexWidth parameters scalars : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w)
    (headEq : frame=startup.frame) (demand : ℕ)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (sf : a.DeployedFeasiblePost startup dir ctl reserve axes groups cap w query guesses gates indexWidth batch wp wd B X
      ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars)
    (dest : ℕ) (read : BootedPinStart.PublishedSourceReadback a nodes active agent startup fields dest
      (6+3*gates+query) indexWidth)
    (index₀ : Fin startup.teams) (slot : ℕ) (reference : ReferencePacket w pinBits) (copy : BroadcastFrame)
    (advice : AdviceLayout) (residentFields : Pins.ProcessorFields (startup.operands index₀ slot reference).layout)
    (copyHeader : List Bool)
    (sameLayout : (startup.operands index₀ slot reference).layout =
      G.pinLayout agent (args agent).ibase (args agent).hbase (args agent).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=residentFields) startup index₀ slot reference copy advice (pubs agent)
      (install SparseExterior.driver n (nodes agent).start.routines)
      copyHeader (processorMemory (G.processorFields agent col ext (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) (active agent).1 geo)
    (gap : ℕ)
    {netDim portCount : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} (network : Network netDim Port portWidth)
    (cell : network.Site → Fin a.cube.cells) (edgeID : network.Edge ↪ Fin a.cube.cables)
    (portID : Port ↪ Fin portCount) (originalSite : Fin F.dataDir.entries → network.Site)
    (nativePorts : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ Port) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin a F.dataDir network cell edgeID portID originalSite nativePorts startup index₀ slot reference dest gap copy copyHeader
      residentFields (pubs agent) mac (active agent).1 ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pubs agent) mac ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2)
    (issuedDir : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {writerReg writerEnd : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac writerReg
      issuedDir.val.2.2 es writerEnd after)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput)
    (base : Fin 81 → Word w) (packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension a base F.dataDir packetOrigin cables cellCount rawBase who subtotal
      fresh areaSlots gateCount outputs width off ell) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊
    let F₀ := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    PinStart.ChargedPost a.id (fun i => (nodes i).start) budget a startup (6+3*gates+query)
      indexWidth (parameters+scalars) w P₀ L₀ F₀ H₀ active agent := by
  have room : a.after.packed ≤ 2^w := by
    apply le_trans _ sf.addresses.endFit.le
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits,DiagonalTallyAllocation.AfterTasks.localBase,
      DiagonalTallyAllocation.AfterTasks.fresh,DiagonalTallyAllocation.AfterTasks.descriptors,DiagonalTallyAllocation.AfterTasks.refs]
    omega
  have lower : frame+112 ≤ a.cube.header.header := by
    rw [headEq]
    apply Nat.le_trans _ sf.addresses.position
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have words := PreparationFrame.ReturnedOwnershipAt.postInputs a nodes active agent F origin owned startup fields dest
    (6+3*gates+query) indexWidth read index₀ slot reference copy advice residentFields copyHeader sameLayout resident gap
    network cell edgeID portID originalSite nativePorts preRegs usedPin profCost sources epoch issuedDir writer written source
    base packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width off ell literal room lower
  exact obtained_issued_post a (fun i => (nodes i).start) (active agent) e dir patch row D label recv incoming L home
    payload eb supply privateWidth digits seed F origin ext route active owned rfl issued published banked physicalLayout
    directory marked reported startup fields headEq demand words sf

include owned in
/-- Read the issued report frame on the original recovered writer, including
its native row count. The same prepared report tape then supplies the complete
post. The published extension is the one installed at the signed directory. -/
theorem obtained_writer_post
    {X budget : ℕ} (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=a.cube.teams) (H:=a.p.parameters) (B:=B) a a.id (fun i => (nodes i).start) (active agent) e dir patch row D label recv incoming
      L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a a.id (fun i => (nodes i).start) (active agent) D label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B f R raw budget)
    (banked : e.output=(stages).1.val.2.2)
    (physicalLayout : L=reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=dir)
    (marked : ∀ x∈baseReports, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : FragmentRows.SparseGeometry a f offsets ctl)
    (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    {reserve axes groups cap query guesses gates indexWidth parameters scalars : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w)
    (headEq : frame=startup.frame) (demand : ℕ)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (sf : a.DeployedFeasiblePost startup dir ctl reserve axes groups cap w query guesses gates indexWidth batch wp wd B X
      ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars)
    (dest : ℕ) (read : BootedPinStart.PublishedSourceReadback a nodes active agent startup fields dest
      (6+3*gates+query) indexWidth)
    (index₀ : Fin startup.teams) (slot : ℕ) (reference : ReferencePacket w pinBits) (copy : BroadcastFrame)
    (advice : AdviceLayout) (residentFields : Pins.ProcessorFields (startup.operands index₀ slot reference).layout)
    (copyHeader : List Bool)
    (sameLayout : (startup.operands index₀ slot reference).layout =
      G.pinLayout agent (args agent).ibase (args agent).hbase (args agent).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=residentFields) startup index₀ slot reference copy advice (pubs agent)
      (install SparseExterior.driver n (nodes agent).start.routines)
      copyHeader (processorMemory (G.processorFields agent col ext (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) (active agent).1 geo)
    (gap : ℕ)
    {netDim portCount : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} (network : Network netDim Port portWidth)
    (cell : network.Site → Fin a.cube.cells) (edgeID : network.Edge ↪ Fin a.cube.cables)
    (portID : Port ↪ Fin portCount) (originalSite : Fin F.dataDir.entries → network.Site)
    (nativePorts : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ Port) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin a F.dataDir network cell edgeID portID originalSite nativePorts startup index₀ slot reference dest gap copy copyHeader
      residentFields (pubs agent) mac (active agent).1 ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pubs agent) mac ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2)
    (issuedDir : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {writerReg writerEnd : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac writerReg
      issuedDir.val.2.2 es writerEnd after)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput)
    (base : Fin 81 → Word w) (packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension a base dir packetOrigin cables cellCount rawBase who subtotal
      fresh areaSlots gateCount outputs width off ell) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊
    let F₀ := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    PinStart.ChargedPost a.id (fun i => (nodes i).start) budget a startup (6+3*gates+query)
      indexWidth (parameters+scalars) w P₀ L₀ F₀ H₀ active agent := by
  have counted := PinStart.issued_writer_report_frame a (fun i => (nodes i).start) active agent offsets ctl live ports
    F origin ext route owned writer written source e startup sf.addresses headEq geometry controls home issued.header
    issued.ready issued.place seed issued.allocation
  exact obtained_published_post a nodes active agent e dir patch row D label recv incoming L home payload
    eb supply privateWidth digits seed F origin route owned issued published banked physicalLayout directory marked counted
    startup fields headEq demand sf dest read index₀ slot reference copy advice residentFields copyHeader sameLayout
    resident gap network cell edgeID portID originalSite nativePorts preRegs usedPin profCost sources epoch issuedDir
    writer written source base packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width
    off ell (by rw [directory]; exact literal)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalWriterPostRequest
section
/-! # Fixed physical operands for each issued post-call proof -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500


/-- Fixed operands of the native post-call proof at one original prefix. -/
structure WriterPostRequest where
  /-- Directory of the published private and live tasks. -/
  directory : Packing.Directory.Layout
  /-- Base address of the routing end offsets. -/
  offsets : ℕ
  /-- First word of the 37 routing controls. -/
  control : ℕ
  /-- Address of the live-pair directory. -/
  liveStart : ℕ
  /-- Number of live ports represented by the directory. -/
  portCount : ℕ
  /-- Exterior budget stored in the packet. -/
  limit : ℕ
  /-- Time reserved for the argument preparation and private calls. -/
  budget : ℕ
  /-- Physical boot arena on this prefix. -/
  startup : StartupArena
  /-- Bit capacity of the compiled profile. -/
  reserve : ℕ
  /-- Number of cube axis labels encoded in the positive header. -/
  axes : ℕ
  /-- Number of symbols in the outer alphabet. -/
  groups : ℕ
  /-- Bound on the declaration slots of the positive header. -/
  cap : ℕ
  /-- Number of physical reader input bits. -/
  query : ℕ
  /-- Number of available reader guesses. -/
  guesses : ℕ
  /-- Number of gates in the chosen reader. -/
  gates : ℕ
  /-- Number of bits encoding the original pin index. -/
  indexWidth : ℕ
  /-- Number of parameters of the paired table. -/
  parameters : ℕ
  /-- Number of scalar identifiers in the coefficient reader. -/
  scalars : ℕ
  /-- Selected batch size. -/
  batch : ℕ
  /-- Length at which the schedule is evaluated. -/
  length : ℕ
  /-- Logarithmic exponent of the local-work bound. -/
  logPower : ℕ
  /-- Charge of the chosen reader program. -/
  readerTicks : ℕ
  /-- Exponent of the public-work schedule. -/
  alpha : ℝ
  /-- Exterior exponent used in the local-work bound. -/
  exponent : ℝ
  /-- First sort depth of the installed geometry directory. -/
  wp : ℕ
  /-- Second sort depth of the installed geometry directory. -/
  wd : ℕ
  /-- Number of digits allocated for a local packet count. -/
  privateSize : ℕ
  /-- Positive fields decoded from this prefix. -/
  fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w
  /-- The startup frame is the one given by the actual team public bank. -/
  head : frame=startup.frame
  /-- The installed widths and windows fit the task and support both final charges. -/
  feasible : a.DeployedFeasiblePost startup directory control reserve axes groups cap w query guesses gates indexWidth
    batch wp wd privateSize limit ⌈publicWork (a.cube.n+1) alpha batch length (teams+1)⌉₊
    ⌈localWork (a.cube.n+1) logPower alpha exponent batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars
  /-- Start of the routing output. -/
  destination : ℕ
  /-- The writer restores the protected banks on this actual prefix. -/
  readback : BootedPinStart.PublishedSourceReadback a nodes active agent startup fields destination
    (6+3*gates+query) indexWidth
  /-- Team slot in the startup arena. -/
  team : Fin startup.teams
  /-- Offset used to locate the advice in the team public bank. -/
  slot : ℕ
  /-- Reference packet actually installed at this team. -/
  packet : ReferencePacket w pinBits
  /-- Frame used to broadcast the reference data. -/
  copy : BroadcastFrame
  /-- Layout used to read this team’s advice. -/
  advice : AdviceLayout
  /-- The reference packet uses the pin layout of the chosen wiring. -/
  layout : (startup.operands team slot packet).layout = G.pinLayout agent (args agent).ibase (args agent).hbase (args agent).starbase
  /-- Spacing reserved between private demands. -/
  gap : ℕ
  /-- Executable budget words preceding the signed profile. -/
  base : Fin 81 → Word w
  /-- Origin stored in the signed packet. -/
  packetOrigin : ℕ
  /-- Number of physical cable positions in the extension. -/
  cables : ℕ
  /-- Number of physical cells in the extension. -/
  cells : ℕ
  /-- Address of the raw tally. -/
  rawBase : ℕ
  /-- This team’s physical ordinal. -/
  who : ℕ
  /-- Width of a subtotal word. -/
  subtotal : ℕ
  /-- Beginning of the native allocation area. -/
  fresh : ℕ
  /-- Number of available allocation slots. -/
  areaSlots : ℕ
  /-- Size of the installed geometry gate table. -/
  gateCount : ℕ
  /-- Number of output words in the located geometry table. -/
  outputs : ℕ
  /-- Physical word width recorded in the extension. -/
  width : ℕ
  /-- Offset used to stripe the literal data. -/
  off : ℕ
  /-- Width of an installed literal stripe. -/
  stripe : ℕ
  /-- The installed packet extension is the signed geometry and budget literal. -/
  literal : packet.extension=signedProfileExtension a base directory packetOrigin cables cells rawBase who subtotal
    fresh areaSlots gateCount outputs width off stripe

variable {a nodes active agent}
set_option quotPrecheck false
local notation3 (prettyPrint := false) "writer(" p ")" =>
  @obtained_writer_post (a:=a) (nodes:=nodes) (active:=active) (agent:=agent)
    (ext:=ext) (fields:=(p).fields) (headEq:=(p).head) (read:=(p).readback) (demand:=0)
    (sf:=(p).feasible) (index₀:=(p).team) (slot:=(p).slot) (reference:=(p).packet) (copy:=(p).copy)
    (advice:=(p).advice) (copyHeader:=(p).fields.bits) (sameLayout:=(p).layout) (literal:=(p).literal)
    (dir:=(p).directory) (offsets:=(p).offsets) (ctl:=(p).control) (live:=(p).liveStart)
    (ports:=(p).portCount) (X:=(p).limit) (budget:=(p).budget) (startup:=(p).startup)
    (reserve:=(p).reserve) (axes:=(p).axes) (groups:=(p).groups) (cap:=(p).cap) (query:=(p).query)
    (guesses:=(p).guesses) (gates:=(p).gates) (indexWidth:=(p).indexWidth) (parameters:=(p).parameters) (scalars:=(p).scalars)
    (batch:=(p).batch) (length:=(p).length) (logPower:=(p).logPower) (readerTicks:=(p).readerTicks) (α:=(p).alpha) (ξ:=(p).exponent)
    (wp:=(p).wp) (wd:=(p).wd) (B:=(p).privateSize)
    (dest:=(p).destination) (gap:=(p).gap) (base:=(p).base) (packetOrigin:=(p).packetOrigin) (cables:=(p).cables)
    (cellCount:=(p).cells) (rawBase:=(p).rawBase) (who:=(p).who) (subtotal:=(p).subtotal) (fresh:=(p).fresh)
    (areaSlots:=(p).areaSlots) (gateCount:=(p).gateCount) (outputs:=(p).outputs) (width:=(p).width)
    (off:=(p).off) (ell:=(p).stripe)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- The remaining evidence is the native writer, report and call data on this same prefix. -/
def WriterPostRequest.Port (q : WriterPostRequest a nodes active agent) : Prop := type_of% writer(q)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Eliminate the native residual evidence once on the abstract prefix. -/
theorem WriterPostRequest.run (q : WriterPostRequest a nodes active agent) : q.Port := writer(q)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalWriterPostLayout
section
/-! # Recover the native post-call charge across the installed layout equality -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500


variable {a nodes active agent} (request : WriterPostRequest a nodes active agent)

/-- The recorded argument, private-call and final clocks of the original team. -/
def WriterPostRequest.Charge : Prop :=
  PinStart.ChargedPost a.id (fun i => (nodes i).start) request.budget a request.startup
    (6+3*request.gates+request.query) request.indexWidth (request.parameters+request.scalars) w
    ⌈publicWork (a.cube.n+1) request.alpha request.batch request.length (teams+1)⌉₊
    ⌈localWork (a.cube.n+1) request.logPower request.alpha request.exponent request.batch request.length (teams+1)⌉₊
    (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s))
    (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s) active agent

variable {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (other : PinStart.JointPrefix b.id (fun i => (nodes i).start)) (visits : HEq active other)
    (directory : Packing.Directory.Layout) (directoryEq : request.directory=directory)
    (offsets ctl live ports : ℕ) (controlEq : request.control=ctl)

set_option maxHeartbeats 1500000 in
/-- Use the same startup, physical packet and numeric budget at an equal native
layout. The local routing arrays are those used by the receiving writer. -/
def WriterPostRequest.atLayout : WriterPostRequest b nodes other agent :=
  { directory := directory
    offsets := offsets
    control := ctl
    liveStart := live
    portCount := ports
    limit := request.limit
    budget := request.budget
    startup := request.startup
    reserve := request.reserve
    axes := request.axes
    groups := request.groups
    cap := request.cap
    query := request.query
    guesses := request.guesses
    gates := request.gates
    indexWidth := request.indexWidth
    parameters := request.parameters
    scalars := request.scalars
    batch := request.batch
    length := request.length
    logPower := request.logPower
    readerTicks := request.readerTicks
    alpha := request.alpha
    exponent := request.exponent
    wp := request.wp
    wd := request.wd
    privateSize := request.privateSize
    fields := by subst b; exact request.fields
    head := request.head
    feasible := by subst b; rw [← directoryEq,← controlEq]; exact request.feasible
    destination := request.destination
    readback := by subst b; obtain rfl := eq_of_heq visits; exact request.readback
    team := request.team
    slot := request.slot
    packet := request.packet
    copy := request.copy
    advice := request.advice
    layout := request.layout
    gap := request.gap
    base := request.base
    packetOrigin := request.packetOrigin
    cables := request.cables
    cells := request.cells
    rawBase := request.rawBase
    who := request.who
    subtotal := request.subtotal
    fresh := request.fresh
    areaSlots := request.areaSlots
    gateCount := request.gateCount
    outputs := request.outputs
    width := request.width
    off := request.off
    stripe := request.stripe
    literal := by subst b; rw [← directoryEq]; exact request.literal }

/-- Changing the native layout's name preserves the bits of the recorded header. -/
theorem WriterPostRequest.atLayout_header :
    (request.atLayout layoutEq other visits directory directoryEq offsets ctl live ports controlEq).fields.bits=request.fields.bits := by
  subst b
  obtain rfl := eq_of_heq visits
  rfl

set_option maxHeartbeats 1500000 in
/-- Transport the completed native charge back to the original issued prefix. -/
theorem WriterPostRequest.chargedOfLayout
    (done : (request.atLayout layoutEq other visits directory directoryEq offsets ctl live ports controlEq).Charge) : request.Charge := by
  subst b
  obtain rfl := eq_of_heq visits
  exact done

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalWriterPostAtOwner
section
/-! # Bind the selected physical owner in a native post-call proof -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {A : Type} [Fintype A] {D : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
variable {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
  {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
  {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
  {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
  {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
  {F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt}
  {origin : HeaderExterior wire common}
  {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
  {route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) (greedyOwner teams a.cube.b a.cube.s label recv incoming)}

variable (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
variable {a nodes active agent}

set_option quotPrecheck false
local notation3 (prettyPrint := false) "bound(" request "," receipt ")" =>
  (fun fit cells emission data patch row (E I P : Type) (points : Fintype P) entries layout home payload
      external supply privateWidth digits cursor seed =>
    (request).run fit cells emission data patch row E I P A points inferInstance D label recv incoming
      entries layout home payload external supply privateWidth digits cursor seed wire common publicAt macroAt regsAt memAt
      F origin proto amount route receipt)

set_option maxHeartbeats 1500000 in
/-- The report and call operands still to be read after the source replay and its
actual ownership history have already been bound. -/
def WriterPostRequest.AtOwner (request : WriterPostRequest a nodes active agent) : Prop := type_of% bound(request,owned)

set_option maxHeartbeats 1500000 in
/-- Fill in the source replay and its genuine ownership reading, preserving all
remaining dependent report and cell inputs. -/
theorem WriterPostRequest.runAtOwner (request : WriterPostRequest a nodes active agent)
  (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active)) :
    request.AtOwner (F:=F) (origin:=origin) (label:=label) (recv:=recv) (incoming:=incoming) := bound(request,owned)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedPostWriter
section
/-! # The original published writer used by a native post-call request -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent}
variable {D : LengthDeclaration a.cube.n a.cube.header.d} {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
    (origin : HeaderExterior wire common)

/-- The boot and ordered writer selected by the registered source, on its original physical pin return. -/
structure WriterPostRequest.PublishedWriter (request : WriterPostRequest a nodes active agent) where
  /-- Resident processor fields in the allocated packet. -/
  fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout
  /-- Memory at completion of the native geometry return. -/
  geometry : Memory w
  /-- Startup copied the registered header, processor pins and reference data into the published memory. -/
  resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
    (pubs agent) mac request.fields.bits
    (processorMemory (G.processorFields agent col ext (args agent).ibase (args agent).hbase (args agent).starbase) w)
    (regs agent) (active agent).1 geometry
  /-- Dimension of the selected physical network. -/
  dimension : ℕ
  /-- Capacity of its published port identifiers. -/
  portCount : ℕ
  /-- Physical ports of the routed network. -/
  Port : Type
  /-- Enumeration used by the signed directory. -/
  [finite : Fintype Port]
  /-- Number of bits stored on each network port. -/
  portWidth : Port → ℕ
  /-- Physical network being published. -/
  network : Network dimension Port portWidth
  /-- Map from physical sites to cube cells. -/
  cell : network.Site → Fin a.cube.cells
  /-- Cable number of every physical edge. -/
  edgeID : network.Edge ↪ Fin a.cube.cables
  /-- Published identifier of every port. -/
  portID : Port ↪ Fin portCount
  /-- Source site of each private directory entry. -/
  originalSite : Fin F.dataDir.entries → network.Site
  /-- Locations of the live ports in the network. -/
  nativePorts : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ Port
  /-- Registers at the end of the profile code. -/
  profileRegisters : Bank w
  /-- Ticks already charged for pin processing. -/
  pinCost : ℕ
  /-- Ticks already charged for profile evaluation. -/
  profileCost : ℕ
  /-- The original pin and profile publish this very directory in the native geometry memory. -/
  published : PublishedPin a F.dataDir network cell edgeID portID originalSite nativePorts request.startup
    request.team request.slot request.packet request.destination request.gap request.copy request.fields.bits
    fields (pubs agent) mac (active agent).1 ((nodes agent).pins (active agent).1).val.2.1
    ((nodes agent).pins (active agent).1).val.2.2 profileRegisters geometry pinCost profileCost
  /-- Native epoch-placement return on the same original pin state. -/
  epoch : Returns epochPlacement (pubs agent) mac ((nodes agent).pins (active agent).1).val.2.1
    ((nodes agent).pins (active agent).1).val.2.2
  /-- Native directory publication after epoch placement. -/
  directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2
  /-- Registers before the ordered writer. -/
  writerStart : Bank w
  /-- Registers after the ordered writer. -/
  writerEnd : Bank w
  /-- Memory after the ordered writer. -/
  finalMemory : Memory w
  /-- Native event trace of the ordered writer. -/
  events : List (TeamRAM.Event w)
  /-- The original physical writer begins in the actual directory publication. -/
  writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac writerStart
    directory.val.2.2 events writerEnd finalMemory
  /-- The writer implements the selected frame's directory, allocation, owners and group scan. -/
  written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer
  /-- The registered source is read from that writer's shared input. -/
  source : F.source origin agent=readings writer.sharedInput

variable {F origin}

set_option maxHeartbeats 1500000 in
/-- Recover the single typed writer from the original boot, pin, and directory
returns. The physical directory may be named using the calibrated layout. -/
def WriterPostRequest.PublishedWriter.fromPublication (request : WriterPostRequest a nodes active agent)
    {fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout}
    {geometry returned : Memory w} {x : Exterior teams r₀ link → Bool} {headerBits : List Bool}
    {pinReg : Bank w} {pinMem : Memory w}
    (headerEq : headerBits=request.fields.bits) (exteriorEq : x=ext)
    (stateEq : (pinReg,pinMem)=((nodes agent).pins (active agent).1).val.2)
    (geometryEq : geometry=returned)
    (resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
      (pubs agent) mac headerBits
      (processorMemory (G.processorFields agent col x (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) (active agent).1 returned)
    {directoryLayout : Packing.Directory.Layout} (same : F.dataDir=directoryLayout)
    {dimension ports : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} {N : Network dimension Port portWidth}
    {cell : N.Site → Fin a.cube.cells} {edgeID : N.Edge ↪ Fin a.cube.cables} {portID : Port ↪ Fin ports}
    {original : Fin directoryLayout.entries → N.Site} {live : (Fin directoryLayout.teams × Fin directoryLayout.sites) ↪ Port}
    {registers : Bank w} {pinCost profileCost : ℕ}
    (published : PublishedPin a directoryLayout N cell edgeID portID original live request.startup request.team request.slot request.packet
      request.destination request.gap request.copy headerBits fields (pubs agent) mac (active agent).1
      pinReg pinMem registers geometry pinCost profileCost)
    (epoch : Returns epochPlacement (pubs agent) mac pinReg pinMem)
    (directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {before after : Bank w} {finalMemory : Memory w} {events : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac before directory.val.2.2
      events after finalMemory)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput) : PublishedWriter F origin request := by
  have regEq := congrArg Prod.fst stateEq
  have memEq := congrArg Prod.snd stateEq
  dsimp only [Prod.fst, Prod.snd] at regEq memEq
  subst pinReg pinMem x headerBits returned directoryLayout
  exact {
    fields := fields
    geometry := geometry
    resident := resident
    dimension := dimension
    portCount := ports
    Port := Port
    finite := inferInstance
    portWidth := portWidth
    network := N
    cell := cell
    edgeID := edgeID
    portID := portID
    originalSite := original
    nativePorts := live
    profileRegisters := registers
    pinCost := pinCost
    profileCost := profileCost
    published := published
    epoch := epoch
    directory := directory
    writerStart := before
    writerEnd := after
    finalMemory := finalMemory
    events := events
    writer := writer
    written := written
    source := source }


end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedPostAtGuess
section
/-! # The original published writer on the recovered local guess -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent}
variable {D : LengthDeclaration a.cube.n a.cube.header.d} {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
    (origin : HeaderExterior wire common)

variable {F origin}

set_option maxHeartbeats 1500000 in
/-- Recover the original writer at its physical pin spelling, then identify that spelling
with the local guess of the returning joint preparation. -/
def WriterPostRequest.PublishedWriter.fromPublicationAtGuess (request : WriterPostRequest a nodes active agent)
    {g : Fin (nodes agent).start.guessWidth → Bool}
    (guessEq : g = (active agent).1)
    {fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout}
    {geometry returned : Memory w} {x : Exterior teams r₀ link → Bool} {headerBits : List Bool}
    {pinReg : Bank w} {pinMem : Memory w}
    (headerEq : headerBits=request.fields.bits) (exteriorEq : x=ext)
    (stateEq : (pinReg,pinMem)=((nodes agent).pins g).val.2)
    (geometryEq : geometry=returned)
    (resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
      (pubs agent) mac headerBits
      (processorMemory (G.processorFields agent col x (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) g returned)
    {directoryLayout : Packing.Directory.Layout} (same : F.dataDir=directoryLayout)
    {dimension ports : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} {N : Network dimension Port portWidth}
    {cell : N.Site → Fin a.cube.cells} {edgeID : N.Edge ↪ Fin a.cube.cables} {portID : Port ↪ Fin ports}
    {original : Fin directoryLayout.entries → N.Site} {live : (Fin directoryLayout.teams × Fin directoryLayout.sites) ↪ Port}
    {registers : Bank w} {pinCost profileCost : ℕ}
    (published : PublishedPin a directoryLayout N cell edgeID portID original live request.startup request.team request.slot request.packet
      request.destination request.gap request.copy headerBits fields (pubs agent) mac g
      pinReg pinMem registers geometry pinCost profileCost)
    (epoch : Returns epochPlacement (pubs agent) mac pinReg pinMem)
    (directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {before after : Bank w} {finalMemory : Memory w} {events : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac before directory.val.2.2
      events after finalMemory)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput) : PublishedWriter F origin request := by
  subst g
  exact fromPublication request headerEq exteriorEq stateEq geometryEq resident same published
    epoch directory writer written source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedWriterPost
section
/-! # The charged post-call return on the physically acquired report -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent} (request : WriterPostRequest a nodes active agent)
    {E I P A : Type} [Fintype P] [Fintype A] {J : ℕ}
    (d : EmittedReport a (fun i => (nodes i).start) agent (active agent) request.directory request.offsets
      request.control request.liveStart request.portCount E I P A request.wp request.wd request.privateSize J)
    {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    {F : PreparationFrame G wire a.cube d.declaration common col publicAt macroAt regsAt memAt}
    {origin : HeaderExterior wire common} {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
    {route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s)
      (greedyOwner teams a.cube.b a.cube.s d.label d.recv d.incoming)}

set_option quotPrecheck false
local notation3 (prettyPrint := false) "scan" => a.controlRows agent.val frame request.offsets request.control request.liveStart request.portCount
local notation3 (prettyPrint := false) "baseRows" =>
  sourceCells d.layout d.home d.payload agent.val ((scan).owner (readings d.emission.output)) d.external d.supply d.privateWidth d.digits

set_option maxHeartbeats 2200000 in
/-- Charge the native argument and private calls on this exact emitted report.
The protected banks, output registers, source writer and final clocks all
refer to the same recovered prefix. -/
theorem WriterPostRequest.finishEmitted
    (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
    (window : d.Window request.limit request.budget)
    (layout : d.layout=reportLayout a.before a.after frame request.control a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=request.directory)
    (marked : ∀ x∈baseRows, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : SparseGeometry a f request.offsets request.control)
    (controls : ∀ i : Fin 37, readings orig (request.control+i.val)=a.controls i.val)
    (source : WriterPostRequest.PublishedWriter F origin request) :
    PinStart.ChargedPost a.id (fun i => (nodes i).start) request.budget a request.startup
      (6+3*request.gates+request.query) request.indexWidth (request.parameters+request.scalars) w
      ⌈publicWork (a.cube.n+1) request.alpha request.batch request.length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) request.logPower request.alpha request.exponent request.batch request.length (teams+1)⌉₊
      (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
        (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s))
      (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s) active agent := by
  exact request.runAtOwner (label:=d.label) (recv:=d.recv) (incoming:=d.incoming) owned
    d.fit d.cells d.emission d.data d.patch d.row E I P inferInstance J d.layout d.home d.payload
    d.external d.supply d.privateWidth d.digits d.cursor d.seed d.issued window d.output_eq layout directory
    marked geometry controls source.fields source.geometry source.resident source.dimension source.portCount
    source.Port source.finite source.portWidth source.network source.cell source.edgeID source.portID source.originalSite
    source.nativePorts source.profileRegisters source.pinCost source.profileCost source.published source.epoch source.directory
    source.writerStart source.writerEnd source.finalMemory source.events source.writer source.written source.source

variable {decl₀ : LengthDeclaration a.cube.n a.cube.header.d}
    {labels : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {receiver : A → Fin a.cube.cells} {widths : A → ℕ}
    {F₀ : PreparationFrame G wire a.cube decl₀ common col publicAt macroAt regsAt memAt}
    {actualOwner : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (teams+1)}
    {route₀ : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) actualOwner}

set_option maxHeartbeats 1800000 in
/-- Use the coordinates recorded by the native report to apply the writer and
ownership of the registered frame to the very same charged emission. -/
theorem WriterPostRequest.finishRegisteredEmission
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl₀,labels,receiver,widths))
    (ownerEq : actualOwner=greedyOwner teams a.cube.b a.cube.s labels receiver widths)
    (owned : F₀.ReturnedOwnershipAt a origin ext proto amount route₀
      (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
    (window : d.Window request.limit request.budget)
    (layout : d.layout=reportLayout a.before a.after frame request.control a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F₀.dataDir=request.directory)
    (marked : ∀ x∈baseRows, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : SparseGeometry a f request.offsets request.control)
    (controls : ∀ i : Fin 37, readings orig (request.control+i.val)=a.controls i.val)
    (source : WriterPostRequest.PublishedWriter F₀ origin request) : request.Charge := by
  obtain ⟨hd,h⟩ := Prod.mk.inj coordinates
  obtain ⟨hl,h⟩ := Prod.mk.inj h
  obtain ⟨hr,hw⟩ := Prod.mk.inj h
  subst actualOwner decl₀ labels receiver widths
  exact request.finishEmitted d owned window layout directory marked geometry controls source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedWriterApplication
section
/-! # Applying the published-writer constructor to its recorded physical operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Lean Meta Elab Term PackedHistoryCircuit Evaluator TeamContraction

private def inputNames (operand : Expr) (head : Name) : MetaM (NameMap Expr) := do
  let some app ← whnfUntil operand head | throwError "expected {head}"
  let mut remain := (← getConstInfo head).type
  let mut found : NameMap Expr := {}
  for value in app.getAppArgs do
    let .forallE name _ body binder := remain | throwError "unexpected argument in {head}"
    found := found.insert (if binder.isInstImplicit then `installedInventory else name) value
    remain := body
  return found

private def operand (provided : NameMap Expr) (name : Name) : MetaM Expr := do
  let some value := provided.find? name | throwError "missing recorded input {name}"
  return value

/-- Build the physical writer from the arguments stored by this request, pin and writer trace. -/
elab (name := writerAtGuess) "writerAtGuess%" guessEq:term:max headerEq:term:max exteriorEq:term:max stateEq:term:max
    geometryEq:term:max resident:term:max same:term:max published:term:max epoch:term:max
    directory:term:max writer:term:max written:term:max source:term:max : term <= goal => do
  let pin ← elabTerm published none
  let history ← elabTerm writer none
  let held ← elabTerm resident none
  let exterior ← elabTerm exteriorEq none
  let p ← inputNames (← inferType pin) ``PublishedPin
  let h ← inputNames (← inferType history) ``WriterHistory
  let b ← inputNames (← inferType held) ``BootResidence
  let some eq ← whnfUntil (← inferType exterior) ``Eq | throwError "expected exterior equality"
  let mut values ← inputNames goal ``WriterPostRequest.PublishedWriter
  values := values.insert `x eq.getAppArgs[1]! |>.insert `returned (← operand b `after)
    |>.insert `published pin |>.insert `resident held |>.insert `writer history |>.insert `exteriorEq exterior
  for (toName, fromName) in [(`dimension,`D),(`ports,`p),(`Port,`P),(`portWidth,`bits),
      (`directoryLayout,`dir),(`headerBits,`hdr),(`g,`v),(`pinReg,`postPin),
      (`registers,`preRegs),(`geometry,`prePlace),(`pinCost,`usedPin),(`profileCost,`profCost)] do
    values := values.insert toName (← operand p fromName)
  for name in [`fields,`installedInventory,`N,`cell,`edgeID,`portID,`original,`live,`pinMem] do
    values := values.insert name (← operand p name)
  for (toName, fromName) in [(`before,`r),(`after,`t),(`finalMemory,`mt),(`events,`es)] do
    values := values.insert toName (← operand h fromName)
  let mut proofs : NameMap (TSyntax `term) := {}
  for (name, stx) in [(`guessEq,guessEq),(`headerEq,headerEq),(`stateEq,stateEq),
      (`geometryEq,geometryEq),(`same,same),(`epoch,epoch),(`directory,directory),(`written,written),(`source,source)] do
    proofs := proofs.insert name stx
  let op ← mkConstWithFreshMVarLevels ``WriterPostRequest.PublishedWriter.fromPublicationAtGuess
  let mut ty ← inferType op
  let mut args := #[]
  while let .forallE name domain body binder := ty do
    let key := if binder.isInstImplicit then `installedInventory else name
    let value ← match values.find? key, proofs.find? key with
      | some val, _ => pure val
      | none, some stx => elabTerm stx (some (domain.instantiateRev args))
      | none, none => throwError "missing physical writer argument {key}"
    args := args.push value
    ty := body
  return mkAppN op args

private def selectedApplication (source : Syntax) : TermElabM (Expr × Expr) := do
  let selected ← elabTerm source none
  let some applied ← whnfUntil (← inferType selected) ``PreparationFrame.SelectedLookupSites |
    throwError "expected installed lookup sites"
  return (selected, applied)

/-- Read the writer receipt using the complete inventory carried by the selected site. -/
elab (name := recordedWriters) "recordedWriters%" source:term:max : term => do
  let (selected, native) ← selectedApplication source
  return mkAppN (mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteWriters native.getAppFn.constLevels!)
    (native.getAppArgs.push selected)

/-- Keep the installed lookup's geometry and physical evidence while varying its wire, alignment, and frame. -/
elab (name := frameSelectionLike) "frameSelectionLike%" source:term:max : term => do
  let (_, applied) ← selectedApplication source
  let head := applied.getAppFn
  let args := applied.getAppArgs
  let prefixSize := args.size - 4
  let fixed := mkAppN head (args.extract 0 prefixSize)
  forallBoundedTelescope (← inferType fixed) (some 3) fun dynamic rest => do
    let names ← dynamic.mapM fun e => e.fvarId!.getUserName
    unless names == #[`wire,`same,`F] do
      throwError "expected wire, alignment and frame, found {names.toList}"
    let .forallE name _ _ _ ← whnf rest | throwError "expected selected site evidence"
    unless name == `evidence do throwError "expected selected site evidence, found {name}"
    mkLambdaFVars dynamic (mkApp (mkAppN fixed dynamic) args.back!)

/-- Specialize a family on selected frames to the original wire, alignment, frame, and selected sites. -/
elab (name := atOriginalFrame) "atOriginalFrame%" family:term:max source:term:max : term => do
  let (chosen, applied) ← selectedApplication source
  let args := applied.getAppArgs
  let tail := args.extract (args.size - 4) (args.size - 1)
  return mkAppN (← elabTerm family none) (tail.push chosen)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end
