-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0135
import OAI.Fused.W0134
import OAI.Fused.W0120
import OAI.Fused.W0064b
import OAI.Fused.W0125
import OAI.Fused.W0101
import OAI.Fused.W0144
import OAI.Fused.W0126
import OAI.Fused.W0117
import OAI.Fused.B0299x1
import OAI.Fused.W0139
import OAI.Fused.W0136
import OAI.Fused.W0123
import OAI.Fused.W0072a
import OAI.Fused.W0088
import OAI.Fused.W0129
import OAI.Fused.W0133
import OAI.Fused.B0305x0
import OAI.Fused.W0112
import OAI.Fused.W0122
import OAI.Fused.W0098
import OAI.Fused.W0145

-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReceivedReportReaders
section
/-! # The operand readers on the native report tape for a single path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Diagonal.CellEntries DiagonalTallyCellReports NativeLedger
open scoped Classical

/-- The report tape supplies the operands in the physical cell order and native
vertex order of the given path, at the actual cursors for every team. -/
noncomputable def pathReportReaders {D C n d blocks b h K s T B : ℕ} {P : Type} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {l : ReportLayout}
    (R : ReceivedRows (fun _ : Fin T => l) C)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s)
    (hosted : ∀ j,pathCellOwner label team a (R.order j)=j.1)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ) (t : Fin T) : Type :=
  let o := R.ledgerOrder (N:=N) (cell:=cell) (H:=l.parameters) (U:=l.gadgets) (B:=B) tags words label team a hosted t
  ReportReaders (N:=N) (cell:=cell) (l:=l) (B:=B) slot tags x words label team a t
    (Orders.withNativeVertices (N:=N) (cell:=cell) (B:=B) tags words label team a t o) (R.reportedWithTape tape start)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkJointRange
section
/-! # Word and rectangle inputs to the width compiler at the chosen processor exponent -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual processor exponent selected for the diagonal argument provides the
public rectangle fits and the horizon-wide word bound for the inherited-width gates. -/
theorem JointSchedule.eventually_inheritedWidthInputs (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n s.α
      let T := epochs s.τ n
      let w := 60*logWidth r n
      WidthRanges S (d+1) T w ∧ 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n stored ranges
  intro r d copies T w
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have h : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  constructor
  · rw [hd]
    exact WidthRanges.of_ranges S ((ranges r (stretch_one ..)).2)
  · have h : 7*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := stored.2.2.1
    omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrefixSparseReportClock
section
/-! # The sparse argument and funded report source on the very same native prefix -/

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

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1
local notation3 (prettyPrint := false) "buf" => (visit).controls.val.2.2

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (dir : Packing.Directory.Layout)

set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor} (tape : ℕ → Bool) (position : ℕ → ℕ)
local notation "owner" => scheduledCellOwner a.cube D label assigned
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput (U agent).pub (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output))
      eb supply privateWidth digits) q dir.description)
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "sampledReports" => ((List.range a.cube.cells).filter (fun c => decide ((R).owner raw c=agent.val))).map (atReported)

variable (fp : ((U agent).pub 0).val=frame) (facts : ReachedReportCells (n:=n) e patch row dir.description)
    (address : patch.built=((argumentVisitsEquiv (U agent).pub (CompactMachine.install SparseExterior.driver n (U agent).routines)
      (PinStart.visits id U p).reports.val.2.1 (PinStart.visits id U p).reports.val.2.2).symm
      (PinStart.visits id U p).arguments).2.1.val.2.2)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range f.count).map (f.row (readings orig))=dir.directory pp lp)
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
    (body : ∀ c < (a.controlRows agent.val frame offsets ctl live ports).cells,
      (a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output) c=
        (a.controlRows agent.val frame offsets ctl live ports).team → ∀ j,
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length ≤ dir.description)
    (owners : ∀ c : Fin a.cube.cells, (a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output) c.val=
      scheduledCellOwner a.cube D label assigned c)
    {banks : CellBanks.Layout}
    (reportOutput : orig=(PinStart.visits id U p).reports.val.2.2)
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after banks L
      (sourceCells L home payload agent.val ((a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output)) eb supply privateWidth digits) q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows (a.controlRows agent.val frame offsets ctl live ports)
      (readings e.output) (sourceCell L home payload eb supply privateWidth digits)) q)
    (marked : ((c : {c : Fin a.cube.cells // scheduledCellOwner a.cube D label assigned c=agent.val}) ×
      UsePositions (((sourceCell L home payload eb supply privateWidth digits c.val.val).withTape tape
        (position c.val.val)).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B)

local notation3 (prettyPrint := false) "paidReports" native =>
  ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
    wp wd copies H B (PinStart.SparseSource.source native) f (readings orig) R raw,
    S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports sampledReports ∧
    PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description

include seed fp facts address cables physicalRows located boxRows sentTo literal descriptionFits pairBound shape pubRoom
  descRoom counts fieldDigits body owners reportOutput tailTable alloc emitExtras marked

set_option maxHeartbeats 2200000 in
/-- Recover the sparse and report charges from a previously saved native
submission on the same pre-call prefix. This preserves the particular chosen
argument, including other physical readbacks retained by the caller. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.ScheduleClock.SparseReportSources.reachedFromRoster (native : PinStart.SparseSource id U p)
    (roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source)
    (owned : native.source.owned=os) (tasks : native.source.tasks=task) : paidReports native := by
  have finalImage : readings (stages).2.1.val.2.2=(R).toLayout.published raw := address ▸ patch.image
  have submitted : native.source.tasks=fun j =>
      (SparseExterior.supplementalRow R raw native.source.layout field patch.placed patch.geometry patch.extra j).typed := by
    rw [roster.layout]
    exact tasks
  have orderedRows : sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits =
      visitedReportRows R raw baseRow := (visitedReportRows_scan R raw baseRow).symm
  have rowTail (j : Fin num) : (row j).tail.length=(baseRow (row j).number.val).tailWidth := by
    have selected := global_spec (R).toLayout raw j.isLt
    have owned : (R).owner raw (row j).number.val=(R).team := (facts.ownerOrder j) ▸ selected.2.1
    have width := returned_owned_width R raw baseRow (fun _ => rfl) orderedRows alloc seed
      (visit).reports (row j).number.val (row j).number.isLt owned
    have stored := (row j).tailLength
    have memory := congrArg (fun m : Memory w => readings m (a.before.tailWidths+(row j).number.val)) reportOutput
    have address := congrArg (fun base => readings (visit).reports.val.2.2 (base+(row j).number.val)) tailTable
    exact stored.symm.trans (memory.trans (address.trans width))
  let cursor (c : Fin a.cube.cells) := visitedLocalCursor R raw (atReported) q c.val
  let base (c : Fin a.cube.cells) := L.bundleTable+6*((sample) c).first
  let source (c : Fin a.cube.cells) := visitedBundleMemory R raw (atReported) q buf c.val
  have scanned := PreparedReportInput.visitedSource R raw q baseRow seed tape position
  have bind (c : Fin a.cube.cells) (owned : owner c=agent.val) :
      patch.extra c.val=bindingRows ((sample) c).bundles (cursor c) := by
    rw [emitExtras]
    exact visited_seedExtras_sampled R raw baseRow q (fun _ => rfl) tape position c.val c.isLt ((owners c).trans owned)
  have bundles (c : Fin a.cube.cells) (owned : owner c=agent.val) :
      bundleInputs w L dir.description ((sample) c).bundles (cursor c) (base c) (source c) :=
    PreparedReportInput.ownedBundleAt R raw (atReported) scanned c.val c.isLt ((owners c).trans owned)
  exact SparseReportSources.localLaunch e agent row facts.ownerOrder pub (stages).2.1.val.2.2 dir
    patch.placed patch.geometry patch.extra D label recv incoming assigned L home payload eb supply privateWidth digits
    tape position native.source roster fp finalImage owned submitted N host edge port ord cables pp lp physicalRows located
    boxRows bundleEntry sentTo literal descriptionFits pairBound template site arg emit shape pubRoom descRoom cursor base
    source rowTail counts fieldDigits body owners bind bundles marked seed

set_option maxHeartbeats 2200000 in
/-- One physical pre-call computation supplies its original native packet, its
owner roster, the proposed report rows, their funded scanner input and the
generated calls on the returned prefix memory. -/
theorem SparseEmission.launched_report_clock_on_prefix {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (last : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac bank patch.built)
    (returned : last.val.2=(visit).arguments.val.2) :
    (∃ native : PinStart.SparseSource id U p,
      native.logicalAt=logical ∧
      native.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source ∧
      native.source.count=num ∧ native.source.owned=os ∧ native.source.tasks=task ∧
      (∀ i : Fin num, native.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) ∧
      paidReports native) ∧
    ∃ out : GeneratedCells SparseExterior.driver n pub p.2.val.2.2, out.cell=logical ∧
      out.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) := by
  obtain ⟨⟨native,logicalCells,bytes,roster,len,owned,tasks,rowAt⟩,calls⟩ :=
    SparseEmission.launched_on_prefix id U p e patch row place geo limit fp word controls taskFields facts.ownerOrder facts.rank facts.publicEnd
      facts.geometry dir.description facts.originals facts.sup facts.stored facts.sizes facts.paid address last returned
  refine ⟨⟨native,logicalCells,bytes,roster,len,owned,tasks,rowAt,?_⟩,calls⟩
  exact SparseReportSources.reachedFromRoster id U p e dir patch row D label recv incoming assigned L home payload eb supply
    privateWidth digits tape position seed fp facts address N host edge port ord cables pp lp physicalRows located boxRows bundleEntry sentTo
    literal descriptionFits pairBound template site arg emit shape pubRoom descRoom counts fieldDigits body owners reportOutput
    tailTable alloc emitExtras marked native roster owned tasks

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNumberedReadback
section
/-! # Recovering a numbered packet subtotal from the routed path and its owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical

variable {D n d b h K s B T H U : ℕ} {P Team Param Gadget : Type}
    {bits : P → ℕ} {N : Network D P bits} [Fintype Team] [Fintype Param]

/-- Reading the same path and the same team for each group suffices to
recover every entry of the numbered, current-owner subtotal. -/
theorem read_nativeRow (packet : PacketPlacement Team n d b h K N) (t : Tracked Team Param Gadget B N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (u : packet.Passing t x pos)
    (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (a : Path N packet.cell n d packet.blocks b h K s) (owners : Fin d → Fin T)
    (path : u.val = a) (assigned : team ∘ packet.team a.2.2.2.1 = owners) :
    physicalRow packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos)
      (t.words.number team param scalar) packet.label owners a = packet.nativeRow t x pos u team param scalar := by
  rw [nativeRow, path, assigned]

end Diagonal.CellEntries.PacketPlacement


namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r w H U : ℕ} {P J Team Param Gadget Hidden : Type}
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {N : Network D P bits}

/-- Counts computed from the independent work bits and cube path in the
receiver's original routed input, with the team assignment of that input. -/
noncomputable def recoveredRow (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank) : Fin (r+1) → Fin (H+U) → ℕ :=
  let z := hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
    (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.1.val v.2)
  let path := rawPath N B.cell B.edgeID B.programs B.owners v.1.val v.2
  physicalRow B.slot (numberTables param scalar (source z).tags) x (fun _ => scalar ∘ pos)
    ((source z).words.number team param scalar) label (B.owners v.1.val.1) path

/-- The two coordinates recovered by the guard determine both the scalar
and the parameter subtotal of each individual receiver. -/
theorem recoveredRow_of_read (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank)
    (z : Hidden) (a : Path N B.cell n d blocks b h K s)
    (read : B.Reads host slabs mult widths hidden v z a) :
    B.recoveredRow host slabs mult widths hidden source x pos label team param scalar v =
    physicalRow B.slot (numberTables param scalar (source z).tags) x (fun _ => scalar ∘ pos)
      ((source z).words.number team param scalar) label (B.owners a.2.2.2.1) a := by
  obtain ⟨hz, ha⟩ := read
  subst z a
  rfl

/-- The packet placement in original batch indices represented by a
native directory with this scalar-label table and team numbering. -/
noncomputable def packetView (B : CoreDirectory N n d blocks b h K r) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) : PacketPlacement Team n d b h K N where
  Cell := Fin B.cells
  cell := B.cell
  blocks := blocks
  slot := B.slot
  label := label
  team := fun sel g => team.symm (B.owners sel g)

/-- Transport a returned private read to the original packet's row. Taking
the equality of placements first keeps all dependent path coordinates on
the same cell set and occupied-slot embedding. -/
theorem recoveredRow_on_packet (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank) (packet : PacketPlacement Team n d b h K N) (same : packet = B.packetView label team)
    (z : Hidden) (u : packet.Passing (source z) x pos)
    (presentation : B.Passing (source z).tags x pos = packet.Passing (source z) x pos)
    (read : B.Reads host slabs mult widths hidden v z ((Equiv.cast presentation).symm u).val) :
    B.recoveredRow host slabs mult widths hidden source x pos label team param scalar v =
      packet.nativeRow (source z) x pos u team param scalar := by
  subst packet
  let a := ((Equiv.cast presentation).symm u).val
  refine (B.recoveredRow_of_read host slabs mult widths hidden source x pos label team param scalar v z a read).trans ?_
  refine (B.packetView label team).read_nativeRow (source z) x pos u team param scalar a (B.owners a.2.2.2.1) rfl ?_
  exact funext fun g => team.apply_symm_apply _

end Cube.Physical.NativeAssignments.CoreDirectory

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The layout used by the original tagged expansion is exactly the native
directory's occupied slots, scan labels, and transported greedy teams. -/
theorem packet_eq_directoryView {Team : Type}
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (team : Team ≃ Fin (r+1)) :
    let placed := packet N cell edge port dir old live gap bounds cube team.symm hd budget
    placed = (checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget).packetView
      placed.label team := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeRead
section
/-! # The complete saved state of the native geometry, work and record-tape node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every attained histogram receives the actual geometry, both physical width
columns, and every ordered row of each true saved private program. -/
theorem node_read (base : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ j : Fin b,0<bound j.val)
    (growth : ∀ j : Fin b, InheritedBank.loadMultiplier e*(path.pattern j).record*k*bound j.val ≤ bound (j.val+1))
    (word : ∀ j : Fin b,2*bound (j.val+1)<2^w)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  let prior := fun j : Fin k => y j ∘ Sum.inl
  have hw := r.widthNode_read header leaf rect fits names position bound base positive growth word i c q old prior
    (fun j => (previous j).widths)
  let select : ((Fin k × ww i.val) ⊕ Words (A i) e.count w) → input :=
    Sum.map (fun z => (z.1,Sum.inl z.2)) id
  let oldWords := Sum.elim (fun z : Fin k × ww i.val => prior z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)
  have assigned : (Frame.initial select).eval a₀ = oldWords := by
    funext z
    cases z <;> exact Frame.initial_eval select a₀ _
  have equal : (widthStep r i S header rect fits).eval a₀ ∘ Sum.inl = (r.widthNode header rect fits i).eval oldWords ∘ Sum.inl := by
    funext z
    exact (Frame.subst_eval _ _ _ _).trans (congrArg (fun y => (r.widthNode header rect fits i).eval y (.inl z)) assigned)
  apply readWith r i S header leaf rect edgeRect fits hm c q old y (widthStep r i S header rect fits)
    names position bound previous base (positive i) room
  rw [equal]
  exact hw

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedHistory
section
/-! # Transporting complete native reads onto the scheduled histogram pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

private theorem read_cast (bound : ℕ → ℕ) (j : ℕ) (a : NamedState.Admissible (src.NamedGood last high V E w cap keep) j)
    (p : Site.Programs a.val.placed.pack.layout) {F G : Format} (same : F = G)
    (y : G.Output (geo j) (V j) w w → Bool) (read : Read header leaf bound j G a p y) :
    Read header leaf bound j F a p (y ∘ cast (congrArg (fun S : Format => S.Output (geo j) (V j) w w) same)) := by
  cases same
  exact read

/-- After transporting the physical output pins to the equal cumulative
format, the same complete read is available on its new numbering. -/
theorem Read.of_reindex (bound : ℕ → ℕ) (j : ℕ) (a : NamedState.Admissible (src.NamedGood last high V E w cap keep) j)
    (p : Site.Programs a.val.placed.pack.layout) {F G : Format} (same : F = G)
    (y : G.Output (geo j) (V j) w w → Bool)
    (read : Read header leaf bound j F a p (y ∘ cast (congrArg (fun S : Format => S.Output (geo j) (V j) w w) same))) :
    Read header leaf bound j G a p y := by cases same; exact read

variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
variable (bound : ℕ → ℕ) (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
variable (y : Fin k → (ProgramSchemas.inner src last high k E np w base i.val).Output
    (src.StatePins last high V E w i.val) (V i.val) w w → Bool)
local notation3 (prettyPrint := false) "saved" => r.program.savePrivatePrograms r.saveNames
  (r.privateSiteRows leaf seeds) number i c q old
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "localWord" => NamedReceipt.word (r.program.stage i c) (r.fits i c) q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × pins i.val => y z.1 z.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- A genuine local histogram is read on the scheduled pins at exactly its
canonical count word. This transports the full physical read through the
successor-format equality. -/
theorem steps_read_of_node
    (checked : Read header leaf bound (i.val+1) (ProgramSchemas.innerRound src last high k E np w i (fmt i.val))
      (r.program.advance i c q) saved (((native i).eval (assign localWord)) ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) (fmt (i.val+1)) (r.program.advance i c q) saved
      (((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl) := by
  let guess := pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (i.val+1)) (V (i.val+1)) w w) same)
  have hw : g ∘ guess = localWord := word_at_pin (B := fun t => (src.pattern t).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i (r.program.stage i c) (r.fits i c) q
  have eval := scheduled_eval (native i) guess back (fun z : Fin k × pins i.val => y z.1 z.2) g
  rw [hw] at eval
  have eqn : ((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl =
      ((native i).eval (assign localWord) ∘ Sum.inl) ∘ back := funext fun z => congrFun eval (.inl z)
  rw [eqn]
  exact read_cast header leaf bound (i.val+1) (r.program.advance i c q) saved same _ checked

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedOutput
section
/-! # Full tape readback on the actual named inner histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
    (bound : ℕ → ℕ) (widths : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ i : Fin b, 0 < bound i.val)
    (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin b, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(src.pattern i).record*k*bound i.val)
      ((measured_population_cap (I := Cube D) (B := (src.pattern i).bins.Bin) e H).choose*
        ((src.pattern i).record*k*bound i.val)) < 2^w)
local notation3 (prettyPrint := false) "at₀" => NamedState.Admissible (src.NamedGood last high V E w cap keep) 0
local notation3 (prettyPrint := false) "frames" => steps r base header leaf rect edgeRect fits hm

include widths positive growth word hookRoom in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- Executing the fixed flat inner circuit on the genuine histogram returns
the complete geometry, widths and frozen chronology of the original replay. -/
theorem flat_read (flat : Fin (k^b) → at₀) (prior : ∀ i, Site.Programs (flat i).val.placed.pack.layout)
    (x : Fin (k^b) × (pins 0) → Bool)
    (start : ∀ i, Read header leaf bound 0 (fmt 0) (flat i) (prior i) (fun z => x (i,z)))
    (q : r.program.Hist flat) :
    let codec := r.program.codec r.fits
    let nested := nestedPrivatePrograms (fun z : at₀ => z.val.placed.pack) b flat prior
    let state := (flatChoice r.program.system flat).term q
    let replay := r.program.replayPrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number
      b le_rfl (leavesEquiv k _ b flat) nested q
    Read header leaf bound b (fmt b) state replay
      (fun z => (flatEpoch frames).eval (Sum.elim x (flatWord codec flat q)) (.inl z)) := by
  let read j := Read (path := src) (keep := keep) (last := last) (high := high) (cap := cap)
    (V := V) (E := E) (w := w) (Extra := Extra) header leaf bound j (fmt j)
  apply r.program.private_flat_output r.saveNames (r.privateSiteRows leaf seeds) number
    (r.program.codec r.fits) frames read _ flat prior x start q
  intro i c q prior y previous
  apply steps_read_of_node r base header leaf rect edgeRect fits hm seeds number bound i c q prior y
  exact node_read r i (fmt i.val) header leaf rect edgeRect fits hm c q prior y seeds number bound previous
    widths positive growth word (hookRoom i)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedNodeCost
section
/-! # Sparse work of the selected native kernel including all immutable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open EnrichedOuter TeamScales VPVNP.VerifierNetwork SourcePath.NamedRun
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
attribute [local irreducible] Node.frame VPVNP.VerifierNetwork.Frame.size selectedPass carryFrame
set_option maxRecDepth 5000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

variable {S deep ht} {P : Type} [Fintype P] {bits : P → ℕ} {n r : ℕ}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap (60*logWidth r n))
    (base : Format) (hm : 0 < m)
variable (wr : WidthRanges S start T (60*logWidth r n)) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))

/-- The complete chronological kernel adds two copies of the true chosen geometry at
most, together with the width, histogram and immutable-record work per actual row.
The circuit in the conclusion is the one that returns every emitted word and flag. -/
theorem Compiled.tapeNative_rows (ht : t<T) (i : Fin S.rounds) (prior : Format) {C p den cut : ℕ}
    (rowCount : Fintype.card prior.Rows ≤ priorSlots S start (Fintype.card base.Rows) t i)
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i prior (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) := by
  let tiles := CoverScale.sites (Cube D) start
  let ports := header.outer S start t
  let portID := privatePorts S leaf t
  let level := R.atLevel t ht
  let shape := (before S start t i).parallel S.fanIn
  let O := level.program.operands i
  let f := prior
  let siteRect := width_rectangle S deep ht
  let cableRect := tapeEdgeRectangle S deep ht
  let fit := wr.successor t ht
  let L := logWidth r n
  have hkey : O.keyBits = PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin
      (stageLevel S start t (i.val+1)) := (level.program.keyBits i).trans
    (congrArg (PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin) (level_offset S deep ht (i.val+1)))
  have hports : Parallel.nestedCapacity S.fanIn (portCapacity S tiles t) (i.val+1) = portSlots S start t (i.val+1) :=
    WorkWords.path_count S t (i.val+1)
  have seed := ProgramSchemas.stage_seeds S start deep ht i
  have emit : (NativeTape.emit level.program i f ports portID siteRect cableRect fit hm).size ≤ rowWork C tiles L p shape := by
    let V := fun j => (before S start t j).sites
    let E := fun j => (before S start t j).edges
    let high := S.high (offset S start t)
    let w := 60*L
    let Geo := S.source.StatePins S.last high V E w
    let A := ProgramSchemas.Seeds S.source S.last high i
    let Input := (Fin S.fanIn × f.Output (Geo i.val) (V i.val) w w) ⊕ PublicDenseReceipt.Words A e.count w
    let Widths := WithWidths (Geo (i.val+1)) (V (i.val+1)) w
    let σ := Shared.Context Input O.Pin Widths shape.edges w
    let sel : O.Pin → σ := Shared.selected
    let digits (a : A) (u : Fin e.count) (j : Fin w) : σ := Shared.input (.inr (a,u,j))
    let earlier (z : Fin S.fanIn × Pins f.Rows f.Payload w) : σ := Shared.input (.inl (z.1,.inr z.2))
    have room := NativeTape.rawFit e (siteRect i) (fit i)
    have charge := writers.on_rows S f rowCount (σ:=σ) O hkey sel digits seed hports
      (level.program.directorySeed i) ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans room) room earlier
      (NativeTape.oldFields level.program i f ports siteRect fit)
      (Views.literalFields (NativeTape.newFields level.program i f ports siteRect cableRect fit) Shared.literal)
      (NativeTape.oldWord level.program i f false) (NativeTape.oldWord level.program i f true)
      (sel ∘ O.col.occupied) (NativeTape.portUsed (k:=S.fanIn) i portID)
      (NativeTape.newOccupied level.program i f cableRect)
    unfold NativeTape.emit
    apply (NativeTape.keepPins_size _ _).le.trans
    exact charge
  have full := Shared.install_rowWork shape (le_refl _) hL O
    (NativeTape.geoPin (path := S.source) (last := S.last) (high := S.high (offset S start t))
      (V := fun j => (before S start t j).sites) (E := fun j => (before S start t j).edges) (k := S.fanIn) (w := (60*logWidth r n)) i f)
    (NativeTape.widthStep level.program i f ports siteRect fit) _ emit
  have widths := R.widthSteps_rowWork header le_rfl ht wr i range hL hseeds
  simp only [SourcePath.NamedRun.widthSteps,NamedKernel.scheduled_size] at widths
  have nativeWidth : (NativeTape.widthStep level.program i f ports siteRect fit).size ≤
      (R.nodes t ht i).size+rowWork (widthNodeFactor S) tiles L 3 shape := by
    simpa only [NativeTape.widthStep,Frame.subst_size,Frame.initial_size,Nat.zero_add] using widths
  have comp := level.program.operand_size i
  let W := shape.volume tiles*L^(max 3 p)
  have positive : 1≤W := Nat.mul_pos (show 1 ≤ shape.volume tiles by unfold Shape.volume; omega) (Nat.one_le_pow _ _ hL)
  have extra : (2*S.fanIn+4) ≤ (2*S.fanIn+4)*W := Nat.le_mul_of_pos_right _ positive
  have a : rowWork (C+186) tiles L (max 1 p) shape ≤ (C+186)*W :=
    (Nat.mul_le_mul_left ((C+186)*shape.volume tiles) (Nat.pow_le_pow_right hL (max_le_max_right p (by decide : 1 ≤ 3)))).trans_eq (Nat.mul_assoc ..)
  have b : rowWork (widthNodeFactor S) tiles L 3 shape ≤ widthNodeFactor S*W :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_left 3 p))).trans_eq (Nat.mul_assoc ..)
  rw [R.node_size t ht i]
  change (Shared.install O _ _ _).size + (2*S.fanIn+4) ≤ _
  apply (Nat.add_le_add_right full _).trans
  calc
    _ ≤ (R.nodes t ht i).size + ((R.nodes t ht i).size+(widthNodeFactor S)*W) + (C+186)*W + (2*S.fanIn+4)*W :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add comp (nativeWidth.trans (Nat.add_le_add_left b _))) a) extra
    _ = _ := by unfold rowWork; dsimp only [W]; ring

/-- In the attained stage format the earlier roster has exactly the number of
slots charged by the native writer. -/
theorem Compiled.tapeNative_rowWork (ht : t<T) (i : Fin S.rounds) {C p den cut : ℕ}
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
      (header.outer S start t) (privatePorts S leaf t) (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) :=
  R.tapeNative_rows base hm wr header leaf ht i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
    (ProgramSchemas.stage_slots S start (60*logWidth r n) base deep ht i i.isLt.le).le writers range hL hseeds

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeFrames
section
/-! # Complete physical steps on the original public port coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "formatAt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "stateAt(" p "," j ")" => (formatAt(p,j)).Output
  (S.source.StatePins S.last high (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w
local notation3 (prettyPrint := false) "src" => (R.atLevel t ht).program
local notation3 (prettyPrint := false) "native" => NativeTape.steps src beginFmt (header.outer S start t) (privatePorts S leaf t)
  (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm

/-- All chronological record, width, geometry and guard gates of the selected inner
path, with its original flattened port and histogram coordinates. -/
noncomputable def stageSteps : Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w)) :=
  resizeSteps (input_port_count (S:=S) (start:=start) t) (fun p j => stateAt(p,j)) (Count S start t (fun _ => w)) native

/-- The exact named kernel used at a physical stage of the actual augmented machine. -/
theorem stageSteps_size (i : Fin S.rounds) :
    (R.stageSteps base header leaf wr hm t ht i.val i.isLt).size =
      (NativeTape.node src i (stage S start w base t i.val) (header.outer S start t) (privatePorts S leaf t)
        (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size := by
  apply (resizeSteps_size (input_port_count (S:=S) (start:=start) t)
    (fun p j => stateAt(p,j)) (Count S start t (fun _ => w)) native i).trans
  apply (NativeTape.steps_size src beginFmt (header.outer S start t) (privatePorts S leaf t)
    (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm i).trans
  apply congrArg (fun f : Format => (NativeTape.node src i f (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size)
  exact congrArg (fun p => formatAt(p,i.val)) (input_port_count (S:=S) (start:=start) t)

/-- The complete actual outer step, including subdivision, the named history tree
and the final flattened route. Each pass forwards the corresponding immutable records. -/
noncomputable def tapeSteps : Steps (fan S) T (outerPins S start w base) (Machine.Guess S start (fun _ _ => w)) :=
  fun t ht => R.tapeStep base t ht (R.tapePre base t ht (prepHeader t header) (wr.initial t ht))
    (R.stageSteps base header leaf wr hm t ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenCompiledInner
section
/-! # Complete readback on the physical selected inner tree -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun InheritedBank VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit
local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old

variable (hm : 0 < m) (number : e.Entry → ℕ)
local notation3 (prettyPrint := false) "initialFmt" => ProgramSchemas.installed S start w t (ProgramSchemas.epoch S start w base t)
local notation3 (prettyPrint := false) "fmt(" n "," j ")" => ProgramSchemas.inner S.source S.last (S.high (offset S start t))
  S.fanIn (fun a => (before S start t a).edges) n w initialFmt j
local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last (S.high (offset S start t))
  (fun a => (before S start t a).sites) (fun a => (before S start t a).edges) w j
local notation3 (prettyPrint := false) "pins(" n "," j ")" => (fmt(n,j)).Output (geo j) (before S start t j).sites w w
local notation3 (prettyPrint := false) "native" => NativeTape.steps (A).program initialFmt p port
  (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm
local notation3 (prettyPrint := false) "selected" => C.stageSteps base header leaf wr hm t ht

/-- Subdivision and every combining node of the selected epoch read the
actual attained flat histogram. Its root programs, width words and marked
tape are all indexed by the native saved row names. -/
theorem stage_root_read
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B) (hB : 0 < B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w)
    (word : ∀ i : Fin S.rounds, 2*widthBudget S B (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin S.rounds, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(S.source.pattern i).record*S.fanIn*widthBudget S B i.val)
      ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
        ((S.source.pattern i).record*S.fanIn*widthBudget S B i.val)) < 2^w)
    (q : (A).epoch.F.Hist flat) :
    let guess := ((A).epoch.run c).word (A).epoch.room q
    let root := fun j => (flatEpoch selected).eval (Sum.elim ((pre).eval x) guess) (.inl j)
    NativeTape.Read p port (widthBudget S B) S.rounds (ProgramSchemas.stage S start w base t S.rounds)
      (((A).returned c).run.root q) ((A).rootPrivate rows c old number q) root := by
  intro guess root
  let cap₀ := portCapacity S (CoverScale.sites (Cube D) start) t
  let cap₁ := portSlots S start t 0
  have eqn : cap₀ = cap₁ := input_port_count t
  let schema := fun n => fmt(n,S.rounds)
  let F := fmt(cap₀,S.rounds)
  let G := fmt(cap₁,S.rounds)
  have same : F = G := congrArg schema eqn
  let back := cast (congrArg (fun X : Format => X.Output (geo S.rounds) (before S start t S.rounds).sites w w) same)
  have rootWire (j : pins(cap₀,S.rounds)) :
      root (back j) = (flatEpoch native).eval (Sum.elim ((pre).eval x) guess) (.inl j) :=
    resizeSteps_flat_read eqn (fun n j => pins(n,j)) (Count S start t (fun _ => w)) native
      (fun i z => (pre).eval x (i,z)) guess (.inl j)
  have atLeaf := C.tapePre_leafRead base t ht header leaf wr seeds c old x B child previous portOK small childCap leafFit one
  have read := NativeTape.flat_read (A).program initialFmt p port (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht)
    (wr.successor t ht) hm (seeds t) number (widthBudget S B) (header.outer_widths leaf S start small t)
    (fun i => widthBudget_pos S hB i.val) (widthBudget_step S B) word hookRoom flat pr ((pre).eval x) atLeaf q
  apply NativeTape.Read.of_reindex p port (widthBudget S B) S.rounds (((A).returned c).run.root q)
    ((A).rootPrivate rows c old number q) same root
  change NativeTape.Read p port (widthBudget S B) S.rounds F (((A).returned c).run.root q)
    ((A).rootPrivate rows c old number q) (fun z => root (back z))
  simp_rw [rootWire]
  exact read

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeBudget
section
/-! # Total gate and guess budget for the native chronological record tree -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas Diagonal TeamScales Filter EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The augmented machine's gates include every compiled frozen-row writer
and its measured state fields. The remaining inputs to this estimate are
the initial physical row count, the original selected geometric gate receipts
and the size of the actual bottom circuit. -/
theorem eventually_native_budget (hm : 0 < m) {u x : ℕ} (scales : EpochScales S u x)
    (A a B b J j C₀ Cf fExp Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      let V := CoverScale.sites (Cube D) start
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine →
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (header : WorkWords.Ports V) (leaf : P ↪ Fin V) (wr : WidthRanges S start T w)
        {σ : Type} [Fintype σ] (f : Frame σ (outerPins S start w base 0)),
        f.size+1 ≤ rowWork Cf V (logWidth r n) fExp (bottom (D:=D) start) →
        ((Q*(compile (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨Cn,p,writer⟩ := eventually_frozen_node_work S hm scales C₀
  obtain ⟨Cp,prepare⟩ := eventually_tape_pre S scales C₀
  let C := Cf+Cp+(Cn+186+widthNodeFactor S+(2*S.fanIn+4))
  let h := max fExp (max 4 (max 3 p))
  obtain ⟨ω,hω,complete⟩ := eventually_tape_budget S A a B b J j 2 C h Q scales
  refine ⟨ω,hω,?_⟩
  filter_upwards [writer,prepare,complete,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n localNode localPre work ranges hn
  intro r hr bound T start w V deep P fp bits budget cap R sizes base rows header leaf wr σ fs f bottomSize
  have hL : 1≤logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  apply work r hr bound P bits deep budget cap R sizes base f
    (fun t ht => R.tapePre base t ht (prepHeader t header) (wr.initial t ht))
    (fun t ht => R.stageSteps base header leaf wr hm t ht)
  constructor
  · exact bottomSize.trans (rowWork_mono _ hL (by dsimp only [C]; omega) (le_max_left ..))
  · intro t ht
    have pre := localPre r hr base rows deep R t ht (prepHeader t header) (wr.initial t ht)
    exact pre.trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide : 0<2))
      (rowWork_mono _ hL (by dsimp only [C]; omega) ((le_max_left ..).trans (le_max_right ..))))
  · intro t ht i hi
    let k : Fin S.rounds := ⟨i,hi⟩
    have stages := localNode r hr (Fintype.card base.Rows) rows t ht k
    have native := R.tapeNative_rowWork base hm wr header leaf ht k stages ((ranges r hr).2 t ht k) hL ((ranges r hr).1 t k)
    change (R.stageSteps base header leaf wr hm t ht k.val k.isLt).size + _ ≤ _
    rw [R.stageSteps_size]
    exact native.trans (Nat.add_le_add_left (rowWork_mono _ hL (by dsimp only [C]; omega)
      ((le_max_right ..).trans (le_max_right ..))) _)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end
