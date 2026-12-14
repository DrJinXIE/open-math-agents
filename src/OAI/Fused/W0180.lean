-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0158
import OAI.Fused.W0166
import OAI.Fused.W0142
import OAI.Fused.W0160
import OAI.Fused.W0118
import OAI.Computability.BorderVNP.PackedNativeDemandLabels
import OAI.Fused.W0038
import OAI.Fused.W0169
import OAI.Fused.W0077
import OAI.Fused.W0093
import OAI.Fused.W0164
import OAI.Fused.W0150
import OAI.Fused.W0086
import OAI.Fused.W0159
import OAI.Fused.W0167
import OAI.Fused.W0137
import OAI.Fused.W0168

-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenReportOnOriginalReturn
section
/-! # Selecting the report at an original ownership return

The report family supplies a bank, a family of digits and a returned report at the same
screened declaration. Preserve the given native history and all of its handoff witnesses
when selecting those data. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.OriginalReportReturn

open Lean Meta Elab Term RoutingISA.Evaluator.SignedPrep

private def chosenFacts (proof : Expr) : MetaM Expr := do
  let some witness ← whnfUntil (← inferType proof) ``Exists
    | throwError "expected an existential in the returned report"
  let chosen := Lean.mkConst ``Classical.choose_spec witness.getAppFn.constLevels!
  return mkAppN chosen (witness.getAppArgs.push proof)

/-- Select one report from the reached report family at exactly the given native return.
The bank and the report digits are the nested witnesses of that same application. -/
elab "chosenReportOnOriginalReturn%" earned:term:max words:term:max history:term:max
    delivery:term:max table:term:max row:term:max writer:term:max runs:term:max
    pins:term:max received:term:max matched:term:max returned:term:max
    handoff:term:max observed:term:max : term => do
  let family ← elabTerm earned none
  let arguments ← #[words, history, delivery, table, row, writer, runs, pins, received,
    matched, returned, handoff, observed].mapM fun stx => elabTerm stx none
  let afterBank ← chosenFacts (mkAppN family arguments)
  let afterDigits ← chosenFacts afterBank
  let some nonempty ← whnfUntil (← inferType afterDigits) ``Nonempty
    | throwError "the original bank and digits did not yield a report"
  unless (← whnfUntil nonempty.getAppArgs[0]! ``ReturnedCandidateReports).isSome do
    throwError "expected the signed report on the given ownership return"
  let choose := Lean.mkConst ``Classical.choice nonempty.getAppFn.constLevels!
  return mkAppN choose (nonempty.getAppArgs.push afterDigits)

end Diagonal.OriginalReportReturn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedReportDataFromHistory
section
/-! # Constructing the concrete signed report frame from the issued packet and its original history -/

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


open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited FrozenTape

variable {nr cap oldWidth tieWidth : ℕ} {OldAT OldBT TieAT TieBT Z : Type}
variable (oldSchema : FrozenTape.Schema OldAT OldBT) (tieSchema : FrozenTape.Schema TieAT TieBT)
    (input : Fin dir.entries ↪ Fin nr) (known : Fin nr → List (List Factor))
    (oldCap : ∀ j, (oldSchema.tags j).length≤cap) (tieCap : ∀ j, (tieSchema.tags j).length≤cap)
    (privateArgs : Fin (a.cube.cells+1) → E) (reportArgs : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (oldPins : Pins OldAT OldBT oldWidth → Bool) (tiePins : Pins TieAT TieBT tieWidth → Bool)
    (originCell : Fin nr → Fin a.cube.cells) (off box : Fin nr → ℕ) (pointer : Fin dir.entries → Z)
    (base : ℕ → ℕ) (slot : Fin dir.entries → ℕ) (factors : Fin dir.entries → List Factor)
local notation3 (prettyPrint := false) "G" => History.directory oldSchema tieSchema (originalBoxes input known) oldCap tieCap
  privateArgs reportArgs arg oldPins tiePins originCell off box
local notation3 (prettyPrint := false) "T₀" => History.template oldSchema tieSchema (originalBoxes input known) oldCap tieCap privateArgs reportArgs

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
/-- Assemble the source record on the already obtained typed call. Header
and geometry bounds are derived from the original live sorted packet, and
report fields are taken from the actually prepared owned-cell scanner. -/
noncomputable def SparseEmission.IssuedReportData.fromHistory {hdr : ℕ}
    (source : SparseEmission.NativeInputAt id U p e patch row dir.description)
    (hf : a.cube.cells+1+(G).words.length+(a.cube.cells+1)≤2^wp)
    (hs : a.cube.cells+1+(Schema.coords ((G).referenceRows pointer).length).length+(a.cube.cells+1)≤2^wd)
    (moved : patch.placed=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctl) (H:=hdr) G pointer base slot factors R raw hf hs))
    (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=DiagonalTallyCellReports.countFields b L.gadgets L.countWidth)
    (bodies : ∀ j, hdr+(boxBody (factors j)).length≤dir.description)
    {group : Fin a.cube.header.d → Fin (teams+1)} {family : TeamRows.Returns (Fin (teams+1)) a.cube w}
    {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    {headerBits : ℕ} (header : Fin J → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {z ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port (f).host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (originalSent : ∀ j, (pp j.val).1=(originCell (input j)).val)
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q)
    (sourceMarks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B) :
    SparseEmission.IssuedReportData (E:=E) (I:=History.Field cap) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies) (H:=H) (B:=B)
      a id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed := by
  let table : LiveWords.Template E (History.Field cap) (Fin dir.entries) (History.roster nr oldSchema tieSchema).length (a.cube.cells+1) := T₀
  let owner := cellOf oldSchema tieSchema oldPins tiePins originCell
  let fields := fun i => scalarArgs (cap:=cap) oldSchema tieSchema oldPins tiePins off box ((History.roster nr oldSchema tieSchema).get i)
  have geometry : Nonempty (dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val)) ∧
      TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => patch.placed c.val) (table.directory owner arg fields) ∧
      (a.cube.cells+1)+table.atoms.length+(a.cube.cells+1)≤2^wp ∧
      (a.cube.cells+1)+(Schema.coords table.chunkLabels.length).length+(a.cube.cells+1)≤2^wd ∧
      (∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets) ∧
      (∀ c : Fin a.cube.cells, ∀ ds ∈ (patch.placed c.val).reports, ds.length=L.countWidth) ∧
      (∀ c : ℕ, ∀ j, (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤dir.description) :=
    issuedSourceGeometry (a:=a) (wp:=wp) (wd:=wd) (ctrl:=ctl) (hdr:=hdr) dir oldSchema tieSchema
      input known oldCap tieCap privateArgs reportArgs arg oldPins tiePins originCell off box pointer base slot factors R raw
      hf hs patch.placed moved pp originalSent L count bodies
  clear_value table owner fields
  let boxes := geometry.1.some
  have shape := geometry.2.1
  have pubCap := geometry.2.2.1
  have descCap := geometry.2.2.2.1
  have counts := geometry.2.2.2.2.1
  have width := geometry.2.2.2.2.2.1
  have extent := geometry.2.2.2.2.2.2
  exact ⟨source.native,source.roster,source.owned,source.tasks,source.facts,source.address,
    group,family,rowBits,assignment,observed,headerBits,header,room,place,ready,ptr,ownerWord,
    z,(History.roster nr oldSchema tieSchema).length,ne,np,nc,bits,N,host,edge,port,ord,cables,pp,lp,
    physicalRows,located,boxes,bundleEntry,sentTo,literal,descriptionFits,pairBound,
    table,owner,arg,fields,shape,pubCap,descCap,counts,width,(fun c _ _ j => extent c j),tailTable,alloc,emitExtras,sourceMarks⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedReportDataFromWriter
section
/-! # The complete sparse report input from one physical writer and the frozen VNP seed -/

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

open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited FrozenTape
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open TeamContraction.ProcessorSlots TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open Packing.DeckGrid Cover Packing.BottomReports Diagonal.ExternalSew

variable {netDim siteCount portCount axes keyBits digits₀ : ℕ} {P σ E : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (net : Network netDim P bits) (host : net.Site → Fin a.cube.cells) (aux : net.Site → ℕ)
    (siteID : net.Site ↪ Fin siteCount) (edgeID : net.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin portCount)
    (fieldData : Fields siteCount a.cube.cables portCount a.cube.cells axes keyBits digits₀ σ) (x : σ → Bool)
    (original : Fin dir.entries ↪ net.Site) (livePorts : (Fin dir.teams × Fin dir.sites) ↪ P)
    (bounds : dir.DestinationBounds) (origin loadBase gap : ℕ) (profile placed : Memory w)
local notation3 (prettyPrint := false) "nativeRows" => NativeDemands.rows net host edgeID portID dir original livePorts gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver net host edgeID portID dir original livePorts gap bounds
local notation3 (prettyPrint := false) "incoming" => fun i : Fin (nativeRows).length => (nativeRows)[i.val].width
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings placed)
  (bases origin a.cube.cables a.cube.cells dir.entries).privatePairs
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings placed)
  (bases origin a.cube.cables a.cube.cells dir.entries).livePairs
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed frame loadBase (dir.directory pp lp))
local notation3 (prettyPrint := false) "ord" => NativeDemands.cableOrder net host edgeID
local notation3 (prettyPrint := false) "home" => fun j : Fin dir.entries => host (original j)

variable {r t pinCount link inner k states seedDim seedAxes depth leaves copies : ℕ} {Edge : Type} [Fintype Edge]
    {wiring : Wiring teams r t pinCount link inner (k+1) Edge}
    {gridOrder : Fin (Fintype.card (Fin seedAxes → Deck (depth+2))) ≃ (Fin seedAxes → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) states} (W : WiredWitness wiring (Fin.last k) seedDim seedAxes depth gridOrder state)
    (pos : (Fin seedAxes → Deck (depth+2)) → {dv : EuclideanSpace ℝ (Fin seedDim) // ‖dv‖≤1})
    (sourceOrder : Fin dir.entries ≃ Fin leaves × (Fin seedAxes → Deck (depth+2)))
    (code : GrammarLabel (Fin (k+1) × Bool) (ParseTable.State (Fin (k+1) × Bool) states) (k+1) ↪ ℕ)
    {ss se sp sc sg : ℕ} (sites₀ : (W.routedFine pos).Site ↪ Fin ss) (edges₀ : (W.routedFine pos).Edge ↪ Fin se)
    (ports₀ : Fin r × Fin (publicWidth wiring) ↪ Fin sp)
    (channels : ((Fin seedAxes → Deck (depth+2)) × Direction seedAxes) ↪ Fin sc)
    (groups : Fin (GridHosts.tileCount seedAxes depth) ↪ Fin sg)
    (slot boxBase : Fin dir.entries → ℕ) (bank : Fin dir.entries → ℕ → Bool)
    (L : ReportLayout) (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    {q : ReportCursor} {wp wd : ℕ}
local notation3 (prettyPrint := false) "payload" => W.retainedBundle (copies:=copies) pos sourceOrder code sites₀ edges₀
  ports₀ channels groups slot boxBase bank
local notation3 (prettyPrint := false) "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation3 (prettyPrint := false) "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
local notation3 (prettyPrint := false) "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming
variable {nr cap oldWidth tieWidth : ℕ} {OldAT OldBT TieAT TieBT Z : Type}
variable (oldSchema : FrozenTape.Schema OldAT OldBT) (tieSchema : FrozenTape.Schema TieAT TieBT)
    (input : Fin dir.entries ↪ Fin nr) (known : Fin nr → List (List Factor))
    (oldCap : ∀ j, (oldSchema.tags j).length≤cap) (tieCap : ∀ j, (tieSchema.tags j).length≤cap)
    (privateArgs : Fin (a.cube.cells+1) → E) (reportArgs : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (oldPins : Pins OldAT OldBT oldWidth → Bool) (tiePins : Pins TieAT TieBT tieWidth → Bool)
    (originCell : Fin nr → Fin a.cube.cells) (off box : Fin nr → ℕ) (pointer : Fin dir.entries → Z)
    (base : ℕ → ℕ) (factors : Fin dir.entries → List Factor)
local notation3 (prettyPrint := false) "G" => History.directory oldSchema tieSchema (originalBoxes input known) oldCap tieCap
  privateArgs reportArgs arg oldPins tiePins originCell off box
local notation3 (prettyPrint := false) "T₀" => History.template oldSchema tieSchema (originalBoxes input known) oldCap tieCap privateArgs reportArgs

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6500 in
/-- Construct the complete issued report input on the actual returned word
arrays and the original labelled seed. Every loaded bundle is the one named
by the original leaf/copy and grammar numbering. -/
noncomputable def SparseEmission.IssuedReportData.fromPinnedSeed {hdr : ℕ}
    (seed : PreparedReportInput pub buf baseReports q dir.description)
    (teamCount : leaves*copies=teams+1) (grammarOrder : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (source : SparseEmission.NativeInputAt a.id U p e patch row dir.description)
    (hf : a.cube.cells+1+(G).words.length+(a.cube.cells+1)≤2^wp)
    (hs : a.cube.cells+1+(Schema.coords ((G).referenceRows pointer).length).length+(a.cube.cells+1)≤2^wd)
    (moved : patch.placed=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctl) (H:=hdr) G pointer base slot factors R raw hf hs))
    (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=DiagonalTallyCellReports.countFields b L.gadgets L.countWidth)
    (bodies : ∀ j, hdr+(boxBody (factors j)).length≤dir.description)
    {group : Fin a.cube.header.d → Fin (teams+1)} {family : TeamRows.Returns (Fin (teams+1)) a.cube w}
    {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    {headerBits : ℕ} (header : Fin dir.entries → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports dir.entries (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports dir.entries headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports dir.entries headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {I : Type*} [Fintype I] {atSite : I → Fin a.cube.cells} {key : I ↪ ℕ} {widths : I → ℕ} {pins}
    (writer : SlottedWriter a.cube dir pp lp pins pub placed loadBase atSite key widths)
    (wordTeams : dir.teams ≤ 2^w) (wordProcs : dir.processors ≤ 2^w) (wordFields : dir.fields ≤ 2^w)
    (wordLiteral : dir.literal < 2^w) (wordCells : a.cube.cells ≤ 2^w) (wordStride : a.cube.cellStride ≤ 2^w)
    (portWidth : ∀ i, bits (livePorts i)=dir.block)
    (rep : Represents net host aux siteID edgeID portID fieldData x) (ids : ∀ c, (fieldData.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize net host c+siteSize net host c aux+suppliedSize net host c<2^digits₀)
    (image : Image fieldData (siteID ∘ original) (portID ∘ livePorts ∘ finProdFinEquiv.symm) x origin (readings profile))
    (slots : (privateLayout frame origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (privateFits : (privateLayout frame origin a.cube.cables a.cube.cells dir.entries dir.description gap).Fits w (readings profile))
    (hdrAt : Header frame origin a.cube.cables a.cube.cells dir.entries (readings profile))
    (reserved : loadBase+7*dir.candidates ≤ origin) (low : origin+5*a.cube.cables ≤ a.cube.header.header)
    (originFit : origin<2^w)
    {before : ℕ → ℕ} (keep : CubeAllocation.HostRetention a.cube frame published before (readings (v).owned.val.2.2))
    (hostMatch : ∀ j, originCell (input j)=host (original j))
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc net host) (crossDst net host) label)
      (crossWidth net host ∘ (ord).symm) pair≤a.cube.header.blocks*(a.cube.h*a.cube.b))
    (tailTable : a.before.tailWidths=L.tailWidths)
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (extras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q) :
    SparseEmission.IssuedReportData (E:=E) (I:=History.Field cap) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=teams+1) (H:=Branch.pairedTableParameters (k+1) states) (B:=Nat.clog 2 (r*(2*k+1)+1))
      a a.id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed := by
  let delivery := PinStart.returned_issued_delivery a U agent p net host aux siteID edgeID portID
    fieldData x dir origin loadBase gap profile placed writer wordTeams wordProcs wordFields wordLiteral wordCells wordStride
    original livePorts bounds portWidth rep ids fieldFit image slots privateFits hdrAt reserved low originFit keep home header
    ready place D.1 seed allocation (Function.Embedding.refl _) home (fun _ => rfl)
  let locations := Classical.choose delivery.2.2
  have sent := Classical.choose_spec delivery.2.2
  let teams₀ : Fin leaves × Fin copies ↪ Fin (teams+1) := finProdFinEquiv.toEmbedding.trans (finCongr teamCount).toEmbedding
  let marks := W.localSourcePowerSlots (N:=dir.entries) (leaves:=leaves) (copies:=copies) (C:=a.cube.cells)
    (T:=teams+1) (H:=Branch.pairedTableParameters (k+1) states) (l:=L) pos sourceOrder code sites₀ edges₀ ports₀ channels
    groups slot boxBase bank home (fun c => (group (label c D.1)).val) agent.val teams₀
    (ParseTable.numberedLabelEquiv grammarOrder k states).toEmbedding eb supply privateWidth digits
    (fun _ => seed.returnedTape (v).reports) (returnedTapePosition R raw baseReports)
  exact SparseEmission.IssuedReportData.fromHistory a a.id U p e dir patch row D label recv incoming
    L home payload eb supply privateWidth digits seed oldSchema tieSchema input known oldCap tieCap privateArgs reportArgs arg
    oldPins tiePins originCell off box pointer base slot factors source hf hs moved count bodies observed header room place
    ready ptr ownerWord net host edgeID portID ord delivery.1 pp lp delivery.2.1 locations
    (fun j => (sent j).trans (congrArg Fin.val (hostMatch j).symm)) (Function.Embedding.refl _) sent literal
    descriptionFits pairBound tailTable allocation extras marks

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenSupportedHistories
section
/-! # The actual reserved profile and pins of every clocked joint preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
variable (S : SiteData teams r 64 32 W a) (fit : fitsWith physical 64 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 64 W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap columns box lanes selectors symbols : ℕ}
variable (gen : CellMacro.Generator.Fragment CellMacro.Generator.IO)
    (id : Cube.TableEntry axes box lanes selectors symbols → ℕ)

open Routing Cube.Physical CellMacro.Generator RoutingISA.CompactMachine

set_option maxRecDepth 7500
set_option maxHeartbeats 2400000

/-- Decode the supported positive branch of the chosen reader. Every returned
profile is a true shortened geometry history because the machine ran the same
augmented, reserved table on this very shared exterior. Pins, claims and routes
are restored on the individual teams' original registers and memories. -/
noncomputable def ChosenReader.frozenSupportedPreparations (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve axes groups cap (teams+1) columns tally)
    (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r)
    (width : b ≤ W) (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (args : Fin (teams+1) → UnitAddresses) (fixed : Block (teams+1)) (hw : 0<W)
    (size : ∀ u, (args u).header=L.header) (base : Fin (teams+1) → ℕ) :
    let T := sites
    let G := wiringWith physical P T indexWidth link n e fit
    let code := (nativeCode).toEmbedding.trans (Function.Embedding.subtype _)
    ∀ (fr : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits W (base u))
      (B : (y : {ext // PositiveExterior G args pin W ext}) → (u : Fin (teams+1)) →
        BootedPinStart gen G T.publicWords T.registers args pin y.val u),
      BootedPinStart.PreparedHistoryDecoder gen id G T.publicWords T.registers pin L headerWidth code args fixed hw
        size base fr B := by
  intro T G code fr B
  apply BootedPinStart.decodePreparedHistory
  intro p wire u node prep
  let native := TeamSiteEvents.macros (w := W) (siteLibrary gen) (nativeClock n)
  have read := reader.frozen_profile_positive_sites physical P S fit valuation entry totals old L plan G₀ tileOrder
    position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits strings
    p gateFit (p.bits_length.trans headerWidth.symm) wire u pin native (T.registers u) regions copiesFit width endFits
  exact (read.1.mp (node.profileOfPrefix prep)).exists

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReportBounds
section
/-! # Local bounds on the selected signed report rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)

local notation3 (prettyPrint := false) "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local notation3 (prettyPrint := false) "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

open CellSparse
open Packing.InheritedBank Packing.BottomReports

/-- Each actually received cell of the selected signed layout satisfies the
compiler resource checks on its genuine ordered seed roster. This applies to
every routed selector and to every owner table agreeing on occupied sites. -/
theorem signedReceivedRows_bounds (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (owner : Fin (B).siteRows → ℕ)
    (owners : ∀ x, owner ((B).siteID x)=((B).cell x).val) {level ext limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level ext parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ReceivedBounds (received v) net (B).cell (B).siteID owner (B).programs original core
      (fun c => Packing.BundleDirectory.sourceRows home c.val) level ext Z (parameters.report.gadgets-1)
      (tableLimit e) (16*(e.count+1)) limit := by
  intro size coeff Z scale
  apply signedSewn_receivedBounds W position code sites edges ports table C words good seeds key (num ∘ pos) G₁
    count hp rfl hm desc q number short gpos fits (received v) core
    (fun c => Packing.BundleDirectory.sourceRows home c.val) scale (B).siteID owner original owners
    (fun _ => ⟨rfl,rfl⟩)
  · exact plan.signedReportRetainedBirths p fit W position code sites edges ports table words
      good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits
  · exact fun _ => (List.nodup_finRange _).filter _
  · exact fun _ _ h => Packing.BundleDirectory.mem_sourceRows.mp h
  · intro c j _
    exact plan.signedReportOrigins_positive p fit W position code sites edges ports table words good seeds
      free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits hr j
  · exact plan.signedReceivedRows_useCount p fit W position code sites edges ports table words good seeds
      free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v

include frame origin in
/-- On the actual selected history, every physical final cell's complete supplied
and report columns fit in the checked sparse input extent. The layout is fixed
before any report assignments or aggregate-claim bits. -/
theorem signedReceivedRows_supply (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) {level ext limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level ext parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ∀ c : Fin cells, suppliedSize net (B).cell c+
      (parameters.report.gadgets*parameters.report.countWidth+
       weightedCopies ((Packing.BundleDirectory.sourceRows home c.val).map bundle))≤ext := by
  intro size coeff Z scale c
  let owner := fun j : Fin (B).siteRows => if h : ∃ v, (B).siteID v=j then ((B).cell h.choose).val else 0
  have fixed x : owner ((B).siteID x)=((B).cell x).val := by
    dsimp only [owner]
    have named : ∃ v,(B).siteID v=(B).siteID x := ⟨x,rfl⟩
    rw [dite_eq_left named]
    exact congrArg (fun v => ((B).cell v).val) ((B).siteID.injective named.choose_spec)
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits
    v owner fixed scale
  have total := ReceivedBounds.report_supply_room (received v) net (B).cell (B).siteID owner (B).programs original core
    (fun z => Packing.BundleDirectory.sourceRows home z.val) bounds home bundle
    parameters.report.gadgets parameters.report.countWidth (fun _ => ⟨rfl,rfl⟩)
    (plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free count pos num
      hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v) c
  rw [(FinalReports.bank_sizes net (B).cell (fun z => ((B).programs z).program) c).2.2] at total
  exact total

include frame origin in
/-- At the quarter-power exterior extent, the complete supplied and report words of
each real receiver fit the stride in the selected physical task. -/
theorem signedReceivedRows_supply_stride (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) {level limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level (TeamScales.width (k+1) (1/4)) parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ∀ c : Fin cells, suppliedSize net (B).cell c+
      (parameters.report.gadgets*parameters.report.countWidth+
       weightedCopies ((Packing.BundleDirectory.sourceRows home c.val).map bundle))≤(arena).cellStride := by
  intro size coeff Z scale c
  have used := plan.signedReceivedRows_supply p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits v
    scale c
  apply used.trans
  change TeamScales.width (k+1) (1/4) ≤ 3*(r*(k+1))^2+1
  have cap : TeamScales.width (k+1) (1/4) ≤ k+1 := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k) : (1:ℝ)≤((k+1:ℕ):ℝ)) (by norm_num : (1/4:ℝ)≤1))
  have product := Nat.le_mul_of_pos_left (k+1) hr
  have square : r*(k+1) ≤ (r*(k+1))^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hr (Nat.succ_pos _))
  omega

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReportPass
section
/-! # Checked private rows of a surviving selected signed path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)

local notation3 (prettyPrint := false) "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local notation3 (prettyPrint := false) "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

open CellSparse
open Packing.InheritedBank Packing.BottomReports

local notation3 (prettyPrint := false) "programMass" => S.publicProgramFactor^T*mass
local notation3 (prettyPrint := false) "wordCoeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local notation3 (prettyPrint := false) "marked" => signedMarkedLimit copies seedCap wordCoeff programMass
local notation3 (prettyPrint := false) "scheduleRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "lowScale" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "highScale" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "origins" => fun c : Fin (B).cells => Packing.BundleDirectory.sourceRows home c.val
local notation3 (prettyPrint := false) "bottom" => fun c => ((origins) c).map core

/-- The ordered assigned cells on a jointly decoded routed core, including
the original seed reports at the width and owner of each surviving cell. -/
noncomputable def signedAssignedCells
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (v : (B).Route cube.width × (B).Bank)
    (owner : Fin (B).siteRows → ℕ) : ∀ u, List (AssignedCell (charts u)) :=
  (received v.1.val).assigned net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
    (B).owners (B).slot pin owner bottom v.1.val v.2

local notation3 (prettyPrint := false) "proposed" =>
  plan.signedAssignedCells p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- On the selected route, all original assigned rows pass the actual native cell
clock. The reduced owner and original bundle order here are the ones installed
before guessing the private bits. -/
theorem signedReceivedRows_guarded (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock))
    (v : (B).Route cube.width × (B).Bank) (owner : Fin (B).siteRows → ℕ)
    (owners : ∀ x, owner ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale lowScale highScale parameters.report.countWidth parameters.report.gadgets programMass
      (max (tableLimit e) (max 8 seedCap)) marked (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) scheduleRows cost exponent (k+1) r)
    (wbound : parameters.report.countWidth ≤ k+1)
    (idBound : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (guard : (B).Guard pin v) :
    ∀ u c, c ∈ proposed pin v owner u → c.Passing parameters.report.countWidth (k+1) := by
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds
    free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    hm hr short gpos fits v.1.val owner owners scale
  have guard' := ((B).guard_iff_received pin owner owners v ((received v.1.val).countReports net (B).cell (B).programs)).mp guard
  exact scheduled_guarded_reports scheduled (Nat.succ_pos k) hr (by omega) (le_refl _) (le_refl _)
    scale.publicWord wbound idBound scale.marked (received v.1.val) net (B).cell (B).siteID (B).edgeID
    (B).portID (B).programs (B).owners (B).slot pin owner original core origins bounds v.1.val v.2 guard'

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReceivedAllocation
section
/-! # Allocating the frozen signed report cells at the actual prefix frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
variable (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
variable {extra exponent dlog Q A B₀ tick : ℕ} {sc : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} sc (exponent+1) dlog Q A B₀ tick) (initial : ProcessorSlots.StartupArena)
    (H reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
local notation3 (prettyPrint := false) "fullTask" => sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outputs field dirs
local notation3 (prettyPrint := false) "parameters" => (fullTask).p
local notation3 (prettyPrint := false) "gap" => (fullTask).p.privateGap
local notation3 (prettyPrint := false) "arenaBase" =>
  GeometryAdvice.Allocation.stop (initial.next+7*(deliveries).candidates) reserve ceiling outputs field (sched.physical.word (k+1))
local notation3 (prettyPrint := false) "profileBits" => reserve
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
local notation3 (prettyPrint := false) "frame" => fun _ : Fin (R+1) => initial.frame
local notation3 (prettyPrint := false) "origin" => fun _ : Fin (R+1) =>
  GeometryAdvice.Allocation.dest (initial.next+7*(deliveries).candidates) reserve ceiling outputs field
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    (parameters).parameters (parameters).siteWidth (parameters).bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)

local notation3 (prettyPrint := false) "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local notation3 (prettyPrint := false) "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

open CellSparse
open Packing.InheritedBank Packing.BottomReports


local notation3 (prettyPrint := false) "ctl" => RoutingOutputs.controlsBase ((origin) 0) (arena).cables
  cells (deliveries).entries ((R+1)*tiles)
local notation3 (prettyPrint := false) "report(" j ")" =>
  reportLayout (task).before (task).after j ctl (parameters).parameters (parameters).siteWidth
    (parameters).bodyCap (arena).stop

/-- Each selected source cell is allocated at its native receive-bank address,
with the exact header, report tags, unary uses, and finite row ordering required
by the positive suffix. The cut may use any actual public register with this
startup frame, and it retains the same original mark and bank bounds. -/
theorem signedReceivedRows_frozenAllocation {w : ℕ} (hm : 0 < m) (hr : 1≤r) (short : seedBlock≤link)
    (gpos : 0 < (parameters).report.gadgets) (fits : ∀ z, num (pos z) ≤ (parameters).report.gadgets-1)
    (length : r=stretch sched.ρ (k+1)) (indexDepth : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs sc.τ (k+1)) (teams : R=sched.physical.teamsPred (k+1))
    (labelFit : Branch.pairedTableParameters (k+1) s ≤ 2^w) (wordFit : logWidth r (k+1) ≤ w)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) (axis : Fin (cube.pred+1))
    (frameWord : ℕ) (installed : initial.frame=frameWord) {level limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level (TeamScales.width (k+1) (1/4)) (parameters).report.countWidth (parameters).report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    let rc := (received v).atLayout (congrArg (fun j => report(j)) installed)
    ReportAllocation (task).before (task).after ((arena).cellWriter frameWord ctl axis) (report(frameWord))
      (rc.cells u) (task).after.reportCursor ∧
    ∀ c ∈ rc.cells u, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter<2^w ∧ g.place<w := by
  intro size coeff Z scaleRoom rc
  have cEq : cells=CoverScale.sites (Cube D) (depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  have cellsFit : cells≤(parameters).report.cells := by
    change cells≤CoverScale.sites (Cube D) (depth S (CoverScale.initialDepth (Cube D) (stretch sched.ρ (k+1)) (k+1)) (epochs sc.τ (k+1)))
    rw [←length,indexDepth,←history,cEq]
  have bundlesFit : (deliveries).entries≤(parameters).report.bundles := by
    change (fan S)^T*tiles ≤ (epochCopies S)^(epochs sc.τ (k+1))*CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) (stretch sched.ρ (k+1)) (k+1))
    rw [←length,indexDepth,←history,←seedPortCount (D:=D) d]; rfl
  have rooms := plan.signedReportBundle_frozen_room p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits sched initial H reserve ceiling outputs
    field dirs length indexDepth history teams
  have receive := plan.signedReceivedRows_supply_stride p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits v scaleRoom
  have reservation : ∀ c : Fin cells, supply c.val+
      ((parameters).report.gadgets*(parameters).report.countWidth+weightedCopies ((BundleDirectory.sourceRows home c.val).map bundle)) ≤
      (arena).cellStride := by
    intro c
    have widthEq := (FinalReports.bank_sizes net (B).cell (fun z => ((B).programs z).program) c).2.2
    apply (Nat.add_le_add_right widthEq.le _).trans
    exact receive c
  have beforeBank : initial.frame+96 ≤ (arena).cellBank := by
    apply le_trans _ (task).open_table_order.1
    change initial.frame+96 ≤ arenaBase
    dsimp only [GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,
      GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,ProcessorSlots.StartupArena.next,
      ProcessorSlots.StartupArena.hbase,ProcessorSlots.StartupArena.ibase,ProcessorSlots.StartupArena.broadcastBase,
      ProcessorSlots.StartupArena.dense]
    omega
  have allocated := (task).sourceCellsAllocation (control:=ctl) home bundle
    (fun c => (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1)))
    (routedOwnerWord arena (B).owners (packed).label v) (routedOwnerWord_at arena (B).owners (packed).label v)
    supply wire (fun _ _ _ => false) u axis beforeBank cellsFit bundlesFit reservation rooms.1 rooms.2.1 rooms.2.2.le
  exact ⟨(received v).allocationAtFrame task ctl (parameters).siteWidth (parameters).bodyCap installed u ctl axis allocated,
    (received v).marksAtFrame task ctl (parameters).siteWidth (parameters).bodyCap installed u
      (plan.signedReceivedRows_markRoom p fit W position sites edges ports table words good seeds free count pos num hp q
        cube α ξ calibrated lit hd number parameters ord arenaBase profileBits frame origin labelFit hr wordFit v u)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportLabelTransport
section
/-! # Report arrays under equality of the source labels

The selector, owner function and payload stay indexed by the same routed
assignment while the resident writer's cell label is identified with the
label of the issued packet. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} {bits : P → ℕ}
    {ar : CubeArena.Layout} {N : Network D P bits} {cell : N.Site → Fin ar.cells}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b)}
    {resident packet : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {charts : Fin (R+1) → ReportLayout} {home : Fin bundles → Fin ar.cells} {bodies : Fin bundles → ReportBundle}
    {supplied wires : ℕ → ℕ} {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners} {u : Fin (R+1)}
    {localChart : ReportLayout} {cells : List (ReportCell localChart)}

local notation3 (prettyPrint := false) "src(" lab ")" =>
  routedSourceReports ar N cell owners slot lab charts home bodies supplied wires

/-- Read the issued and resident labels at one physical routed assignment.
The last equality transports an emitted report back to its resident array. -/
theorem SameReportCells.atPacketLabel (same : SameReportCells cells ((src(resident)).cells q u))
    (accepted : (src(resident)).pins q) (names : packet=resident) :
    (src(packet)).pins q ∧
      SameReportCells cells ((src(packet)).cells q u) ∧ (src(packet)).cells q u=(src(resident)).cells q u := by
  subst packet
  exact ⟨accepted,same,rfl⟩

end RoutingISA.Evaluator.SignedPrep

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

/-- Transport the report list of this emission while fixing its native return,
its memory, and the concrete emitted row object. -/
theorem ReportArgumentEmission.onReportRows
    {w n p d H description ctl offsets length team live ports : ℕ} {a : SignedTaskArena.Layout} {O E : Type}
    {G : SiteWords.Directory (Fin n) O (a.cube.cells+1)} {ptr : O → E} {base : ℕ → ℕ} {slot : O → ℕ}
    {fs : O → List Factor} {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {rl : ReportLayout} {packet resident : List (ReportCell rl)} {q : ReportCursor}
    {r : Returns prepareCellReports pub mac s m}
    {fit : (FragmentRows.Layout.fromFrame (readings pub 0) (readings r.val.2.2)).Fits w (readings r.val.2.2)}
    {cc : a.fragments.cells=(FragmentRows.Layout.fromFrame (readings pub 0) (readings r.val.2.2)).cells}
    {e : SparseEmission a _ r.val.2.2 fit cc}
    (rows : packet=resident)
    (sent : ReportArgumentEmission (p:=p) (d:=d) (H:=H) (length:=length) (description:=description)
      (ctl:=ctl) (offsets:=offsets) (team:=team) (live:=live) (ports:=ports) G ptr base slot fs packet q r e) :
    ReportArgumentEmission (p:=p) (d:=d) (H:=H) (length:=length) (description:=description)
      (ctl:=ctl) (offsets:=offsets) (team:=team) (live:=live) (ports:=ports) G ptr base slot fs resident q r e := by
  subst resident
  exact sent

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end
