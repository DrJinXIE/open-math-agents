-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0079
import OAI.Fused.W0126
import OAI.Fused.W0026b
import OAI.Fused.W0131
import OAI.Fused.W0120
import OAI.Computability.BorderVNP.DiagonalSignedReferenceFrame
import OAI.Fused.W0077
import OAI.Fused.W0007
import OAI.Fused.W0065
import OAI.Fused.W0110
import OAI.Fused.W0073
import OAI.Fused.W0011

-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedGuardedHistory
section
/-! # Original verifier choices on a fixed accepted public history

The positive program first chooses one shared history. Within its fiber the
guarded integer cell assignments are equivalent to the actual summands of the
numbered expansion. The raw field values do not affect this equivalence. -/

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
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance guardedHistoryBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open BorderVNP.Cube.Physical NativeAssignments Packing.CellAddresses Packing.BottomReports
open Packing.Inherited Site.Programs ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar

variable (q : (packHistory bottom M.epoch T).Index)
    (code : PairedParameters k s ↪ ℕ) {ns se np : ℕ} (origSite : (W.routedFine position).Site ↪ Fin ns)
    (origEdge : (W.routedFine position).Edge ↪ Fin se) (origPort : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)

local notation3 (prettyPrint := false) "net" => network p fit position free count M bottom installed q
local notation3 (prettyPrint := false) "occurrences" => tags p fit W position free count M bottom installed y hy pos hg q
local notation3 (prettyPrint := false) "leaves" => (EnrichedOuter.fan S)^T
local notation3 (prettyPrint := false) "origins" => Fin leaves × (Fin axes → Deck (gridDepth+2))
local notation3 (prettyPrint := false) "slabs" => fun j : origins => W.seedSlab position code origSite origEdge origPort j.2
local notation3 (prettyPrint := false) "decode" => W.bottomChoicesEquiv position origEdge slabs (fun _ => rfl)
local notation3 (prettyPrint := false) "teams" => (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count).symm

variable {cells cn cd cb ch cK cs sv ed pt demand : ℕ}
    (tile : (network p fit position free count M bottom installed q).Site → Fin cells)
    (siteID : (network p fit position free count M bottom installed q).Site ↪ Fin sv)
    (edgeID : (network p fit position free count M bottom installed q).Edge ↪ Fin ed)
    (portID : FreeBlock R (tileCount axes gridDepth) ↪ Fin pt)
    (state : Site.Programs (network p fit position free count M bottom installed q))
    (host : (Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2))) ↪
      (network p fit position free count M bottom installed q).Site)
    (recv : Fin demand → Fin cells) (demandWidth : Fin demand → ℕ)
    {edges : ℕ} (cross : (network p fit position free count M bottom installed q).CrossingEdge tile ≃ Fin edges)
    (hd : 0 < cd) (hb : 0 < ch*cb) {load : ℝ} {cellBound : ℕ}
    (budget : PackedLabelBudget (network p fit position free count M bottom installed q) tile recv demandWidth
      load cellBound (cd^(cn+1)))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    (num : Gadget ↪ ℕ) (owner : Fin sv → ℕ) (report : Fin cells → List (List ℕ))

local notation3 (prettyPrint := false) "orderC" => List.finRange cells
private theorem all_cells (c : ℕ) : (List.finRange c).toFinset = Finset.univ := by ext; simp
local notation3 (prettyPrint := false) "placement" => PacketPlacement.ofNativeMean (K := cK) teams cs net tile recv demandWidth cross orderC
  (List.nodup_finRange _) (all_cells _) hd hb budget
local notation3 (prettyPrint := false) "slots" => meanPackedEmbedding net tile recv demandWidth cross orderC (List.nodup_finRange _)
  (all_cells _) cn cd hd hb budget
local notation3 (prettyPrint := false) "owners" => fun sel : Packet cn cd (blocksFor load (ch*cb) (cd^(cn+1))) → Selector cn cK ch =>
  greedyOwner R cb cs (meanPackedLabel net tile recv demandWidth orderC cn cd hd) recv demandWidth sel
local notation3 (prettyPrint := false) "cellBank" => (c : Fin cells) → Fin (externalBase net tile c (placedSize net state)) → Bool
local notation3 (prettyPrint := false) "guard" => GuardedCores net tile siteID edgeID portID state owners slots bank owner report

/-- Recover the original private assignment of every verifier copy and one
passing path of the exact packet on this history. Both directions use the
same original fine cable numbering and physical shared payload. -/
noncomputable def guardedMeanHistoryEquiv
    (widths : ∀ j : origins, (state (host j)).birth.work = copies*(slabs j).stride)
    (model : ∀ z, TagModels net edgeID portID state (occurrences (decode z)).tags num
      (carryPred host (birthPredicate slabs (fun _ => copies) z)))
    (stored : ∀ v, owner (siteID v) = (tile v).val)
    (locality : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes) :
    {a : Routed (b := cb) (s := cs) owners × cellBank // guard a.1 a.2} ≃
      (Σ z : Fin leaves → Fin copies → W.Hidden position, (placement).Passing (occurrences z) bank cubePos) :=
  nativeMeanCoreEquiv net tile siteID edgeID portID state host slabs (fun _ => copies) widths teams recv
    demandWidth cross orderC (List.nodup_finRange _) (all_cells _) hd hb budget bank num decode occurrences model
    owner report stored locality schema relative cubePos


local notation3 (prettyPrint := false) "pinned" => PinnedRaw (s := cs) net tile state owners slots

/-- On the actual routing domain, remove the duplicate endpoint padding
proof and recover the original assignments. The chosen exterior payload and
the local unverified core vectors pass unchanged to the inverse cell map. -/
noncomputable def guardedPinnedMeanHistoryEquiv
    (widths : ∀ j : origins, (state (host j)).birth.work = copies*(slabs j).stride)
    (model : ∀ z, TagModels net edgeID portID state (occurrences (decode z)).tags num
      (carryPred host (birthPredicate slabs (fun _ => copies) z)))
    (stored : ∀ v, owner (siteID v) = (tile v).val)
    (locality : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes) :
    {a : pinned // guard a.1.val a.2} ≃
      (Σ z : Fin leaves → Fin copies → W.Hidden position, (placement).Passing (occurrences z) bank cubePos) :=
  (pinnedGuardsEquiv net tile siteID edgeID portID state owners slots bank owner report).trans
    (nativeMeanCoreEquiv net tile siteID edgeID portID state host slabs (fun _ => copies) widths teams recv
      demandWidth cross orderC (List.nodup_finRange _) (all_cells _) hd hb budget bank num decode occurrences model
      owner report stored locality schema relative cubePos)

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedOriginalPacket
section
/-! # The actual signed verifier body at its receiving team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "bodyCap" => BottomGridBank.bodyBudget capacity
local notation "off" => (A₀).literal/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "wired" => wiringWith physical P installed indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin task.cube.cells) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap task.cube.cells levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout (A₀).frame origin edgeCap task.cube.cells
  (bundles*tiles) desc ((k+1)^2)
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow task.cube.cellBank task.cube.cellStride ((k+1)^2) desc gx digits).eval x (.inr j,bit))

/-- On the installed signed reader, every occupied report entry authenticates
the meaningful header and body bytes of the original verifier at the numeric
address in its emitted descriptor. This is a statement on the delivered
team history, prior to any private call or passing test. -/
theorem ChosenReader.deployedFrozenSites_originalBody (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => task.cube.cellBank+c*task.cube.cellStride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) ((k+1)^2) desc j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  intro bit meaningful
  have actual := receipt bit
  rw [siteSlot,body,headerWidth,bodyWidth] at actual
  have bound : (CellSparse.Packet.Source.boxBody (factors j)).length ≤ bodyCap :=
    W.seedBody_room pos (ParseTable.signedLiteralCode ord) sites edges ports _ _ _
  simp only [CellSparse.Packet.Source.siteData,List.length_append,List.length_ofFn] at meaningful
  simpa only [CellSparse.Packet.Source.siteWithTally,ite_eq_left (by omega : bit.val<H₀+bodyCap)] using actual

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedOriginalMarked
section
/-! # The complete original report at its routed and published addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "bodyCap" => BottomGridBank.bodyBudget capacity
local notation "off" => (A₀).literal/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "wired" => wiringWith physical P installed indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles H₀
local notation3 (prettyPrint := false) "routeSlot[" pp "," j "]" =>
  task.cube.cellBank+(pp j).1*task.cube.cellStride+(pp j).2

/-- The chosen receiving team reads each literal bit at the address assigned by
the returned routing run. The placement can come from any completed route. -/
theorem ChosenReader.deployedFrozenSites_receivedBits (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (bit : Fin desc) :
    readings (runs (owner (pp j).1)).history.val.2.2 (routeSlot[pp,j]+bit.val) =
      (strings j bit).toNat := by
  let place := fun u : Fin (R+1) => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry
    (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
  let base := (ordinary).withOperands (reader.siteOperandsWith physical P ordinary place fit L.header)
  let packets := fun u : Fin (R+1) => reader.packetAt (place u)
  let geometryBits := fun _ : Fin (R+1) => GeometryAdvice.serialized
    (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw) t
      (fun i => (A₀).broadcastBase+1+Fin.val i))
  have heard := joint_private_received_with physical P base dir packets (signedBootStripe first) st
    (fun _ => []) geometryBits strings fit pin wire L pp lp owner task.cube.cellBank task.cube.cellStride
    runs ib hb sb delivery room rfl tailPos short totalPositions j bit
  exact (congrArg Fin.val heard).trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2))))

local notation3 (prettyPrint := false) "template" => tapeTemplate (R:=R) (r:=r) (link:=link)
  (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
local notation3 (prettyPrint := false) "channels" => (groupedGridRows template axes d gridOrder pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- The returned private bytes are exactly the staged grid verifier with its
actual ordered tally positions, including the padding and the full suffix. -/
theorem ChosenReader.deployedFrozenSites_routedMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (layout : ReportLayout)
    (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (boxBase copyCount : ℕ) (bank : ℕ → Bool) :
    (W.seedUseBundle pos (ParseTable.signedLiteralCode ord) sites edges ports channels groups
      (gridOrder (finProdFinEquiv.symm j).2) (routeSlot[pp,j]) boxBase copyCount bank).delivered
        layout desc (readings (runs (owner (pp j).1)).history.val.2.2) := by
  intro bit
  rw [headerWidth, bodyWidth]
  exact reader.deployedFrozenSites_receivedBits physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget pin wire pp lp owner runs ib hb sb delivery room tailPos short
    totalPositions j bit


variable {siteCap edgeCap portCap levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin task.cube.cells) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap task.cube.cells levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout (A₀).frame origin edgeCap task.cube.cells
  (bundles*tiles) desc ((k+1)^2)
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow task.cube.cellBank task.cube.cellStride ((k+1)^2) desc gx digits).eval x (.inr j,bit))

/-- On the installed signed reader, every occupied report entry authenticates
the entire marked packet at the signed pointer emitted for its host. The
meaningful verifier body is available on the same physical history. -/
theorem ChosenReader.deployedFrozenSites_originalMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => task.cube.cellBank+c*task.cube.cellStride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) ((k+1)^2) desc j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    b.delivered layout desc (readings (runs (owner (cell (host j)).val)).history.val.2.2) ∧
      CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  exact ⟨receipt, reader.deployedFrozenSites_originalBody physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget N cell state sid edgeID portID F x boxes idRow host live digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room
    tailPos short totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFrozenColumns
section
/-! # Reference, accepting and rejected columns on the deployed signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator RoutingISA.Pins RoutingISA.CompactMachine
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales ResiduePins ResidueIndex ResidueBox TeamSite
open RoutingISA.Transmission DiagonalResidueRAM ResidueEntryInput ResidueRates
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth ec axes d : ℕ} {α ξ : ℝ} {K₀ : Type} [Field K₀]
    (cube : FixedCube K₀) (reader : ChosenReader chart (R+1) r rw rw rw pinWidth)

local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 α ξ r (k+1) R rw ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ξ (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (task : SignedTaskArena.Layout)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "reservedGap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "base₀" => StartupArena.next arena+reservedGap
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest base₀ reserve (Table.size sourceTable) o field
local notation3 (prettyPrint := false) "queryCount" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation3 (prettyPrint := false) "guessCount" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "routeFields" => routingExtension (signedBudgetWords rw (exterior ξ r (k+1)))
  dir origin₀ task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "selectedPlace" u => reader.frozenTaskPlacement task arena u routeFields
local notation3 (prettyPrint := false) "pinnedFields" u => CubeHeaderInstall.pinFields (selectedPlace u).extension
  (Allocation.stop base₀ reserve (Table.size sourceTable) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "offset₀" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeLen" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*rw) r
local notation3 (prettyPrint := false) "fields₀" u => Allocation.fields (pinnedFields u) base₀ reserve sourceTable.size o field offset₀ stripeLen
local notation3 (prettyPrint := false) "packets₀" => fun u : Fin (R+1) => reader.packetAt (ReaderPlacement.inArena arena
  (selectedPlace u).valuation (selectedPlace u).entry (selectedPlace u).totals (fields₀ u))
local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData P lib marker geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=rw) lib ((k+1)^25+1)

/-- Every column of the fixed deployed tape uses the reference reader and the
specified traffic budget, even when the exterior supplies a malformed header. -/
theorem ChosenReader.deployedFrozenColumns
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets₀)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets₀)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets₀) :
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable task (exterior ξ r (k+1))
    let sewn := SewnTape.wiring (k:=k) (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical geo.fits
      (T.enrichedFree physical P (k+1) ec ell) indexWidth
    let args := fun u => (arena).unitAddresses adOff (packets₀ u)
    (∀ u, let ad := args u
      ad.Fitted sewn u (packets₀ u) (T.publicWords u) adOff ∧
      packetUnitBudget ad.advice.count rw (sewn.transferFrame u ad.header ad.dst)
        (sewn.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r),
      signedContraction sewn.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior sewn args (live j) rw ext →
        (∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  exact reader.frozenTask_columns cube geo W pos sites edges ports copies bundles headerFactor
    (fun u => (selectedPlace u).valuation) (fun u => (selectedPlace u).entry) (fun u => (selectedPlace u).totals)
    (fun u => pinnedFields u) L sourceTable (signedBootStripe (freeStartWith physical r 32 64 rw (k+1)))
    (fun _ => []) reservedGap task origin₀ queryCount guessCount reader.gates mode ok bad

/-- The budget for all charts at the chosen length applies to the real
installed literal, including its complete gate stripe and the team-specific
reserved scalar and reader locations. -/
theorem ChosenReader.deployedFrozenMeter (meter : reader.FrozenBootMeter cube geo L) :
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable task (exterior ξ r (k+1))
    let wire := wiringWith physical P T indexWidth ell (k+1) ec geo.fits
    ∀ u, let ad := (arena).unitAddresses adOff (packets₀ u)
      packetUnitBudget ad.advice.count rw (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val := by
  intro T wire u
  exact meter (fun v => (selectedPlace v).valuation) (fun v => (selectedPlace v).entry)
    (fun v => (selectedPlace v).totals) (fun v => fields₀ v) T u

section SelectedTask

variable [NeZero D] {schedule : Normalized.SiteSchedule paid} {extra E degree Q A B j : ℕ}
    {epoch : EpochScales schedule (cube.pred+1) extra} (sched : JointSchedule.{0} epoch (E+1) degree Q A B j)

/-- The same startup bound on the actual header overlay of the chosen frozen
task. This spells the installed extension in signed-profile coordinates so
the owner and reader checks use their own physical addresses. -/
theorem ChosenReader.selectedFrozenMeter (dirs : SignedTaskArena.GeometryDirectories)
    (meter : reader.FrozenBootMeter cube geo L) :
    let ar := sched.frozenSignedTask cube (k+1) k s headerFactor arena dir reserve sourceTable.size o field dirs
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable ar (exterior ξ r (k+1))
    let wire := wiringWith physical P T indexWidth ell (k+1) ec geo.fits
    let raw := SignedTaskArena.rawAddress arena ar.cube.header.profile ar.cube.n ar.cube.header.d ar.cube.header.cap
    let ext := fun u : Fin (R+1) => signedProfileExtension ar (signedBudgetWords rw (exterior ξ r (k+1)))
      dir origin₀ ar.cube.cables ar.cube.cells raw u.val rw base₀ reserve sourceTable.size o field offset₀ stripeLen
    ∀ u, let ref := reader.nativePacket (ar.valuation rw) (ar.entry rw queryCount guessCount reader.gates)
          (arena).ibase (arena).hbase ar.tallyBits (ext u)
      let ad := (arena).unitAddresses adOff ref
      packetUnitBudget ad.advice.count rw (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val := by
  intro ar T wire raw ext u
  exact meter (fun _ => ar.valuation rw) (fun _ => ar.entry rw queryCount guessCount reader.gates)
    (fun _ => ar.tallyBits) ext T u

end SelectedTask

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceLookupWords
section
/-! # Signed table pointers on the actual reference-writer source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open BorderVNP.Cube.Physical TeamContraction DiagonalTallyPacketEmit LocalRow Transmission

variable {w R : ℕ} (task : SignedTaskArena.Layout)
    {D : Packing.Directory.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {pins : Pins.Layout}
    (H : WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) pub mac s m es t mt)
    (writer : ReturnedWriters task.cube D pp lp owner decl group pins H)

include writer

/-- Every lookup control is below the secondary arena and distinct from the
data-count word changed by the publishing writer. Its real shared input
therefore still contains the lookup controls of its actual starting memory. -/
theorem ReturnedWriters.shared_lookup {visits : ℕ}
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (initial : LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings m)) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply initial.transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  have low : (pub 0).val+j < task.cube.header.header := by omega
  have dest : (pub 0).val+j < (DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    writer.emission.demand.records ▸ low.trans_le (secondary_le_records task.cube)
  have other : (pub 0).val+j ≠ (pub 0).val+13 := by omega
  apply congrArg Fin.val
  rw [H.dataImage writer.emission.demand.ready,DataWriter.publish,Function.update_of_ne other,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl dest)]
  exact writer.low _ low

open private joint_operand from OAI.Fused.W0065

/-- Decode the five lookup controls from the signed extension of the
published packet. No new run of the routing prefix is needed. -/
theorem ReturnedWriters.signed_lookup (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins pub f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy m)
    (room : task.after.packed ≤ 2^w) (primary : (pub 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply writer.shared_lookup task H primary
  apply (task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room).transfer
  intro j hj
  apply joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell signed j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit DiagonalTallyPacketEmit RoutingISA.LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} (task : SignedTaskArena.Layout) {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {frame : ℕ} {header : List Bool}
    {pin : Fin d → Bool} {guess : Fin (R+1) → ℕ → Bool} {dst ib hb sb : Fin (R+1) → ℕ}

variable {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w} {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w} {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior wire header → Fin (R+1) → Bank w} {out : HeaderExterior wire header → Fin (R+1) → Memory w}
    {events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    {F : PreparationFrame G wire task.cube decl header pin pub mac reg mem}
    (chosen : PreparationFrame.WriterProjection G wire task.cube D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

include chosen in
/-- The table descriptor base, ID destination, reference base, width and
vertex count of a signed packet are read at the reference frame's actual
source for this exterior and this team. -/
theorem PreparationFrame.WriterProjection.sourceLookup (x : HeaderExterior wire header) (u : Fin (R+1))
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u)) (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins (pub x u) f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy (published x u).val.2.2)
    (room : task.after.packed ≤ 2^w) (primary : (pub x u 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  rw [chosen.image]
  exact writer.signed_lookup task (W x u) old origin edges cells raw team subtotal fresh profile gates outputs
    bits off ell visits signed room primary

open ProcessorSlots CellMacro.Generator

/-- The original boot snapshot of a deployed signed packet supplies every
lookup and table-deck entry through its actual packet extension. -/
theorem JointHeader.BootHeaderState.lookupFields
    {w d : ℕ} {L : Pins.Layout} {input : Pins.ProcessorFields L} {f : BroadcastFrame}
    {adv : AdviceLayout} {ref : ReferencePacket w d} {p : Arg → Word w} {hdr : List Bool}
    {bank : Bank w} {bootMem : Memory w}
    (boot : JointHeader.BootHeaderState input f adv ref p hdr bank bootMem)
    (l : SignedTaskArena.Layout) (base : Fin 81 → Word w) (dir : Packing.Directory.Layout)
    (origin edges cells raw owner subtotal fresh reserve gates outputs width off ell : ℕ)
    (literal : ref.extension=signedProfileExtension l base dir origin edges cells raw owner subtotal
      fresh reserve gates outputs width off ell) (j : Fin 81) (hj : j.val ∈ [14,40,49,52,53,16,48,50,51]) :
    bootMem ((p 0).val+31+j.val)=l.extension raw owner subtotal base j := by
  rw [boot.extension,literal]
  exact signedProfileExtension_lookupWord l base dir origin edges cells raw owner subtotal fresh reserve gates
    outputs width off ell j hj

include chosen

set_option maxRecDepth 6500 in
set_option maxHeartbeats 950000 in
/-- At the frozen positive startup the complete signed extension is known
before any pin guess. The very pin, geometry execution, private placement and
publication keep the five lookup slots until the shared writer reads them. -/
theorem PreparationFrame.WriterProjection.sourceBootLookup (x : HeaderExterior wire header)
    (u : Fin (R+1)) (A : StartupArena)
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u))
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (B : BootedPinStart gen G (pub x) hardware args pin x.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem x u=(B.pins sub).val.2.2)
    (head : (pub x u 0).val=A.frame) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (old : Fin 81 → Word w) (raw team subtotal visits : ℕ)
    (stored : ∀ j : Fin 81, j.val ∈ [14,40,49,52,53,16,48,50,51] →
      B.memory ((pub x u 0).val+31+j.val)=task.extension raw team subtotal old j)
    {o clock fresh dest : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub x u) (mac x u) (reg x u) (mem x u) fresh dest clock output trace after geo)
    (sourceRoom : A.next ≤ fresh) (outputRoom : A.next ≤ dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch x u).val.2.2))
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish (epoch x u).val.2.2 A.frame A.next
      (D.directory pp lp))
    (room : task.after.packed ≤ 2^w) (secondary : A.next ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  have lowI : A.frame+112≤A.ibase := by
    dsimp only [StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  have lowH : A.ibase≤A.hbase := Nat.le_add_right ..
  have lowN : A.hbase≤A.next := Nat.le_add_right ..
  rw [chosen.image]
  apply writer.shared_lookup task (W x u) (by rw [head]; omega)
  apply (task.lookupPointers_at_boot visits (pub x u 0).val raw team subtotal B.memory old room).transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  let i : Fin 81 := ⟨j-31,by omega⟩
  have addr : (pub x u 0).val+31+i.val = (pub x u 0).val+j := by dsimp only [i]; omega
  have lo : (pub x u 0).val+j < A.ibase := by omega
  have core : (published x u).val.2.2 ((pub x u 0).val+j)=B.memory ((pub x u 0).val+j) := by
    rw [publishedAt,directoryPublished_low (D.directory pp lp) placement outputRoom _ (by omega) (by omega),
      geometry.preserved _ (by omega),memAt,(B.outputs sub).2.2.2.2]
    apply Pins.preparedMemory_other
    · intro k _
      change _ ≠ (args u).ibase+k
      omega
    · intro k _ _
      change _ ≠ (args u).hbase+k
      omega
  apply congrArg Fin.val
  rw [core,←addr,ExtendedFrame.installed_at]
  apply stored
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  dsimp only [i]
  omega

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceBootLookup
section
/-! # Lookup of the signed packet at the ownership return of the reconstructed source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin sa.cube.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior L header → Fin (R+1) → Bank w} {out : HeaderExterior L header → Fin (R+1) → Memory w}
    {events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory sa.cube.n (selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    (reference : PreparationFrame.WriterProjection G L sa.cube D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

include reference in
/-- At the route returned by the joint inverse, the genuine frozen boot of
this team supplies the descriptor and ID pointers for the owned deck. Its
branch and low memory are the ones used by the actual reference writer. -/
theorem PreparationFrame.sourceEquiv_boot_lookup
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    (u : Fin (R+1)) (demand : ℕ)
    (A : StartupArena)
    (emitted : ReturnedWriters sa.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W z.1 u))
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (boot : BootedPinStart gen G (pub z.1) hardware args pin z.1.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem z.1 u=(boot.pins sub).val.2.2)
    (head : (pub z.1 u 0).val=A.frame) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (old : Fin 81 → Word w) (claimBase who subtotal : ℕ)
    (stored : ∀ j : Fin 81, j.val ∈ [14,40,49,52,53,16,48,50,51] →
      boot.memory ((pub z.1 u 0).val+31+j.val)=sa.extension claimBase who subtotal old j)
    {o clock fresh dest : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) fresh dest clock output trace after geo)
    (sourceRoom : A.next ≤ fresh) (outputRoom : A.next ≤ dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch z.1 u).val.2.2))
    (publishedAt : (published z.1 u).val.2.2=Packing.Directory.ISA.publish (epoch z.1 u).val.2.2 A.frame A.next
      (D.directory pp lp))
    (room : sa.after.packed ≤ 2^w)
    (secondary : A.next ≤ sa.cube.header.header)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤
      sa.p.report.vertices)
    (width : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  have ptr := reference.sourceBootLookup sa z.1 u A emitted hardware args boot sub memAt head row col old
    claimBase who subtotal (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length stored
    geometry sourceRoom outputRoom placement publishedAt room secondary
  exact F.sourceEquiv_owned_lookup sa fixed S B agree q reports template slots f writer rows handoff groupMap u
    demand ptr room capacity width

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootLookupInputs
section
/-! # The writer and boot evidence for a recovered ownership lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

/-- The global directory and the chronological epoch, publication and writer
histories whose source projection is used by this preparation frame. -/
structure PreparationFrame.LookupPublication where
  /-- Layout of the published demand directory. -/
  directory : Packing.Directory.Layout
  /-- Placement of private entrants in the directory. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Placement of live entrants in the directory. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- Processor receiving each directory entry. -/
  owner : ℕ → Fin (R+1)
  /-- Processor assigned to each shared symbol group. -/
  group : Fin sa.cube.header.d → Fin (R+1)
  /-- Base address of the reference frame. -/
  frame : ℕ
  /-- Proposed pin bits at each team. -/
  guess : Fin (R+1) → ℕ → Bool
  /-- Broadcast destination of each team. -/
  dst : Fin (R+1) → ℕ
  /-- Input-bank base of each team. -/
  ib : Fin (R+1) → ℕ
  /-- Saved-column base of each team. -/
  hb : Fin (R+1) → ℕ
  /-- Reference-bank base of each team. -/
  sb : Fin (R+1) → ℕ
  /-- Actual epoch-placement return for each exterior and team. -/
  epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)
  /-- Directory publication starting from the corresponding epoch return. -/
  published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
    (epoch x u).val.2.1 (epoch x u).val.2.2
  /-- Registers at the writer's return. -/
  endReg : HeaderExterior L header → Fin (R+1) → Bank w
  /-- RAM at the writer's return. -/
  out : HeaderExterior L header → Fin (R+1) → Memory w
  /-- Chronological trace of the writers. -/
  events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)
  /-- Writer histories starting from the published directories. -/
  history : ∀ x u, WriterHistory sa.cube.n (selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub x u) (mac x u)
    (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)
  projection : PreparationFrame.WriterProjection G L sa.cube directory privatePlacement livePlacement owner decl
    group frame header pin guess dst ib hb sb pub mac reg mem epoch published endReg out events history F

/-- An actual startup and published directory on the chosen pin, including the
original signed packet and the geometry writer's return. -/
structure PreparationFrame.LookupStartup (u : Fin (R+1)) where
  /-- Returned reference writer whose input carries the lookup fields. -/
  publication : F.LookupPublication sa
  /-- Allocation of the startup banks. -/
  arena : StartupArena
  emitted : ReturnedWriters sa.cube publication.directory publication.privatePlacement publication.livePlacement
    publication.owner decl publication.group (G.pinLayout u (publication.ib u) (publication.hb u) (publication.sb u))
    (publication.history z.1 u)
  /-- Generator of the started machine's native library. -/
  generator : Fragment IO
  /-- Initial hardware registers of each team. -/
  hardware : Fin (R+1) → Bank w
  /-- Argument-bank addresses of each team. -/
  args : Fin (R+1) → UnitAddresses
  /-- Actual positive startup of the recovered team and exterior. -/
  boot : BootedPinStart generator G (pub z.1) hardware args pin z.1.val u
  /-- Pin choice that realizes the chosen start memory. -/
  sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool
  memAt : mem z.1 u=(boot.pins sub).val.2.2
  head : (pub z.1 u 0).val=arena.frame
  row : (args u).ibase=arena.ibase
  col : (args u).hbase=arena.hbase
  /-- Reference packet loaded by the original startup. -/
  packet : ReferencePacket w d
  loaded : BootHeaderState (G.processorFields u pin z.1.val (args u).ibase (args u).hbase (args u).starbase)
    (G.transferFrame u (args u).header (args u).dst) (args u).advice packet (pub z.1 u) (observed L z.1.val fixed)
    boot.out boot.memory
  /-- Literal words before installing the signed profile extension. -/
  old : Fin 81 → Word w
  /-- Number of geometry outputs. -/
  outputs : ℕ
  /-- Bound used in the geometry return. -/
  clock : ℕ
  /-- Beginning of the geometry's temporary allocation. -/
  fresh : ℕ
  /-- Base address at which the geometry outputs are written. -/
  dest : ℕ
  /-- Number of reserved profile bits. -/
  reserve : ℕ
  /-- Gate count of the installed geometry program. -/
  gates : ℕ
  /-- Word width of its output fields. -/
  fieldWidth : ℕ
  /-- Starting offset of the emitted geometry stripe. -/
  offset : ℕ
  /-- Width of the emitted geometry stripe. -/
  stride : ℕ
  literal : packet.extension=signedProfileExtension sa old publication.directory dest sa.cube.cables sa.cube.cells
    (rawAddress arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap) u.val w
    fresh reserve gates outputs fieldWidth offset stride
  /-- Integer values emitted by the geometry run. -/
  output : Fin outputs → ℕ
  /-- Event trace of that geometry run. -/
  trace : List (TeamRAM.Event w)
  /-- Registers returned by the geometry run. -/
  after : Bank w
  /-- Memory returned by the geometry run. -/
  geo : Memory w
  geometry : GeometryReturn (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) fresh dest clock output trace after geo
  sourceRoom : arena.next ≤ fresh
  outputRoom : arena.next ≤ dest
  /-- Reserved cable capacity of the private layout. -/
  edgeCap : ℕ
  /-- Reserved cell capacity of the private layout. -/
  cellCap : ℕ
  /-- Padding of the private layout. -/
  gap : ℕ
  placement : (Packing.RoutingOutputs.privateLayout arena.frame dest edgeCap cellCap publication.directory.entries
    publication.directory.description gap).Image (readings geo) publication.directory.entries
    (readings (publication.epoch z.1 u).val.2.2)
  publishedAt : (publication.published z.1 u).val.2.2=Packing.Directory.ISA.publish (publication.epoch z.1 u).val.2.2
    arena.frame arena.next (publication.directory.directory publication.privatePlacement publication.livePlacement)
  room : sa.after.packed ≤ 2^w
  secondary : arena.next ≤ sa.cube.header.header
  capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤ sa.p.report.vertices
  cubeWidth : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth

/-- At one routed team, the startup snapshot and the genuine ownership
return. Both refer to the replay of the same declared shared words. -/
structure PreparationFrame.BootLookupAt (u : Fin (R+1)) extends F.LookupStartup sa fixed S q u where
  /-- Physical layout of the initial constant table. -/
  template : Frame
  /-- Number of rows in the indexed route table. -/
  slots : ℕ
  /-- Transmitting histories on the replayed exterior. -/
  teams : Fin (R+1) → TeamHistory w
  /-- Returned delivery on precisely those histories. -/
  delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
    teams (fun v => G.pinLayout v (F.inputBase v) (F.columnBase v) (F.referenceBase v))
  writer : SharedWriters delivery F.rows (F.source z.1)
  rows : delivery.receivedRows F.rows F.group=(raw).val
  handoff : OwnedHandoff delivery F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family
  groupMap : F.group=owners q.val.val.1

/-- Replay this particular boot and publication for any report guess and
demand; all lookup inputs come from the attained native ownership state. -/
theorem PreparationFrame.BootLookupAt.prepared {u : Fin (R+1)}
    (physicalInputs : F.BootLookupAt sa fixed S B q u) (demand : ℕ) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  let h := physicalInputs
  let ctl := rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
  have fields := h.loaded.lookupFields sa h.old h.publication.directory h.dest sa.cube.cables sa.cube.cells ctl
    u.val w h.fresh h.reserve h.gates h.outputs h.fieldWidth h.offset h.stride h.literal
  exact F.sourceEquiv_boot_lookup sa fixed S B agree q reports h.publication.projection h.template h.slots h.delivery
    h.writer h.rows h.handoff h.groupMap u demand h.arena h.emitted h.hardware h.args h.boot h.sub h.memAt
    h.head h.row h.col h.old ctl u.val w fields h.geometry h.sourceRoom h.outputRoom h.placement h.publishedAt
    h.room h.secondary h.capacity h.cubeWidth

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeDemandCore
section
/-! # Private coordinates selected by the same directory as the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- All private call indices on the native packet. The prefix scan of the
actual delivery rows determines both the padded slots and greedy owners. -/
noncomputable def checkedDirectory
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    CoreDirectory N cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) cube.b cube.h cube.copies r where
  cells := C
  siteRows := sv
  edgeRows := ne
  portRows := np
  cell := cell
  siteID := site
  edgeID := edge
  portID := port
  programs := state
  owners := greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd) recv cost
  slot := meanPackedEmbedding N cell recv cost (cableOrder N cell edge) (List.finRange C)
    (List.nodup_finRange C) (by ext; simp) cube.pred d hd cube.block_pos budget

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPacketOwner
section
/-! # Native report ownership for the selected packet and its original sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- The directory and packet use the same delivery ordinal and the same
conditional-mean labels. The packet labels can therefore be used directly
with a declaration read back at one candidate's entry. -/
theorem checkedDirectory_packetOwners {Team : Type} (teams : Fin (r+1) ≃ Team)
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    let selected := checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget
    let labels := (packet N cell edge port dir old live gap bounds cube teams hd budget).label
    selected.owners=(greedyOwner r cube.b cube.width labels recv cost) := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end
