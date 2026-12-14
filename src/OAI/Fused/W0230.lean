-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0210
import OAI.Fused.W0218
import OAI.Fused.W0203
import OAI.Fused.W0205
import OAI.Fused.W0209
import OAI.Fused.W0140
import OAI.Fused.W0212
import OAI.Fused.W0199
import OAI.Fused.W0190
import OAI.Fused.W0154
import OAI.Fused.W0213
import OAI.Fused.W0206

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPlannerFrameInputs
section
/-! # The calibrated common planner frame from its returned native sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(TeamContraction.cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

local notation3 (prettyPrint := false) "address₁" => fun u : Fin (R₁+1) => (initial₁).unitAddresses ad₁ (packet₁ u)
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "params₁" => (⟨R₁,r₁,(wired₁).program.length+(TeamContraction.cutWidth (l+1)+extra₁),ℓ₁,
  GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "valid₁" => (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,
  gridRoom wired₁ Fintype.card_pos⟩ : (params₁).Valid)
local notation3 (prettyPrint := false) "edgesAt[" v "," h "]" => mergedEdges params₁ valid₁ ((stageAt[v,h]).rows.edge)
local notation3 (prettyPrint := false) "portsAt" => (finProdFinEquiv : FreeBlock R₁ tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" => originalDescriptionRows (plan₁).compiled.machine (seed₁ v) h dir₁ rfl order₁
local notation3 (prettyPrint := false) "livePorts" => (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding

open Packing.RoutingOutputs Packing.CellAddresses TeamContraction.JointHeader CompactMachine
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex

open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan Cube.MeanChoice Cube.Tally
open Directory.PrivateBank CellAddressPhysical TeamContraction.JointHeader RoutingISA.LocalRow

set_option maxHeartbeats 32000000 in
/-- Collect the native writers for a fixed pin assignment and header. The
result retains the supplying site at every exterior and team as well as its
writer projection in the single calibrated route. -/
theorem SignedCalendarAt.frozenPlannerFrameOfSites
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (headerBound : ((layout₁).header:ℝ)≤r₁*((l+1:ℕ):ℝ)^(24/25:ℝ))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁)
    (fixed : Routing.Block (R₁+1)) (pin rawPin : Fin pins₁ → Bool) :
  let planner := cal.frozenPlannerTask grid qpos position chart reader chargeFit
  let ar := planner.cube
  let area := initial₁
  let G := wired₁
  let layout := layout₁
  let dir := dir₁
  let inputBase := fun u => ((address₁) u).ibase
  let headerBase := fun u => ((address₁) u).hbase
  let starBase := fun u => ((address₁) u).starbase
  let dst := fun u => ((address₁) u).dst
  let digits := (G.jointGuess inputBase headerBase starBase).symm rawPin
  let observe := fun u => Pins.extendGuess (digits u)
  let returned := cal.frozenSites_header_boot grid qpos position chart reader chargeFit fixed pin p
  let roster := cal.frozenSites_boots grid qpos position chart reader chargeFit fixed
  let nodes := fun z : HeaderExterior layout p.bits => roster.2.choose pin ⟨z.val,(returned z).choose⟩
  let pubAt := fun (_ : HeaderExterior layout p.bits) (u : Fin (R₁+1)) => (physical₁).publicWords u
  let libAt := fun (z : HeaderExterior layout p.bits) (u : Fin (R₁+1)) =>
    install (w:=w₁) SparseExterior.driver (l+1) (nodes z u).start.routines
  let entry := fun (z : HeaderExterior layout p.bits) (u : Fin (R₁+1)) => (nodes z u).pins (digits u)
  let regs := fun z u => (entry z u).val.2.1
  let mems := fun z u => (entry z u).val.2.2
  let N := netAt[values,h]
  let cell := cellsAt[values,h]
  let edge := edgesAt[values,h]
  let port := portsAt
  let original := hostsAt[values,h]
  let gap := planner.p.privateGap
  let bounds : dir.DestinationBounds := cal.frozenWriterDestinations grid qpos position chart reader chargeFit routing
  let positive : 0 < ar.header.d := (cal.frozenSpliceBounds grid).2.2
  let rows := NativeDemands.rows N cell edge port dir original livePorts gap
  let recv := NativeDemands.receiver N cell edge port dir original livePorts gap bounds
  let amount := fun i : Fin rows.length => (rows[i.val]'i.isLt).width
  let pp := NativeDemands.privatePair N cell edge port dir original livePorts gap
  let lp := NativeDemands.livePair N cell edge port dir original livePorts gap
  let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) p.cube.1)
  let decl := Prod.mk axis (fun (e : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (p.cube.2 e j))
  let label := meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d positive
  let mass := declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv amount
  let group := fun j : Fin ar.header.d => TeamNative.owner R₁ mass j.val
  let owner := fun c : ℕ => if ok:c<ar.cells then group (label ⟨c,ok⟩ axis) else 0
  let supply := Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin ar.cells → Fin ar.cells)
  let prefixWidth := Sum.elim (supplyWidth N cell) (fun _ : Fin ar.cells => gap)
  let keyID := numbered (reserveID (C:=ar.cells) (suppliedID N cell edge port))
  let host := Sum.elim supply (cell ∘ original)
  let sizes := Sum.elim prefixWidth (fun _ : Fin dir.entries => dir.description)
  let atSite := fun (x : HeaderExterior layout p.bits) (u : Fin (R₁+1)) =>
    SignedPrep.CandidateSite (X:=outside₁) ar dir pp lp p.cube owner decl group area.frame area.next
      (G.pinLayout u (inputBase u) (headerBase u) (starBase u))
      (G.processorFields u pin x.val (inputBase u) (headerBase u) (starBase u))
      (G.transferFrame u layout.header (dst u)) (observe u) (pubAt x u) (libAt x u) (regs x u) (mems x u)
      host keyID sizes N cell recv amount
  ∀ Q₀ : (z : HeaderExterior layout p.bits) → (u : Fin (R₁+1)) → atSite z u → Prop,
    (∀ z u, ∃ s, Q₀ z u s) → declarationInRange p.cube →
    ∃ site : ∀ (z : HeaderExterior layout p.bits) (u : Fin (R₁+1)), atSite z u,
      (∀ x u, Q₀ x u (site x u)) ∧ ∃ (wire : WireLayout (R₁+1) r₁ ℓ₁) (same : wire.header=layout.header),
        let back := (HeaderExterior.changeLayout layout wire same p.bits).symm
        let W := fun (x : HeaderExterior wire p.bits) u => (site (back x) u).receipt
        ∃ F : PreparationFrame G wire ar decl p.bits pin (pubAt ∘ back) (libAt ∘ back) (regs ∘ back) (mems ∘ back),
          PreparationFrame.WriterProjection G wire ar dir pp lp owner decl group area.frame p.bits pin observe
            dst inputBase headerBase starBase (pubAt ∘ back) (libAt ∘ back) (regs ∘ back) (mems ∘ back)
            (fun x u => (site (back x) u).epoch) (fun x u => (site (back x) u).published)
            (fun x u => (W x u).endReg) (fun x u => (W x u).out) (fun x u => (W x u).events)
            (fun x u => (W x u).history) F := by
  intro planner ar area G layout dir inputBase headerBase starBase dst digits observe returned roster nodes pubAt libAt entry
    regs mems N cell edge port original gap bounds positive rows recv amount pp lp axis
    decl label mass group owner supply prefixWidth keyID host sizes atSite Q₀ per valid
  let normalized := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let installed := cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing
  let early := cal.frozenEarlyTask grid qpos position chart reader chargeFit
  let fitFor := fun task : SignedTaskArena.Layout => RouteTableInputs task.cube dir scales.α ξ₁ (l+1) w₁ area.frame ℓ₁
  let fit : fitFor planner := (congrArg fitFor normalized).mp ((congrArg fitFor early).mpr installed.2.1)
  let room := cal.frozenPublicationRoom grid qpos position chart reader chargeFit routing
  let subRoom (u : Fin (R₁+1)) : area.frame + 13 < inputBase u ∧ inputBase u + (G.pinLayout u (inputBase u) (headerBase u) (starBase u)).count≤ar.header.header := by
    change area.frame + 13 < area.ibase ∧ area.ibase+area.count≤planner.cube.header.header
    let floor := fun task : SignedTaskArena.Layout => area.ibase+area.count≤task.cube.header.header
    have before : area.ibase+area.count≤area.next := by unfold StartupArena.next StartupArena.hbase; omega
    have low : area.frame + 13 < area.ibase := by unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
    have high : area.next+7*dir.candidates≤(selectedTask).cube.header.header := room.2.2.2.2.1
    exact ⟨low,(congrArg floor normalized).mp (before.trans ((Nat.le_add_right _ _).trans high))⟩
  let copied := cal.frozenHeaderCopies grid qpos position chart reader chargeFit fixed pin p
  let width := p.bits_length.trans (cal.frozenLayout_fields chart reader chargeFit).1.symm
  let literalRoom : dir.literal≤TeamScales.literal scales.α (l+1) := (grid.template_directory (pins₁) (geo₁)).1.le
  exact signed_selected_candidates
    (G:=G) (skeleton:=layout) (header:=p.bits) (len:=width) (ar:=ar) (D:=dir) (pin:=pin) (guess:=observe)
    (dst:=dst) (ib:=inputBase) (hb:=headerBase) (sb:=starBase) (frame:=area.frame) (receivingBase:=area.next)
    (word:=p.cube) (fit:=fit) (perPin:=per) (subRoom:=subRoom) (copied:=copied)
    (processors:=rfl) (literal:=rfl) (teams:=rfl) (literalRoom:=literalRoom) (headRoom:=headerBound) (valid:=valid)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCandidateEmissionInputs
section
/-! # The emitted address, gate count and original header on a returned calendar candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype

local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local notation3 (prettyPrint := false) "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)

open Packing.RoutingOutputs


open RoutingISA.Evaluator.SignedPrep BorderVNP.Cube Physical

private theorem zero_suffix_le (cables cells entries live payload spare : ℕ) :
    TerminalCells.signedGridOutputCount cables cells entries live 37 0 ≤
      TerminalCells.signedGridOutputCount cables cells entries live 37 payload+spare := by
  dsimp only [TerminalCells.signedGridOutputCount]
  omega

/-- At a candidate retained by the selection of the real geometry return,
its own recorded gate packet supplies the public origin and all native tables.
This gives the initial address and emission capacity for the reporter before
the report allocation and the argument return are inspected. -/
theorem SignedCalendarAt.frozenCandidateEmissionInputs
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) (u : Fin (R₁+1))
    {copy : BroadcastFrame} {advice : AdviceLayout} {headerBits : List Bool}
    {machine : TeamOpcode.Macros w₁ 8} {reg : Bank w₁} {before after : Memory w₁}
    {size : ℕ} {g : Fin size → Bool}
    {fields : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    (held : BootResidence (F:=fields) initial₁ u ad₁ (packet₁ u) copy advice
      ((physical₁).publicWords u) machine headerBits before reg g after)
    {ar : CubeArena.Layout} {D₀ : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {budget dim : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R₁+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R₁+1)}
    {pins : Pins.Layout} {cellFields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8}
    {bank : Bank w₁} {mem : Memory w₁} {I : Type*} [Fintype I]
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {Port Operand : Type*} {widths : Port → ℕ} {net : Network dim Port widths}
    {cell : net.Site → Fin ar.cells} {recv : Operand → Fin ar.cells} {span : Operand → ℕ}
    (site : CandidateSite (X:=budget) ar D₀ pp lp word owner decl group (initial₁).frame (initial₁).next pins
      cellFields f guess pub mac bank mem host key sizes net cell recv span)
    {old : Fin 81 → Word w₁} {offset stride ctrl pad used cost : ℕ} {claims : List (List Bool)}
    {profile : Fin cap₁ → Bool} {out : Bank w₁}
    (attained : site.OnReturn old fresh₁ (table₁).size (located₁).outputs w₁ offset stride ctrl
      (List.ofFn profile) claims pad out after used cost) :
    let t := selectedTask
    let d := dir₁
    let fresh := (initial₁).next+7*d.candidates
    let origin := origin₁
    site.fresh=fresh ∧
      origin = Allocation.dest fresh site.profile.length site.gates site.outputs site.width ∧
      TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ site.outputs ∧
      Header (pub 0).val origin t.cube.cables t.cube.cells d.entries (readings site.geometry) := by
  intro t d fresh origin
  have dirs : directory₁=d := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have same : fresh₁=fresh := congrArg (fun v : Directory.Layout => (initial₁).next+7*v.candidates) dirs
  refine ⟨attained.first.trans same,?_,?_,?_⟩
  · rw [attained.copiedProfile,List.length_ofFn,attained.gateCount,attained.outputCount,attained.fieldWidth]
    exact congrArg (fun base => Allocation.dest base cap₁ (table₁).size (located₁).outputs w₁) same
  · rw [attained.outputCount]
    obtain ⟨wp,wd,chunks,arity,_⟩ := cal.locatedGateTable_finishShape grid qpos position initial₁
    have nc : t.cube.cells=CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁) := by
      change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁)=_
      rw [grid.depth_eq]
    have ne : t.cube.cables=(boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles := by
      change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _)=_
      rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
      rfl
    rw [ne,nc,arity]
    change TerminalCells.signedGridOutputCount _ _ J₁ ((R₁+1)*tiles) 37 0 ≤ _
    exact zero_suffix_le ..
  · rw [site.origin,attained.geometryMemory]
    exact (cal.frozenResidence_routingHeader grid qpos position chart reader chargeFit routing u held).1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRecordedEmissionInputs
section
/-! # The emission operands stored in an original candidate return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term

/-- Locate a parameter of the usual emission theorem in the corresponding
native record. The profile is stored in the inner `List.ofFn` argument. -/
private def recordedArgument (v : Expr) (patterns actual : Array Expr) : MetaM Expr := do
  for (p,j) in patterns.zipIdx do
    if let some atArg := p.getAppArgs.idxOf? v then
      return actual[j]!.getAppArgs[atArg]!
  for (p,j) in patterns.zipIdx do
    for (nested,i) in p.getAppArgs.zipIdx do
      if let some k := nested.getAppArgs.idxOf? v then
        let .const head _ := nested.getAppFn | throwError "expected a recorded field application"
        let field := actual[j]!.getAppArgs[i]!
        let some original ← whnfUntil field head | throwError "expected the recorded field {head}"
        return original.getAppArgs[k]!
  throwError "parameter {v} is absent from the three recorded inputs"

private def recordedEmission (head u held site attained : Expr) : MetaM Expr := do
  let prec ← getConstInfo ``SignedCalendarAt.frozenCandidateEmissionInputs
  let tail ← forallTelescope prec.type fun binders _ => do
    let labels ← binders.mapM fun v => do pure (← getFVarLocalDecl v).userName
    let index (n : Name) : MetaM Nat := do
      let some i := labels.idxOf? n | throwError "expected emission parameter {n}"
      return i
    let start ← index `u
    let positions ← #[`held,`site,`attained].mapM index
    let supplied := #[held,site,attained]
    let patterns ← positions.mapM fun i => inferType binders[i]!
    let actual ← (patterns.zip supplied).mapM fun (pattern,term) => do
      let .const name _ := pattern.getAppFn | throwError "expected a native record type"
      let some native ← whnfUntil (← inferType term) name | throwError "expected the native record {name}"
      return native
    -- The host, port and operand universes are fixed by the stored site.
    let .const callee levels := head.consumeMData.getAppFn | throwError "expected the usual partially applied emission proof"
    unless callee == prec.name do throwError "expected the native emission theorem"
    for (pattern,native) in patterns.zip actual do
      for (symbol,level) in pattern.getAppFn.constLevels!.zip native.getAppFn.constLevels! do
        let expected := symbol.instantiateParams prec.levelParams levels
        unless ← isDefEq (mkSort expected) (mkSort level) do throwError "incompatible native input universe"
    let mut args := #[]
    for i in [start+1:binders.size] do
      if let some j := positions.idxOf? i then
        args := args.push supplied[j]!
      else
        args := args.push (← recordedArgument binders[i]! patterns actual)
    return args
  return mkAppN (mkApp head u) tail

/-- Apply the usual emission proof at a selected held state, site, and return. -/
elab (name := emissionOnOriginal) "emissionOnOriginal% " head:term "," u:term "," held:term "," site:term "," attained:term : term => do
  recordedEmission (← elabTerm head none) (← elabTerm u none) (← elabTerm held none)
    (← elabTerm site none) (← elabTerm attained none)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPlannerReportGeometryInputs
section
/-! # The registered geometry header and range on the signed planner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype

local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local notation3 (prettyPrint := false) "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)

open Packing.RoutingOutputs


open RoutingISA.Evaluator.SignedPrep BorderVNP.Cube Physical

/-- The original candidate's geometry return supplies the destination,
output capacity and header for the planner's own cable and cell rectangle. -/
theorem SignedCalendarAt.frozenPlannerReportGeometryInputs
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) (u : Fin (R₁+1))
    {copy : BroadcastFrame} {advice : AdviceLayout} {headerBits : List Bool}
    {machine : TeamOpcode.Macros w₁ 8} {reg : Bank w₁} {before after : Memory w₁}
    {size : ℕ} {g : Fin size → Bool}
    {fields : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    (held : BootResidence (F:=fields) initial₁ u ad₁ (packet₁ u) copy advice
      ((physical₁).publicWords u) machine headerBits before reg g after)
    {ar : CubeArena.Layout} {D₀ : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {budget dim : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R₁+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R₁+1)}
    {pins : Pins.Layout} {cellFields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8}
    {bank : Bank w₁} {mem : Memory w₁} {I : Type*} [Fintype I]
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {Port Operand : Type*} {widths : Port → ℕ} {net : Network dim Port widths}
    {cell : net.Site → Fin ar.cells} {recv : Operand → Fin ar.cells} {span : Operand → ℕ}
    (site : CandidateSite (X:=budget) ar D₀ pp lp word owner decl group (initial₁).frame (initial₁).next pins
      cellFields f guess pub mac bank mem host key sizes net cell recv span)
    {old : Fin 81 → Word w₁} {offset stride ctrl pad used cost : ℕ} {claims : List (List Bool)}
    {profile : Fin cap₁ → Bool} {out : Bank w₁}
    (attained : site.OnReturn old fresh₁ (table₁).size (located₁).outputs w₁ offset stride ctrl
      (List.ofFn profile) claims pad out after used cost) :
    let t := cal.frozenPlannerTask grid qpos position chart reader chargeFit
    let d := dir₁
    let origin := origin₁
    origin=Allocation.dest site.fresh site.profile.length site.gates site.outputs site.width ∧
      TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ site.outputs ∧
      Header (pub 0).val origin t.cube.cables t.cube.cells d.entries (readings site.geometry) := by
  have inputs := cal.frozenCandidateEmissionInputs grid qpos position chart reader chargeFit routing u held site attained
  let geometric := cal.frozenEarlyTask grid qpos position chart reader chargeFit
  let planned := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let equal := geometric.symm.trans planned
  exact ⟨inputs.2.1.trans (congrArg (fun start => Allocation.dest start site.profile.length
    site.gates site.outputs site.width) inputs.1.symm),
    (congrArg (fun t : SignedTaskArena.Layout => TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells
      (dir₁).entries ((dir₁).teams*(dir₁).sites) 37 0 ≤ site.outputs) equal).mp inputs.2.2.1,
    (congrArg (fun t : SignedTaskArena.Layout => Header (pub 0).val origin₁ t.cube.cables t.cube.cells
      (dir₁).entries (readings site.geometry)) equal).mp inputs.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredNativeGeometryTerms
section
/-! # Geometry on the calendar's original returned candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- Read matching parameters at the head of a retained native certificate. -/
private def certificateFields (formal actual : Expr) : MetaM (Array (Expr × Expr)) := do
  let head := (← inferType formal).getAppFn.constName!
  let some registered ← whnfUntil (← inferType actual) head
    | throwError "expected the source certificate {head}"
  let pattern := (← inferType formal).getAppArgs
  return Array.zip pattern registered.getAppArgs

/-- Supply the native report theorem with precisely the parameters recorded
by the returned candidate and its original allocated source. -/
elab "nativeGeometryAtIssuedReport% " C:term:max visit:term:max team:term:max atSite:term:max
    complete:term:max caps:term:max seed:term:max allocation:term:max : term => do
  let actual ← elabTerm C none
  let U ← elabTerm (← `(attainedStarts% $visit)) none
  let active ← elabTerm (← `(attainedPrefix% $visit)) none
  let same ← elabTerm visit none
  let some eq ← whnfUntil (← inferType same) ``Eq | throwError "expected the original owner equality"
  let some owns ← whnfUntil eq.getAppArgs[1]! ``PinStart.ownedVisits |
    throwError "expected the concrete native prefix"
  let n ← forallTelescope (← getConstInfo ``PinStart.ownedVisits).type fun ps _ => do
    for (p,i) in ps.zipIdx do if (← p.fvarId!.getUserName)==`n then return owns.getAppArgs[i]!
    throwError "expected the original input length"
  let e ← elabTerm seed none
  let a ← elabTerm allocation none
  let method := ``ReturnedCandidateReports.reportGeometryOnOriginalVisits
  let signature ← getConstInfo method
  let supplied : List (Name × Expr) := [(`U,U),(`active,active),(`n,n),(`u,← elabTerm team none),
    (`actual,actual),(`located,← elabTerm atSite none),(`complete,← elabTerm complete none),(`caps,← elabTerm caps none),
    (`seed,e),(`alloc,a),(`suffix,mkNatLit 0)]
  forallTelescope signature.type fun params _ => do
    let names ← params.mapM fun p => p.fvarId!.getUserName
    let mut fields := #[]
    for (name,witness) in [(`actual,actual),(`seed,e),(`alloc,a)] do
      let some i := names.idxOf? name | throwError "missing registered input {name}"
      fields := fields ++ (← certificateFields params[i]! witness)
    let mut args := #[]
    for (x,i) in params.zipIdx do
      let name := names[i]!
      if let some value := supplied.lookup name then
        args := args.push value
      else if let some pair := fields.find? (fun pair => pair.1==x) then
        args := args.push pair.2
      else if [`pubAt,`owned,`bankAt].contains name then
        let e := (← inferType x).replaceFVars (params.extract 0 i) args
        let some identity ← whnfUntil e ``Eq | throwError "expected native address identity {name}"
        args := args.push (← mkEqRefl identity.getAppArgs[1]!)
      else throwError "unfilled original native operand {name}"
    let some registered ← whnfUntil (← inferType actual) ``ReturnedCandidateReports | throwError "expected original C"
    let universes := registered.getAppFn.constLevels!
    unless universes.length == signature.levelParams.length do
      throwError "the original candidate and native geometry have different universe arities"
    return mkAppN (mkConst method universes) args

end RoutingISA.Evaluator.SignedPrep

namespace Diagonal
open Lean Meta

/-- Recover the original field's geometry arguments from its actual native
residence, site, and stage. Every additional size or memory is an index of
one of those three records. -/
private def SignedCalendarAt.fragmentOnNativeCandidate (task routing u held site attained : Expr) : MetaM Expr := do
  let fn := ``SignedCalendarAt.frozenPlannerReportGeometryInputs
  let some fixed ← whnfUntil task ``SignedCalendarAt.frozenPlannerTask | throwError "expected the original signed planner"
  let info ← getConstInfo fn
  forallTelescope info.type fun params _ => do
    let names ← params.mapM fun p => p.fvarId!.getUserName
    let supplied : List (Name × Expr) := [(`held,held),(`site,site),(`attained,attained)]
    let mut fields := #[]
    let mut levels : NameMap Level := {}
    for (name,value) in supplied do
      let some index := names.idxOf? name | throwError "missing native field {name}"
      let pattern ← inferType params[index]!
      let head := pattern.getAppFn.constName!
      let some data ← whnfUntil (← inferType value) head |
        throwError "expected native record {head}"
      for (formal,actual) in pattern.getAppFn.constLevels!.zip data.getAppFn.constLevels! do
        if let .param name := formal then levels := levels.insert name actual
      let indexes := Array.zip pattern.getAppArgs data.getAppArgs
      fields := fields ++ indexes
      for (original,registered) in indexes do
        if original.getAppFn.isConstOf ``List.ofFn then
          let some row ← whnfUntil registered ``List.ofFn | throwError "expected the original profile word"
          fields := fields ++ Array.zip original.getAppArgs row.getAppArgs
    let mut args := fixed.getAppArgs ++ #[routing,u]
    unless names[args.size]! == `copy do throwError "unexpected first native geometry operand {names[args.size]!}"
    for x in params.extract args.size params.size do
      let n ← x.fvarId!.getUserName
      if let some v := supplied.lookup n then
        args := args.push v
      else if let some pair := fields.find? (fun pair => pair.1==x) then
        args := args.push pair.2
      else throwError "unfilled native geometry operand {n}"
    let universes ← info.levelParams.mapM fun name => do
      let some level := levels.find? name | throwError "missing universe of native geometry field {name}"
      return level
    return mkAppN (mkConst fn universes) args

end Diagonal

namespace Diagonal
open Lean Meta Elab Term TeamContraction RoutingISA RoutingISA.Evaluator SignedPrep
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option cleanup.letToHave false
private def byName (xs : Array Expr) (n : Name) : MetaM Expr := do
  let some x ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == n)
    | throwError "missing original calendar argument {n}"
  return x

private def namedArgument (spine : Expr) (n : Name) : MetaM Expr := do
  let info ← getConstInfo spine.getAppFn.constName!
  let mut type := info.type
  for x in spine.getAppArgs do
    if type.bindingName! == n then return x
    type := type.bindingBody!
  throwError "missing argument {n} in {info.name}"

private def actualCandidate (report : Expr) : MetaM Expr := do
  let mut result := report
  for _ in [0:2] do
    let some spec ← whnfUntil (← inferType result) ``Exists | throwError "expected attained candidate coordinates"
    result := mkAppN (mkConst ``Classical.choose_spec spec.getAppFn.constLevels!) (spec.getAppArgs.push result)
  let some box ← whnfUntil (← inferType result) ``Nonempty | throwError "expected the returned candidate"
  return mkAppN (mkConst ``Classical.choice box.getAppFn.constLevels!) (box.getAppArgs.push result)


private def certificateAt (inputs : Array Expr) (u actual reached : Expr) : TermElabM Expr := do
  let some returned ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
    throwError "expected the native candidate at the true return"
  let sites ← namedArgument returned `site
  let some site ← whnfUntil (mkApp sites u) ``PreparationFrame.SelectedLookupSites.returnedSite |
    throwError "expected the candidate's original observed site"
  let stages := mkAppN (mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages site.getAppFn.constLevels!) site.getAppArgs
  let lifetime := mkProj ``And 0 stages
  let some ex ← whnfUntil (← inferType lifetime) ``Exists | throwError "missing the attained native site stages"
  let issued := mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push lifetime)
  let retained := mkProj ``And 0 issued
  let boot := mkProj ``And 0 (mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 issued)))
  let cal ← exprToSyntax (← byName inputs `cal)
  let op ← byName inputs `oper
  let grid ← exprToSyntax (← mkProjection op `grid)
  let routing ← mkProjection op `routing
  let qpos ← exprToSyntax (← byName inputs `qpos)
  let pos ← exprToSyntax (← byName inputs `position)
  let chart ← exprToSyntax (← byName inputs `chart)
  let reader ← exprToSyntax (← byName inputs `reader)
  let charge ← exprToSyntax (← byName inputs `chargeFit)
  let team ← exprToSyntax u
  let task ← elabTerm (← `(($cal).frozenPlannerTask $grid $qpos $pos $chart $reader $charge)) none
  synthesizeSyntheticMVarsNoPostponing
  let fragment ← SignedCalendarAt.fragmentOnNativeCandidate task routing u boot site retained
  withLetDecl `returnedGeometry (← inferType fragment) fragment fun geom => do
    let loc ← exprToSyntax (mkProj ``And 0 geom)
    let complete ← exprToSyntax (mkProj ``And 0 (mkProj ``And 1 geom))
    let caps ← exprToSyntax (mkProj ``And 1 (mkProj ``And 1 geom))
    let c ← exprToSyntax actual
    let same ← exprToSyntax reached
    let receipt ← elabTerm (← `(preparedOnAttainedOwner% $c $same $team)) none
    let alloc ← exprToSyntax receipt
    let proof ← elabTerm (← `(nativeGeometryAtIssuedReport% $c $same $team $loc $complete $caps
      (($alloc).2.source_seed ($alloc).1.1) (($alloc).2.source_allocation ($alloc).1.2))) none
    mkLetFVars #[geom] proof

/-- Instantiate the native report geometry at every field and receiving team of
a calendar's returned-candidate theorem. Its result includes the attained
equality with the original owner visits. -/
def SignedCalendarAt.geometryOnCandidateFields (candidate : Name) : MetaM Expr := do
  let constant ← mkConstWithLevelParams candidate
  let type ← inferType constant
  forallBoundedTelescope type (some type.getForallArity) fun inputs _ => do
    let family := mkAppN constant inputs
    let .forallE _ field _ _ ← whnf (← inferType family) | throwError "expected the original field"
    let proof ← withLocalDeclD `f field fun f => do
      let source := mkApp family f
      let actual ← actualCandidate (mkProj ``And 0 source)
      let reached := mkProj ``And 1 source
      let some report ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
        throwError "expected the candidate's native report"
      let sites ← namedArgument report `site
      let .forallE _ teams _ _ ← whnf (← inferType sites) | throwError "expected the registered teams"
      withLocalDeclD `u teams fun u => do
        let atTeam ← TermElabM.run' (certificateAt inputs u actual reached)
        mkLambdaFVars #[f,u] atTeam
    mkLambdaFVars inputs proof

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupHostCapacity
section
/-! # Cell capacity on the installed planner's selected history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)

local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit

/-- The supplied words, private gap, and all original descriptions assigned to
one cell of the selected history fit its allocated stride in the lookup planner. -/
theorem SignedCalendarAt.frozenLookupHostCapacity
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    ∀ c, Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
      (task₁).p.privateGap+(∑ j : Fin (dir₁).entries,
        if (cellsAt[values,history]) ((hostsAt[values,history]) j)=c then (dir₁).description else 0)
        ≤ (planner).cube.cellStride := by
  intro c
  exact ((cal.frozenSites_publish_cells grid qpos position chart reader chargeFit values history c).1).trans_eq
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride)
      (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedApplication
section
/-! # Calendar operands for issuing the original registered prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe u

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local notation3 (prettyPrint := false) "frame₁" => fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val
local notation3 (prettyPrint := false) "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "bounds" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local notation3 (prettyPrint := false) "words" => (geoSeed).eval x₁
local notation3 (prettyPrint := false) "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "calcOrigin" =>
  Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁
local notation3 (prettyPrint := false) "cells₁" => Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "arena₁" => (RoutingISA.CubeArena.selectedSizes arenaBase
  (BorderVNP.Cube.alphabet scales.α (l+1)) ((R₁+1)*TeamScales.exterior ξ₁ r₁ (l+1))
  cells₁ ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) (d₁+1)))
  (dir₁).candidates (R₁+1) r₁ (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task₁" => SignedTaskArena.Layout.mk arena₁ (cube.cubeID paid) (selectedTask).p
local notation3 (prettyPrint := false) "ctl(" o ")" => Packing.RoutingOutputs.controlsBase o (arena₁).cables cells₁
  (dir₁).entries ((R₁+1)*tiles)
local notation3 (prettyPrint := false) "report(" fr "," o ")" =>
  DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after fr (ctl(o))
    (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (arena₁).stop
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," o ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ (fun _ => (initial₁).frame) (fun _ => o) (Subtype.val rt)
local notation3 (prettyPrint := false) "frameAt(" u ")" => ((selectedSites).publicWords u 0).val

open DiagonalTallyAllocation
local notation3 (prettyPrint := false) "queryCount" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size₁) (budget₁+6) w₁ scalarIDs)
local notation3 (prettyPrint := false) "guessCount" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size₁))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

set_option cleanup.letToHave false in
/-- The exact inputs used by the chosen source registration at a team: the
allocated row and each of its marks, all continuation addresses, replay
space, and the scalar IDs and maximum count for the issued directory. -/
theorem SignedCalendarAt.frozenIssuedApplication
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (values : matrices) (hist : histAt(values)) (route : (coreAt(values,hist)).Route cube.width)
    (u : Fin (R₁+1)) (axis : Fin (cube.pred+1)) :
    let fr := frameAt(u)
    let eqF := (cal.frozenSites_frame grid qpos position chart reader chargeFit u).symm
    let castFrame := congrArg (fun j => report(j,origin₁)) eqF
    let r := (rowsAt(values,hist,route,origin₁)).atLayout castFrame
    ReportAllocation (task₁).before (task₁).after ((arena₁).cellWriter fr (ctl(origin₁)) axis)
        (report(fr,origin₁)) (r.cells u) (task₁).after.reportCursor ∧
      (∀ c ∈ r.cells u, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter<2^w₁ ∧ g.place<w₁) ∧
      (task₁).FinishAddresses initial₁ (ctl(origin₁)) (task₁).cube.header.profile (task₁).cube.n
        (task₁).cube.header.d (task₁).cube.header.cap w₁ w₁ queryCount guessCount reader.gates ∧
      CubeConstants.valueBound (task₁).id < 2^w₁ ∧ (task₁).cube.ReplayRoom w₁ (initial₁).frame ∧ (directory₁).candidates ≤ (task₁).cube.maxRows ∧
      ∀ e : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
        (task₁).id e = (Fintype.equivFin scalarIDs (Sum.inr e)).val := by
  intro fr eqF castFrame r
  have banks := cal.issuedReportAllocation grid qpos position chart reader chargeFit values hist route u axis
  have placement := cal.frozenIssuedPlacement grid qpos position chart reader chargeFit
  have taskEq : selectedTask = task₁ := by
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    rfl
  have limits := cal.frozenBuilderRoom grid qpos position chart reader chargeFit oper.routing
  have addresses := cal.frozenIssuedFinishAddresses grid qpos position chart reader chargeFit oper.post
  change (selectedTask).FinishAddresses _ _ _ _ _ _ _ _ _ _ _ at addresses
  rw [taskEq] at addresses limits
  have control : Packing.RoutingOutputs.controlsBase origin₁ (arena₁).cables (arena₁).cells
      (directory₁).entries ((directory₁).teams*(directory₁).sites) = ctl(origin₁) := by
    rw [placement.1]
    rfl
  rw [control] at addresses
  have cap := placement.2.2.2.1
  rw [taskEq] at cap
  have bound : (directory₁).candidates ≤ (task₁).cube.maxRows := by
    rw [placement.1]
    exact cap
  exact ⟨banks.1,banks.2,addresses,oper.dictionary,limits.2.2.1,bound,fun _ => rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
