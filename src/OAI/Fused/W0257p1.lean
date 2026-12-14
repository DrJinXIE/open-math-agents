-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0163
import OAI.Computability.BorderVNP.DiagonalCalendarIssuedRowEmission
import OAI.Computability.BorderVNP.DiagonalCalendarBareOwnedHostWords
import OAI.Computability.BorderVNP.DiagonalCalendarLookupHostKeys
import OAI.Fused.W0232
import OAI.Fused.W0057
import OAI.Fused.B0022
import OAI.Fused.W0167
import OAI.Fused.W0178
import OAI.Fused.W0220
import OAI.Fused.W0249a
import OAI.Fused.W0165
import OAI.Fused.W0211
import OAI.Fused.W0210
import OAI.Fused.W0203

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupArgumentEmission
section
/-! # Funding the argument on the original installed source

The returned source supplies the actual words and slotted writer to the local
emission on that same report, including the public registers retained there.
-/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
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
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites oper.grid qpos position chart reader chargeFit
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
open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁


open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

set_option cleanup.letToHave false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

local notation3 (prettyPrint := false) "wiring₁" => SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1)
  prog₁ (geo₁).fits ((selectedSites).enrichedFree prog₁ (signedProgram (cube.cubeID paid)).program (l+1) ec₁ ℓ₁) pins₁


open CellPacketGeometry.History.Native FiniteEvaluator SignedPrep FragmentRows CellDispatch


private def storeIssuedArgument {P : Prop} (proof : P) : PSigma (fun Q : Prop => Q) :=
  ⟨P,proof⟩

open Lean Meta Elab Term in
local elab "atReportedPrefix% " family:ident " [" parameters:ident,* "]" : term => do
  let readLocal (id : TSyntax `ident) : TermElabM Expr := do
    let val ← getFVarFromUserName id.getId
    addTermInfo' id val
    return val
  let report ← readLocal family
  let values ← parameters.getElems.mapM readLocal
  return mkAppN report values

private theorem storedAtPublicFrame {w base observed frame : ℕ}
    {published placed : VPVNP.BurstRAM.Memory w} {rows : List Packing.Directory.Row}
    (publicFrame : observed=frame) (stored : published=Packing.Directory.ISA.publish placed frame base rows) :
    published=Packing.Directory.ISA.publish placed observed base rows := by
  cases publicFrame
  exact stored

open Lean Meta Elab Term in
/-- Read the publication at the frame in this original operand. -/
local elab "storedAtOperand%" recorded:term:max frame:term:max : term => do
  let stored ← elabTerm recorded none
  let same ← elabTerm frame none
  let some supplied ← whnfUntil (← inferType stored) ``Eq | throwError "expected the stored directory"
  let some earlier ← whnfUntil supplied.getAppArgs[2]! ``Packing.Directory.ISA.publish
    | throwError "expected the actual directory publisher"
  let some frameEq ← whnfUntil (← inferType same) ``Eq | throwError "expected the original public frame"
  let #[w, placed, head, base, rows] := earlier.getAppArgs | throwError "unexpected directory publisher indices"
  return mkAppN (Lean.mkConst ``storedAtPublicFrame)
    #[w, base, frameEq.getAppArgs[1]!, head, supplied.getAppArgs[1]!, placed, rows, same, stored]

open Lean Meta Elab Term RoutingISA.Evaluator RoutingISA.SignedTaskArena in
private def slotReceiptArguments (writer same published held : Expr) : MetaM (Array Expr × List Level) := do
  let some slots ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "expected the original slots"
  let some framed ← whnfUntil (← inferType held) ``ReportWords | throwError "expected held report words"
  let some address ← whnfUntil (← inferType same) ``Eq | throwError "expected the realized public registers"
  let some output ← whnfUntil (← inferType published) ``Eq | throwError "expected the published directory"
  return (slots.getAppArgs ++ framed.getAppArgs ++
    #[address.getAppArgs[1]!, output.getAppArgs[1]!, writer, same, published, held], slots.getAppFn.constLevels!)

open Lean Meta Elab Term RoutingISA.Evaluator in
/-- Pair the selected source writer with the report's retained public memory. -/
local elab "slotsOnReportedWords%" writer:term:max same:term:max stored:term:max held:term:max : term => do
  let supplied := #[(`writer, ← elabTerm writer none), (`publicEq, ← elabTerm same none),
    (`stored, ← elabTerm stored none), (`held, ← elabTerm held none)]
  RecordedApplication.fromEvidence ``SlottedWriter.onReportReturn `held supplied
    fun args => slotReceiptArguments args[0]! args[1]! args[2]! args[3]!

open Lean Meta Elab Term RoutingISA.Evaluator RoutingISA.SignedTaskArena in
/-- Supply the private row and typeclass parameters recorded by the selected
writer and its retained report to the already prepared call. -/
local elab "finishSubmittedRows%" reached:ident memory:term:max here:term:max
    words:term:max slot:term:max report:term:max observation:term:max : term => do
  let original ← getFVarFromUserName reached.getId
  addTermInfo' reached original
  let remaining := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 original))
  let writer ← elabTerm slot none
  let kept ← elabTerm report none
  let studied ← elabTerm observation none
  let cables := mkProj ``And 0 (mkProj ``And 1 (mkProj ``And 1 studied))
  let some slots ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "expected the returned writer"
  let some held ← whnfUntil (← inferType kept) ``ReportWords | throwError "expected its retained words"
  let #[_, _, _, _, _, pins, _, placed, rawBase, sites, sitesFinite, hosts, indices, widths] := slots.getAppArgs
    | throwError "unexpected original slotted writer parameters"
  let #[_, _, _, written, _, _] := held.getAppArgs | throwError "unexpected original report word parameters"
  let rows := #[← elabTerm memory none, ← elabTerm here none, ← elabTerm words none,
    rawBase, placed, written, sites, sitesFinite, hosts, indices, widths, pins]
  forallBoundedTelescope (← inferType remaining) (some 6) (whnfType:=true) fun emission _ => do
    unless emission.size == 6 do throwError "expected the original emitter and its three return equations"
    let reader := mkAppN (mkAppN remaining emission) rows
    let completed ← fundedRowsWithRecordedSlots reader cables writer kept
    mkLambdaFVars emission completed

private noncomputable def lookupArgumentEmission
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (capacity : cal.LookupReportCapacityAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opened : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (deliveryAt : cal.LookupBundleDeliveryAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    PSigma (fun P : Prop => P) :=
  let program := cal.frozenEmissionOnIssuedRows oper qpos position chart reader chargeFit values h i hist claim
    raw allowed publication capacity opened deliveryAt
  let selected := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let host := cal.originalBareOwnedHostFamily oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let addresses := cal.frozenLookupHostKeys oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let locate := (cal.frozenHostReportAtCells oper.grid qpos position chart reader chargeFit values hist).2
  let names := (cal.frozenRegisteredResidentCoordinates oper.grid qpos position chart reader chargeFit values hist).1
  let axis := Fin.ofNat (cube.pred+1) (BorderVNP.Cube.Physical.readCode (cube.pred+1) raw.val.1)
  let reportFrames := onReturnedCalendar% selected for SignedCalendarAt.frozenLookupReportFragmentRoom at [publication, capacity, opened]
  storeIssuedArgument <| onPhysicalReportOpening% program with operands H delivery eqTab eqRow writer runs pins recv q
      endRows handoff observed good u same advance run seed alloc as originalReturn =>
    let opening := atReportedPrefix% opened
      [operands, H, delivery, eqTab, eqRow, writer, runs, pins, recv, q, endRows, handoff, observed]
    let z := (originalLookupFrame% selected).replay (cal.frozenRouteBlock chart reader chargeFit) operands
    let published := originalReportEvidence% publication at [z.1]
    let limits := originalReportEvidence% capacity at [z.1, q.val]
    let physical := applyBareFamily% host at
      [operands,H,delivery,eqTab,eqRow,writer,runs,pins,recv,q,endRows,handoff,observed,published,limits,opening]
    let mat := q.val.atRegisteredOwner names
    let incoming := opening.2 u
    let mem := locate mat i endRows u advance run _ (fun t => (opening.2 t).ready)
      (originalPaidPlacement% incoming) axis originalReturn.2.1 seed alloc physical
    let here := mem.choose_spec.1
    let words := mem.choose_spec.2.2
    let exterior := z.1
    let native := atReportedPrefix% addresses [exterior, u]
    let slot := Classical.choice native.2.2.1
    let kept := originalReturn.2.2.1
    let frameAt := atReportedPrefix% reportFrames
      [operands,H,delivery,eqTab,eqRow,writer,runs,pins,recv,q,endRows,handoff,observed]
    let measured := frameAt u advance run seed alloc rfl
    let pubEq := (handoff.pub u).trans (runs u).1
    let stored := storedAtOperand% native.2.1 (cal.frozenSites_frame oper.grid qpos position chart reader chargeFit u)
    let installed := slotsOnReportedWords% slot pubEq stored kept
    finishSubmittedRows% originalReturn mem.choose here words installed.1 installed.2 measured

/-- The true argument emitter on every independent matching return has the original
private bytes and a funded evaluator for every emitted owner row. -/
theorem SignedCalendarAt.frozenLookupArgumentEmission
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (capacity : cal.LookupReportCapacityAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opened : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (deliveryAt : cal.LookupBundleDeliveryAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (lookupArgumentEmission cal oper qpos position chart reader chargeFit values h i hist claim
      raw allowed publication capacity opened deliveryAt).1 :=
  (lookupArgumentEmission cal oper qpos position chart reader chargeFit values h i hist claim
    raw allowed publication capacity opened deliveryAt).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMarkersAtReportedExterior
section
/-! # Issued geometry markers on the checked site at its original exterior -/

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
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] stretch Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries

private def keepPacket {P : Prop} (packet : P) : PSigma (fun claim : Prop => claim) := ⟨P,packet⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
private noncomputable def SignedCalendarAt.returnedMarkers :
    PSigma (fun claim : Prop => claim) :=
  let registered := cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit
  keepPacket <| fun values h reports pin hist claim raw allowed origin (u : Fin (R₁+1)) =>
    let chosen := (registered values h reports pin hist claim).sites raw allowed
    let attained := ((originalLookupStages% chosen) origin u).1
    let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d
        (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) :=
      ⟨(codec(values)) hist, raw.val, claim⟩
    let wire : HeaderExterior layout₁ p.bits :=
      (HeaderExterior.changeLayout layout₁ _ (originalLookupHeader% chosen).symm p.bits).symm origin
    recordedReturnMemory% (cal.frozenMarkerPacketOnInstalledReturn oper.grid qpos position chart reader chargeFit
      values hist p rfl wire u (fullPin h)) attained.choose attained.choose_spec.1

/-- The registered original site's own completed startup return supplies its packet of marker
words, inverse ranks and marker bounds on the receiving team. -/
theorem SignedCalendarAt.markersAtOriginalReportedExterior :
    (cal.returnedMarkers oper qpos position chart reader chargeFit).1 :=
  (cal.returnedMarkers oper qpos position chart reader chargeFit).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMarkersOnOriginalReports
section
/-! # The issued marker packet on every original reported field and receiving team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ReportedFieldMarkers
open Lean Meta Elab Term Command RoutingISA RoutingISA.Evaluator TeamContraction

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4000

private def projection (x : Expr) (i : Nat) : MetaM Expr := do
  let t ← whnf (← inferType x)
  let some n := t.getAppFn.constName? | throwError "missing native product"
  return mkProj n i x

private def indexed (args : Array Expr) (key : Name) : MetaM Nat := do
  let some ix ← args.findIdxM? fun x => return (← x.fvarId!.getUserName) == key |
    throwError "missing original input {key}"
  return ix

/-- The registered native owner carries its actual source exterior as an index. -/
private def ownerIndex (owner : Expr) : TermElabM (Expr × Expr) := do
  let scope ← instantiateLCtxMVars (← getLCtx)
  let ty ← match Kernel.check (← getEnv) scope (ShareCommon.shareCommon owner) with
    | .ok t => pure t
    | .error err => throwError "invalid original ownership: {err.toMessageData (← getOptions)}"
  let some receipt ← whnfUntil ty ``PreparationFrame.ReturnedOwnershipAt |
    throwError "the original cell owner has no attained exterior"
  let sig ← getConstInfo ``PreparationFrame.ReturnedOwnershipAt
  forallBoundedTelescope sig.type (some receipt.getAppNumArgs) fun args _ =>
    return (receipt.getAppArgs[← indexed args `origin]!,receipt.getAppArgs[← indexed args `R]!)

private def markerOnField (inputs : Array Expr) (checks f : Expr) : TermElabM (Expr × Expr) := do
  let take := fun (key : Name) => do return inputs[← indexed inputs key]!
  let syntaxOf := fun (key : Name) => do exprToSyntax (← take key)
  let pin ← projection f 0
  let tail ← projection f 1
  let hist ← projection tail 0
  let parts ← projection tail 1
  let route ← projection (← projection parts 0) 0
  let claim ← projection (← projection parts 1) 0
  let cal ← syntaxOf `cal
  let oper ← syntaxOf `oper
  let position ← syntaxOf `position
  let chart ← syntaxOf `chart
  let reader ← syntaxOf `reader
  let charge ← syntaxOf `chargeFit
  let values ← syntaxOf `values
  let qpos ← syntaxOf `qpos
  let hi ← exprToSyntax hist
  let rt ← exprToSyntax route
  let honest ← elabTerm (← `(SignedCalendarAt.frozenRouteAllowedForOwner $cal ($oper).grid $qpos $position $chart $reader $charge $values $hi)) none
  let declared ← elabTerm (← `(SignedPrep.routeBroadcast (SignedCalendarAt.frozenPlannerTask $cal ($oper).grid $qpos $position $chart $reader $charge).cube _ $rt)) none
  let entries ← elabTerm (← `(SignedCalendarAt.frozenFrameEntries $cal ($oper).grid $qpos $position $chart $reader $charge $values)) none
  synthesizeSyntheticMVarsNoPostponing
  let allowed := mkApp (← instantiateMVars honest) route
  let raw ← instantiateMVars declared
  let issued ← nativeWriterOnCheckedRoutes checks
  let w := issued.getAppArgs
  let owner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates)
    (w.extract 0 (w.size-1) ++ #[← instantiateMVars entries,checks,f])
  let (anchor, teamPred) ← ownerIndex owner
  let family := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.markersAtOriginalReportedExterior) inputs
  let observed := mkAppN family #[pin,hist,claim,raw,allowed,anchor]
  let team := mkApp (Lean.mkConst ``Fin) (mkApp (Lean.mkConst ``Nat.succ) teamPred)
  withLocalDeclD `u team fun u => do
    let marked := mkApp observed u
    let ctx ← instantiateLCtxMVars (← getLCtx)
    let type ← match Kernel.check (← getEnv) ctx (ShareCommon.shareCommon marked) with
      | .ok t => pure t
      | .error err => throwError "invalid marker on the original field: {err.toMessageData (← getOptions)}"
    let some predicate ← whnfUntil type ``SignedCalendarAt.frozenIssuedMarkerPacket |
      throwError "expected the complete packet on this returned geometry"
    let vars := inputs ++ #[f,u]
    return (← mkForallFVars vars predicate,← mkLambdaFVars vars marked)

run_cmd liftTermElabM do
  let prior ← getConstInfo ``SignedCalendarAt.routeReadbackOnOriginalReports
  let (type,proof) ← forallTelescope prior.type fun params _ => do
    let inputs := params.extract 0 ((← indexed params `reports)+1)
    let checks := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeInputsOnOriginalReports) inputs
    let writer ← nativeWriterOnCheckedRoutes checks
    let .forallE _ field _ _ ← whnf (← inferType writer) | throwError "missing true native field"
    withLocalDeclD `f field fun f => markerOnField inputs checks f
  let proof := ShareCommon.shareCommon (← instantiateMVars proof)
  if proof.hasFVar || proof.hasMVar || proof.hasSorry then throwError "unclosed marker proof"
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedMarkersOnOriginalReports
  let signature := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalReportedMarkerStatement
  let fullType := ShareCommon.shareCommon type
  addDecl (.defnDecl {name := signature, levelParams := prior.levelParams, type := .sort .zero, value := fullType, hints := .abbrev, safety := .safe})
  let some _ := (← getEnv).toKernelEnv.find? signature | throwError "unregistered marker proposition"
  addDocStringCore signature "The issued marker packet on the returned geometry of each original field and receiving team."
  let target := Lean.mkConst signature (prior.levelParams.map Level.param)
  addDecl (.thmDecl {name, levelParams := prior.levelParams, type := target, value := proof})
  let some _ := (← getEnv).toKernelEnv.find? name | throwError "unregistered marker theorem"
  addDocStringCore name "The registered field’s own returned geometry contains the issued marker words, inverse ranks and marker bounds at the exterior of its actual owner."

end Diagonal.ReportedFieldMarkers

end BorderVNP
end Computability
end OAI
end
