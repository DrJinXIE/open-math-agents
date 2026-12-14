-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0022
import OAI.Fused.W0167
import OAI.Fused.W0178
import OAI.Fused.W0232
import OAI.Fused.W0249a
import OAI.Fused.W0165
import OAI.Fused.W0231p0
import OAI.Fused.W0223
import OAI.Fused.W0211
import OAI.Fused.W0209
import OAI.Fused.W0141
import OAI.Fused.W0087
import OAI.Fused.W0220
import OAI.Fused.W0233
import OAI.Fused.W0180
import OAI.Fused.W0234
import OAI.Fused.W0175
import OAI.Computability.BorderVNP.DiagonalCalendarSuppliedHostSource
import OAI.Fused.W0168
import OAI.Fused.W0179
import OAI.Fused.W0190

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRegisteredReportTaskImageOnOriginalReports
section
/-! # Report operands on the actual returned site of the registered frame -/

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
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "geom₁" =>
  (selectedTask).withNetwork (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
    ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

private def retainRegisteredTaskImages {P : Prop} (read : P) : PSigma (fun goal : Prop => goal) :=
  ⟨P,read⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
private noncomputable def SignedCalendarAt.registeredImagesOnOriginalReports : PSigma (fun goal : Prop => goal) :=
  let registered := cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit
  retainRegisteredTaskImages <| fun values h reports i hist claim raw allowed operands (u : Fin (R₁+1)) =>
    let checked := registered values h reports i hist claim
    let chosen := checked.sites raw allowed
    let frame := checked.inputs.sites.frame raw allowed
    let anchor := (frame.replay hold₁ operands).1
    let seen := ((originalLookupStages% chosen) anchor u).1
    let ret := seen.choose
    let recorded := seen.choose_spec.1
    let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d
        (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) :=
      ⟨(codec(values)) hist, raw.val, claim⟩
    let wire : HeaderExterior layout₁ p.bits :=
      (HeaderExterior.changeLayout layout₁ _ (originalLookupHeader% chosen).symm p.bits).symm anchor
    recordedReturnMemory% (cal.frozenPlannerReportImageOnInstalledReturn oper.grid qpos position chart reader chargeFit
      oper.routing values hist p rfl wire u (fullPin h)) ret recorded

/-- Given all original report observations, the admitted declaration's own returned
site supplies its bounded descriptor and three frame operands at every replay and team. -/
theorem SignedCalendarAt.registeredReportTaskImageOnOriginalReports :
    (cal.registeredImagesOnOriginalReports oper qpos position chart reader chargeFit).1 :=
  (cal.registeredImagesOnOriginalReports oper qpos position chart reader chargeFit).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportScan
section
/-! # Recorded report layouts and scan results at their actual paid addresses -/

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
local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
open CellMacro.Generator

/- Apply a report consumer using the exact port enumeration carried in the
actual funded packet, together with its original schema types. -/
open Lean Meta

local elab "originalBillingOn%" source:term:max operative:term:max : term => do
  let checks ← Lean.Elab.Term.elabTerm source none
  let execution ← Lean.Elab.Term.elabTerm operative none
  forallBoundedTelescope (←inferType checks) (some 3) fun _ result => do
    let some op ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks | throwError "expected original route"
    let args:=op.getAppArgs
    let rate ← mkProjection execution `post
    return mkAppN (←mkConstWithLevelParams ``SignedCalendarAt.chargeReportOnOriginal)
      (args.extract 0 (args.size-3) ++ #[rate,checks])

local elab "atReturnedLayout%" receiver:term:max layout:term:max : term => do
  let pay ← Lean.Elab.Term.elabTerm receiver none
  let chart ← Lean.Elab.Term.elabTerm layout none
  let some earnedChart ← whnfUntil (←inferType chart) ``Eq | throwError "expected the earned chart"
  let target ← forallBoundedTelescope (←inferType pay) (some 14) fun vars _ => do
    let some field ← vars.findM? (fun x=>return (←x.fvarId!.getDecl).userName==`layout)
      | throwError "expected a layout in the actual payer"
    let some fixed ← whnfUntil (←inferType field) ``Eq | throwError "expected the layout equality"
    return fixed.getAppArgs.back!
  let equality ← mkEq earnedChart.getAppArgs[1]! target
  return mkApp2 (mkConst ``id [.zero]) equality chart

local elab "originalReturnedPrefix%" source:term:max : term => do
  let checks ← Lean.Elab.Term.elabTerm source none
  forallBoundedTelescope (← inferType checks) (some 3) fun _ result => do
    let some checked ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks | throwError "expected the returned route"
    let raw := checked.getAppArgs
    return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedBareTupleAtOfCandidates)
      ((raw.extract 0 (raw.size-3)).push checks)

local elab "returnedFieldDomain%" rule:term:max : term => do
  SignedCalendarAt.nextIssuedInput (← Lean.Elab.Term.elabTerm rule none)

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- Recover the input chart from the team whose restored field produced this report. -/
private noncomputable def layoutFromOriginalLookup
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (replay : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma fun result : Prop => result :=
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h replay
  let originalTuple := originalReturnedPrefix% checks
  let nodes := (boots₁).2.choose (fullPin h)
  let payments := originalBillingOn% checks oper
  ⟨_,fun (f : returnedFieldDomain% originalTuple) (u : Fin (R₁+1)) =>
    let z := originalTuple f
    let layout := cal.frozenFundedLayoutAtIssuedControl oper.grid qpos position chart reader chargeFit u (nodes z.1 u)
    atReturnedLayout% (@payments f u) layout⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
/-- On each returned field, the chart of the restored team has the exact layout expected by the paid report. -/
theorem SignedCalendarAt.layoutAtOriginalReportedInputs
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (replay : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (layoutFromOriginalLookup cal oper qpos position chart reader chargeFit values h replay).1 :=
  (layoutFromOriginalLookup cal oper qpos position chart reader chargeFit values h replay).2

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- Read the three native scanner facts from the single emitted report. -/
private noncomputable def scanFromOriginalLookup
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (replay : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma fun result : Prop => result :=
  let frames := cal.fundedEmissionOnOriginalReports oper qpos position chart reader chargeFit values h replay
  ⟨_,fun (f : returnedFieldDomain% frames) (u : Fin (R₁+1)) =>
    let same := cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit
    let attained := frames f u
    let scan := attained.2.choose_spec.choose_spec.choose_spec
    let header := issuedAtPhysicalNetwork% same (attained.1)
    let placement := issuedAtPhysicalGeometry% same (scan.2.2.1)
    let words := issuedControlsAtPhysicalNetwork% same (scan.2.2.2)
    And.intro header (And.intro placement words)⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
/-- The original lookup yields the reported frame, sparse geometry and all 37 native control words used at the paid addresses. -/
theorem SignedCalendarAt.scanAtOriginalReportedInputs
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (replay : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (scanFromOriginalLookup cal oper qpos position chart reader chargeFit values h replay).1 :=
  (scanFromOriginalLookup cal oper qpos position chart reader chargeFit values h replay).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportHostHistory
section
/-! # Host words on each return of the original reports -/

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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable [Fact (8 ≤ header)] (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open Lean Meta Elab Term
private partial def reportAtHistory (model hist : Term) : TermElabM Term := do
  match model with
  | `(($m)) => reportAtHistory m hist
  | `($fn $args*) => `($fn $args* $hist)
  | _ => throwError "expected the original calendar report family"

private def stageOnOriginal (stage : Name) (report : Expr) : MetaM Expr :=
  RecordedApplication.fromEvidence stage `C #[(`C,report)] fun entries => do
    let C := entries[0]!
    let some reached ← whnfUntil (← inferType C) ``SignedPrep.ReturnedCandidateReports
      | throwError "missing the reached physical report"
    return (reached.getAppArgs.push C,reached.getAppFn.constLevels!)

local elab "originalScopedHostHistory%" checks:term:max readback:term:max room:term:max layout:term:max
    service:term:max fixed:term:max model:term:max capacity:term:max : term => do
  let lets := (← getLCtx).getFVarIds
  let operand (stx : Syntax) := do instantiateMVars (← zetaDeltaFVars (← elabTerm stx none) lets)
  let check ← operand checks
  let native ← nativeWriterOnCheckedRoutes check
  let issuer ← operand readback
  let admitted ← operand room
  let planner ← operand layout
  let upper ← operand service
  let hold ← operand fixed
  let .forallE _ fieldType _ _ ← whnf (← inferType native) | throwError "missing native returned original field"
  withLocalDeclD `originalField fieldType fun f => do
    let cluster := mkProj ``Sigma 0 f
    let registeredTuple := mkProj ``Sigma 1 f
    let hist := mkProj ``Sigma 0 registeredTuple
    let tail := mkProj ``Sigma 1 registeredTuple
    let route := mkProj ``Subtype 0 (mkProj ``Sigma 0 tail)
    let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 tail)
    let checked := mkApp3 issuer cluster hist claim
    let correct := mkApp (mkApp admitted hist) route
    let plannerS ← exprToSyntax planner
    let routeS ← exprToSyntax route
    let raw ← elabTerm (← `(SignedPrep.routeBroadcast ($plannerS).cube _ $routeS)) none
    synthesizeSyntheticMVarsNoPostponing
    let raw ← instantiateMVars raw
    let selected := mkApp2 (mkProj ``CheckedRouteReadback 1 checked) raw correct
    let trueReader := mkProj ``PSigma 1 (mkAppN upper #[cluster,hist,claim,raw])
    let s ← exprToSyntax selected
    let reader ← exprToSyntax trueReader
    let finish := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostSourceFromOriginalWriter)
      (native.getAppArgs.push f)
    let .forallE _ callback _ _ ← whnf (← inferType finish) | throwError "missing the continuation of the original host writer"
    let earned := mkProj ``And 0 (mkApp2 (mkProj ``CheckedRouteReadback 2 checked) raw correct)
    let earnedS ← exprToSyntax earned
    let rawS ← exprToSyntax raw
    let words ← elabTerm (← `(declaredWords ($plannerS).cube _ (decodedBroadcast ($plannerS).cube ($rawS).val)
      ⟨$routeS,(decoded_routeBroadcast ($plannerS).cube _ $routeS).symm⟩)) none
    synthesizeSyntheticMVarsNoPostponing
    let ws ← exprToSyntax (← instantiateMVars words)
    let clock ← exprToSyntax hold
    let frame ← elabTerm (← `(originalLookupFrame% $s)) none
    let fr ← exprToSyntax frame
    let exterior ← elabTerm (← `((($fr).replay $clock $ws).1)) none
    let x ← exprToSyntax exterior
    let modelS ← reportAtHistory model (← exprToSyntax hist)
    let reports ← elabTerm (← `(frozenReportKAtLookup% $modelS $clock ($rawS).val $s)) none
    let reportS ← exprToSyntax reports
    let capType ← elabTerm (← `(originalReportStage% $reportS .capacity)) none
    let cap ← elabTerm (← `(calendarSiteReportCapacity% $capacity $rawS)) (some capType)
    let capS ← exprToSyntax cap
    forallBoundedTelescope callback (some 12) fun args originalResult => do
      unless args.size==12 do throwError "different native writer arity"
      let v ← args.mapM exprToSyntax
      let candidate ← elabTerm (← `(chosenReportOnOriginalReturn% $earnedS $ws
        $(v[0]!) $(v[1]!) $(v[2]!) $(v[3]!) $(v[4]!) $(v[5]!) $(v[6]!) $(v[7]!)
        $(v[8]!) $(v[9]!) $(v[10]!) $(v[11]!))) none
      let publication ← exprToSyntax (← stageOnOriginal ``SignedPrep.ReturnedCandidateReports.toPublication candidate)
      let opening ← exprToSyntax (← stageOnOriginal ``SignedPrep.ReturnedCandidateReports.toOpening candidate)

      let receiver ← elabTerm (← `(applyOriginalHostOnReplay% $reader $s $x at
        [$ws, $(v[0]!), $(v[1]!), $(v[2]!), $(v[3]!), $(v[4]!), $(v[5]!), $(v[6]!), $(v[7]!),
         $(v[8]!), $(v[9]!), $(v[10]!), $(v[11]!), $publication,
         originalReportEvidence% $capS at [$x, ($(v[8]!)).val], $opening])) none
      synthesizeSyntheticMVarsNoPostponing
      forallBoundedTelescope (← inferType receiver) (some 2) fun premises result => do
        unless premises.size == 2 && (← isDefEq result originalResult) do
          throwError "the retained host words differ from the original writer's result"
      let original ← instantiateMVars (← mkLambdaFVars (#[f] ++ args) receiver)
      let statement ← inferType original
      let propositions := mkSort .zero
      let identity := mkLambda `p .default propositions (.bvar 0)
      return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[propositions,identity,statement,original]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
/-- Reconstruct the routed host words from the same chosen candidate and its full original
writer. The report publication, capacity and opening all belong to that return. -/
noncomputable def SignedCalendarAt.hostAtHistoryOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    PSigma (fun p : Prop => p) := by
  let actual := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  exact originalScopedHostHistory% actual
    (cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit values h reports)
    (cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values)
    (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit)
    (cal.frozenHostSourceOfSites oper qpos position chart reader chargeFit values h)
    (cal.frozenRouteBlock chart reader chargeFit)
    (cal.frozenReportK oper.grid qpos position chart reader chargeFit values)
    (cal.frozenSiteReportCapacity oper qpos position chart reader chargeFit)


end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedGeometryOnOriginalReports
section
/-! # Sparse report geometry on the original submitted family -/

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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open RoutingISA.FragmentRows RoutingISA.SignedTaskArena
open BorderVNP.Cube.Physical.NativeAssignments

private def originalReportProof {claim : Prop} (proof : claim) : PSigma (fun p : Prop => p) :=
  ⟨claim, proof⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
private noncomputable def geometryOnReportVisits
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma (fun p : Prop => p) :=
  let task := cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let candidates := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let images := cal.registeredReportTaskImageOnOriginalReports oper qpos position chart reader chargeFit values h reports
  originalReportProof <| fun (f : nativeCheckedFieldType% checks) (u : Fin (R₁+1)) =>
    let route := f.2.2.1.val
    let raw := SignedPrep.routeBroadcast task.cube _ route
    let allowed := cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values f.2.1
    let operands := declaredWords task.cube _ (decodedBroadcast task.cube raw.val)
      ⟨route,(decoded_routeBroadcast task.cube _ route).symm⟩
    let result := candidates f
    issuedOnAttainedOwner% (result.1.choose_spec.choose_spec.some) (result.2) u
      (images f.1 f.2.1 f.2.2.2.1 raw (allowed route) operands u)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
/-- The submitted family fixes the grouped rows, geometry, task addresses and control
words read by every receiving team at its original report return. -/
theorem SignedCalendarAt.fundedGeometryOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (geometryOnReportVisits cal oper qpos position chart reader chargeFit values h reports).1 :=
  (geometryOnReportVisits cal oper qpos position chart reader chargeFit values h reports).2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
private noncomputable def openingOnReportVisits
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma (fun p : Prop => p) :=
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let candidates := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit values h reports
  originalReportProof <| fun (f : nativeCheckedFieldType% checks) (u : Fin (R₁+1)) =>
    let result := candidates f
    openedOnAttainedOwner% (result.1.choose_spec.choose_spec.some) (result.2) u

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
/-- Each receiving team's original lookup supplies the track bounds, frame, header
and memory placement used by its subsequent signed report opener. -/
theorem SignedCalendarAt.fundedOpensOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (openingOnReportVisits cal oper qpos position chart reader chargeFit values h reports).1 :=
  (openingOnReportVisits cal oper qpos position chart reader chargeFit values h reports).2

end Diagonal

end BorderVNP
end Computability
end OAI
end
