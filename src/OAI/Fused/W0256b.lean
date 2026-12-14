-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0250
import OAI.Fused.W0234
import OAI.Fused.W0163
import OAI.Fused.W0165
import OAI.Fused.W0209
import OAI.Fused.W0249a
import OAI.Fused.W0242
import OAI.Fused.W0227
import OAI.Fused.W0220
import OAI.Fused.W0203
import OAI.Fused.W0231p2

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldCanonicalEntry
section
/-! # The registered host directory on an original issued field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction RoutingISA RoutingISA.Evaluator SignedPrep
open private serviceAt from OAI.Fused.W0250

private def parameter (xs : Array Expr) (name : Name) : MetaM Expr := do
  let some x ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == name)
    | throwError "missing original calendar argument {name}"
  return x

private def argument (application : Expr) (name : Name) : MetaM Expr := do
  let mut signature := (← getConstInfo application.getAppFn.constName!).type
  for value in application.getAppArgs do
    let .forallE binder _ body _ := signature | throwError "unexpected calendar argument"
    if binder == name then return value
    signature := body
  throwError "missing {name} on the original returned field"

private def readerOnHistory (inputs : Array Expr) (history : Expr) : MetaM Expr := do
  let operation := ``SignedCalendarAt.frozenHostProgramEntry
  let info ← getConstInfo operation
  let oper ← parameter inputs `oper
  let mut signature := info.type
  let mut args := #[]
  while signature.isForall do
    let key := signature.bindingName!
    let value ← if key == `grid || key == `routing then mkProjection oper key
      else if key == `hist then pure history
      else if signature.bindingInfo!.isInstImplicit then synthInstance (signature.bindingDomain!.instantiateRev args)
      else parameter inputs key
    args := args.push value
    if key == `hist then return mkAppN (mkConst operation (info.levelParams.map fun _ => Level.zero)) args
    signature := signature.bindingBody!
  throwError "expected the issuing reader at the original history"

set_option maxRecDepth 22000 in
set_option maxHeartbeats 22000000 in
private def entryOnSelectedGeometry : TermElabM Expr := do
  let geometry ← mkConstWithLevelParams ``SignedCalendarAt.registeredPhysicalOnOriginalSelection
  forallTelescopeReducing (← inferType geometry) fun inputs _ => do
    let field := inputs[inputs.size-3]!
    let selection := inputs[inputs.size-2]!
    let team := inputs.back!
    let valid ← parameter inputs `valid
    let owner := mkApp (← serviceAt valid ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) field
    let some received ← whnfUntil (← inferType owner) ``PreparationFrame.ReturnedOwnershipAt |
      throwError "expected the field's original returned ownership"
    let exterior ← argument received `origin
    let some visits ← whnfUntil (← argument received `run) ``PinStart.ownedVisits |
      throwError "expected the original team's preparations"
    let starts ← argument visits `S
    let bank ← exprToSyntax (← mkProjection (mkApp starts team) `pub)
    let chosen ← exprToSyntax selection
    let sites ← elabTerm (← `((originalLookupSites% $chosen))) none
    let site := mkAppN sites #[exterior,team]
    let epoch ← exprToSyntax (← mkProjection site `epoch)
    let published ← exprToSyntax (← mkProjection site `published)
    let memory ← exprToSyntax (← mkProjection site `epochMemory)
    let physical := mkProj ``And 0 (mkAppN geometry inputs)
    let stored := mkProj ``And 1 physical
    let packet ← exprToSyntax (mkProj ``And 0 stored)
    let pin ← exprToSyntax (mkProj ``And 1 stored)
    let hist := mkProj ``Sigma 0 (mkProj ``Sigma 1 field)
    let reader ← exprToSyntax (← readerOnHistory inputs hist)
    let entry ← elabTerm (← `(issuedHostProgramOn% $reader $bank $pin $epoch $published $memory $packet)) none
    mkLambdaFVars inputs entry

local elab "originalFieldCanonicalEntry%" : term => entryOnSelectedGeometry

set_option maxRecDepth 22000 in
set_option maxHeartbeats 22000000 in
set_option cleanup.letToHave false in
private noncomputable def originalHostDirectory : PSigma fun statement : Prop => statement :=
  ⟨_, originalFieldCanonicalEntry%⟩

/-- On every original field, the selected team's native epochs publish the canonical
directory. Its slotted writer and its report-word conversion use that same middle
memory and the public operand of the originally prepared team. -/
theorem SignedCalendarAt.canonicalEntryOnOriginalSelection : originalHostDirectory.1 :=
  originalHostDirectory.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCanonicalEntryOnOriginalReports
section
/-! # The original canonical directory from the returned report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

private def entriesOnOriginalReports : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    let entries ← SignedCalendarAt.certifyOnCheckedCalendar
      ``SignedCalendarAt.canonicalEntryOnOriginalSelection inputs calibrated
    let readback := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    withLocalDeclD `f (← SignedCalendarAt.nextIssuedInput entries) fun f => do
      let site ← SignedCalendarAt.selectIssuedSite readback entries f
      mkLambdaFVars #[f] (mkApp2 entries f site)

local elab "entriesOnOriginalReports%" : term => entriesOnOriginalReports

private noncomputable def originalEntries : PSigma fun claim : Prop => claim :=
  ⟨_, entriesOnOriginalReports%⟩

/-- For every field and team of the original returned report family, the selected site's
native program publishes the canonical directory. Its slotted writer and report conversion
use the same middle memory and the public bank of the issuing processor. -/
theorem SignedCalendarAt.canonicalEntryOnOriginalReports : originalEntries.1 := originalEntries.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportEmissionDomain
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original compact sparse fields of the attained funded calendar report -/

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

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open RoutingISA.FragmentRows DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator
open _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Tally TeamContraction.JointHeader

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 18000 in
set_option cleanup.letToHave false in
/-- The funded cell ordinals and their original values on the reports of the registered reader. -/
noncomputable def SignedCalendarAt.OriginalReportEmissionRows
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : Prop :=
    cal.AllOriginalEmissionOrdinals oper.grid qpos position chart reader chargeFit values h frameEntries(values)
      (cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportFundingAtMarker
section
/-! # The physically funded reader on the reported field's original geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
set_option cleanup.letToHave false

/-- Select the certificate in the actual calibrated fuel argument, retaining
the checked route supplied by the original raw report family. -/
private def fundedAtOriginalChecks (inputs calibrated : Array Expr) : MetaM Expr := do
  let some oper ← inputs.findM? (fun x => return (← x.fvarId!.getUserName) == `oper)
    | throwError "missing the calibrated original execution"
  let .defnInfo body ← getConstInfo ``SignedCalendarAt.FundedEmissionReadback |
    throwError "expected the original funded readback type"
  let atFuel ← forallBoundedTelescope body.value (some (calibrated.size+1)) fun params _ => do
    let some i ← params.findIdxM? (fun x => return (← x.fvarId!.getUserName) == `funding)
      | throwError "missing the calendar's original funding field"
    return i
  let fuel ← mkProjection oper `funding
  return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedReturnedOrdinalReadout)
    (calibrated.extract 0 atFuel ++ #[fuel] ++ calibrated.extract atFuel calibrated.size)

private def originalReportRecord (reached : Expr) : MetaM Expr := do
  let mut witness := mkProj ``And 0 reached
  for _ in [0:2] do
    let some ex ← whnfUntil (← inferType witness) ``Exists | throwError "missing the issued bank and data word"
    witness := mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push witness)
  let some ne ← whnfUntil (← inferType witness) ``Nonempty | throwError "missing the actual returned candidate"
  return mkAppN (mkConst ``Classical.choice ne.getAppFn.constLevels!) (ne.getAppArgs.push witness)

private def fundingAtSourceMarker : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    let checks := calibrated.back!
    let found := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) inputs
    let readback := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    let selection ← SignedCalendarAt.certifyOnCheckedCalendar ``SignedCalendarAt.canonicalEntryOnOriginalSelection inputs calibrated
    let writer ← nativeWriterOnCheckedRoutes checks
    let paid ← fundedAtOriginalChecks inputs calibrated
    let outcome := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OriginalReportEmissionRows) inputs
    forallBoundedTelescope outcome (some 5) fun issued _ => do
      let #[f, u, fit, cells, e] := issued | throwError "expected the original funded field, team, and emission"
      let attained := mkApp found f
      let record ← originalReportRecord attained
      let visit := mkProj ``And 1 attained
      let selected ← SignedCalendarAt.selectIssuedSite readback selection f
      let words := mkProj ``And 1 (mkProj ``And 1 (mkApp writer f))
      withLetDecl `actualOriginalReturn (← inferType record) record fun actual => do
        let value ← withLetDecl `originalFunding (← inferType paid) paid fun funded => do
          let result ← TermElabM.run' do
            let C ← exprToSyntax actual
            let atVisit ← exprToSyntax visit
            let team ← exprToSyntax u
            let receipt ← withoutErrToSorry <| elabTerm (← `(preparedOnAttainedOwner% $C $atVisit $team)) none
            synthesizeSyntheticMVarsNoPostponing
            let (seed, allocation) ← attainedOriginalReportOperands (← instantiateMVars receipt)
            let some allocated ← whnfUntil (← inferType allocation) ``ReportAllocation |
              throwError "expected the actual report bank"
            let some recType ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
              throwError "expected the registered returned candidate"
            let recInfo ← getConstInfo recType.getAppFn.constName!
            let sites ← forallBoundedTelescope recInfo.type (some recType.getAppNumArgs) fun bs _ => do
              let some i ← bs.findIdxM? (fun b => return (← b.fvarId!.getUserName) == `site)
                | throwError "missing its original site family"
              return recType.getAppArgs[i]!
            let ram ← mkAppM ``readings #[← mkProjection (mkApp sites u) `geometry]
            let atMarker := mkAppN funded #[f, u, allocated.getAppArgs[2]!, ram]
            let next ← whnf (← inferType atMarker)
            unless next.isForall && next.bindingName! == `marked do throwError "lost the original marker operand"
            withLocalDeclD `reportedMarker next.bindingDomain! fun marked => do
              let observed ← physicalReadOnOriginalReport funded f u actual visit selected words seed allocation marked fit cells e
              mkLambdaFVars #[marked] observed
          mkLambdaFVars #[funded] result (generalizeNondepLet := false)
        let original ← mkLambdaFVars #[actual] value (generalizeNondepLet := false)
        mkLambdaFVars issued original (generalizeNondepLet := false)

open Lean Elab Command in
run_cmd liftTermElabM do
  let source ← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports
  let value := ShareCommon.shareCommon (← instantiateMVars (← fundingAtSourceMarker))
  if value.hasMVar || value.hasFVar || value.hasSorry then
    throwError "the funded read has an unresolved original field or emission"
  let target := ShareCommon.shareCommon (← instantiateMVars (← inferType value))
  unless ← isProp target do throwError "expected the funded read at the original geometry marker"
  let statement := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalMarkerFundingStatement
  let result := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedReadAtOriginalReportMarker
  let levels := source.levelParams
  addDecl (.defnDecl {
    name := statement
    levelParams := levels
    type := .sort .zero
    value := target
    hints := .abbrev
    safety := .safe
  })
  addDocStringCore statement "The native funded read of every emitted field, indexed by its returned geometry marker."
  addDecl (.thmDecl {
    name := result
    levelParams := levels
    type := Lean.mkConst statement (levels.map mkLevelParam)
    value := value
  })
  addDocStringCore result "The funded read at the original returned marker, with its native cell bank and observed cell owners."
  let some (.thmInfo _) := (← getEnv).toKernelEnv.find? result |
    throwError "missing the original funded read in the checked environment"

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalRequestFamily
section
/-! # The paid requests of the original reported route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Use the route returned by this lookup and the price of this execution to
read the precise family of field and team requests from the clock theorem. -/
private def requestsFromReportedRoute : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs native => do
    let some slot ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "expected the operative signed execution"
    let rate ← mkProjection inputs[slot]! `post
    let original := native.pop ++ #[rate, native.back!]
    let clock := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.allIssuedPostsOfRequests) original
    let .forallE _ paid _ _ ← whnf (← inferType clock)
      | throwError "expected the paid requests for the returned route"
    return paid

local elab "paidOriginalReportRequests%" : term => requestsFromReportedRoute

/-- Every actual issued field and team pays its source request on the calendar
obtained from these earlier lookup reports. -/
noncomputable abbrev SignedCalendarAt.PaidRequestsOnOriginalReports := paidOriginalReportRequests%

end Diagonal

end BorderVNP
end Computability
end OAI
end
