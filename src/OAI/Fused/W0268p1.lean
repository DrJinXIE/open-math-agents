-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0189
import OAI.Fused.W0268p0
import OAI.Fused.W0203
import OAI.Fused.W0225
import OAI.Fused.W0210
import OAI.Fused.W0074
import OAI.Computability.BorderVNP.DiagonalCalendarRegistrationsFromReportedRosters
import OAI.Fused.W0249a
import OAI.Computability.BorderVNP.DiagonalCalendarSuppliedOnOriginalReports

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSiteOnStoredOriginalReports
section
/-! # The entire original reported call, with its original issued and saved facts -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

variable [Fact (8 ≤ header)]

private abbrev inputOf {α : Sort*} {β : α → Sort*} (_ : (x : α) → β x) := α

local notation3 (prettyPrint := false) "sourceOnReports" =>
  cal.fundedGeometryOnOriginalReports oper qpos position chart reader chargeFit

open Lean Meta Elab Term in
local elab "packetAtStoredSite%" issuer:ident placement:ident field:ident team:ident original:term:max : term => do
  let ii ← elabTerm issuer none
  let place ← elabTerm placement none
  let f ← elabTerm field none
  let u ← elabTerm team none
  let chosen ← elabTerm original none
  let hist := mkProj ``Sigma 0 (mkProj ``Sigma 1 f)
  SignedCalendarAt.originalStoredPacketValue ii (mkApp place hist) f u chosen

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
set_option cleanup.letToHave false in
/-- Each stored report itself supplies the sparse native call, the original owner
and logical reads, and the saved placement used by the calibrated acquisition. -/
noncomputable def SignedCalendarAt.siteDataOnStoredReportsAtOriginalInputs
    (values : inputOf (sourceOnReports)) (h : inputOf ((sourceOnReports) values))
    (reports : inputOf ((sourceOnReports) values h))
    (stored : cal.StoredReportsAtOriginalInputs oper qpos position chart reader chargeFit values h reports) :
    inputOf (cal.suppliedOnOriginalReports oper qpos position chart reader chargeFit values h reports) :=
  let issuer := cal.suppliedOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let placement := cal.frozenOriginalPlacement_iff oper.grid qpos position chart reader chargeFit values
  fun f u => packetAtStoredSite% issuer placement f u (stored f u)

end Diagonal

namespace Diagonal.SignedCalendarAt
open Lean Meta Elab Term

private def receivedStoredNative : MetaM Expr := do
  let data ← mkConstWithLevelParams ``siteDataOnStoredReportsAtOriginalInputs
  let mut ty ← inferType data
  let mut scope := 0
  while ty.isForall do
    scope := scope+1
    if ty.bindingName!.eraseMacroScopes == `stored then break
    ty := ty.bindingBody!
  forallBoundedTelescope (← inferType data) (some scope) fun inputs remaining => do
    unless !inputs.isEmpty && (← inputs.back!.fvarId!.getUserName).eraseMacroScopes == `stored do
      throwError "expected the calibrated inputs and their stored report family"
    forallBoundedTelescope remaining (some 2) fun sites _ => do
      let current := mkAppN inputs.back! sites
      let original ← storedReportAtOriginalSite current
      let launch ← mkProjection (mkProj ``Subtype 0 original) `launch
      let native ← mkProjection launch `native
      let packet := mkAppN data (inputs ++ sites)
      let eq ← mkEq (mkProj ``Sigma 0 packet) native
      let proof := mkApp2 (mkConst ``id [.zero]) eq (← mkEqRefl native)
      mkLambdaFVars (inputs ++ sites) proof

set_option maxRecDepth 26000
set_option maxHeartbeats 18000000

local elab "nativeOfTheSuppliedStoredReport%" : term => do inferType (← receivedStoredNative)

/-- Equality to the native launch in the same stored physical report
for each choice of the original field tuple and team. -/
abbrev NativeAtTheOriginalStoredInputs : Prop := nativeOfTheSuppliedStoredReport%

/-- The physical packet retains the native call actually issued in its source report. -/
theorem siteDataOnStoredReportsAtOriginalInputs_native : NativeAtTheOriginalStoredInputs := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← receivedStoredNative)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRosterFromOriginalStoredReports
section
/-! # The registration roster of a stored original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.FragmentRows TeamContraction.ProcessorSlots

set_option maxRecDepth 28000
set_option maxHeartbeats 24000000

private def argumentNamed (value : Expr) (name : Name) : MetaM Expr := do
  let mut sig := (← getConstInfo value.getAppFn.constName!).type
  for arg in value.getAppArgs do
    let .forallE n _ tail _ := sig | throwError "unexpected geometry at {name}"
    if n == name then return arg
    sig := tail
  throwError "missing physical {name}"

/-- The sparse supplier records the original encoded pin in the positive
exterior that indexes its rows. -/
private def pinOfSuppliedSource (sparse : Expr) : MetaM Expr := do
  let sourceType ← inferType sparse
  let .forallE _ exterior _ _ ← whnf sourceType | throwError "expected the sparse exterior"
  let some domain ← whnfUntil exterior ``Subtype | throwError "expected the supported exterior coordinates"
  lambdaTelescope domain.getAppArgs.back! fun _ pred => do
    let some supported ← whnfUntil pred ``And | throwError "expected support of the positive exterior"
    let some positive ← whnfUntil supported.getAppArgs[0]! ``PositiveExterior |
      throwError "expected the positive original exterior"
    argumentNamed positive `pin

/-- Specialize the native continuation to the same recorded pin and sparse packet source. -/
private def nativeNextAtCheckedReports (calibrated : Array Expr) (sparse : Expr) : MetaM Expr := do
  let native ← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeNext
  let count := (← getConstInfo ``SignedCalendarAt.frozenNativeNext).type.getForallArity
  let nativeAt := mkApp (mkAppN native (calibrated.extract 0 count)) (← pinOfSuppliedSource sparse)
  forallBoundedTelescope (← inferType nativeAt) (some 1) (whnfType:=true) fun measured _ => do
    mkLambdaFVars measured (mkApp (mkAppN nativeAt measured) sparse)

/-- At every checked operative calendar, calibrate the proper issued-report
reader on its own site packets and measured continuation. The field tuple,
team, display parameters and physical report remain arguments of the reader. -/
private def properMeasuredReportReader : MetaM Expr := do
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports
    fun operative calibrated => do
      let issuer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.suppliedOnOriginalReports) operative
      let observe := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.rosterOnIssuedReport) calibrated
      forallBoundedTelescope (← inferType issuer) (some 1) (whnfType:=true) fun packets _ => do
        let sparse := mkProj ``Prod 1 (mkAppN issuer packets)
        let native ← nativeNextAtCheckedReports calibrated sparse
        lambdaTelescope native fun measured next => do
          let onField := mkApp observe next
          forallBoundedTelescope (← inferType onField) (some 2) (whnfType:=true) fun fieldTeam _ => do
            let onReport := mkAppN onField fieldTeam
            forallTelescope (← inferType onReport) fun receipt _ => do
              mkLambdaFVars (packets ++ measured ++ fieldTeam ++ receipt) (mkAppN onReport receipt)

/-- Open exactly the five coordinates of the funded reporter's own field. The
last coordinate is the dependent report proposal, kept entire. -/
private partial def overOriginalField (domain : Expr) (names : List Name) (build : Expr → MetaM Expr) : MetaM Expr := do
  match names with
  | [] => throwError "empty original calendar field"
  | [n] => withLocalDeclD n domain fun q => do mkLambdaFVars #[q] (← build q)
  | name :: rest =>
    let d ← whnfHeadPred domain fun e => pure (!e.getAppFn.constName?.any (#[``Sigma,``PSigma,``Prod,``PProd].contains ·))
    let #[a,b] := d.getAppArgs | throwError "expected the original field pair, found {d.getAppFn.constName?}"
    let ctor ← match d.getAppFn.constName? with
      | some ``Sigma => pure ``Sigma.mk
      | some ``PSigma => pure ``PSigma.mk
      | some ``Prod => pure ``Prod.mk
      | some ``PProd => pure ``PProd.mk
      | _ => throwError "unexpected pair constructor at original field {name}"
    withLocalDeclD name a fun x => do
      let deeper := if ctor == ``Prod.mk || ctor == ``PProd.mk then b else b.beta #[x]
      let inside ← overOriginalField deeper rest fun tail =>
        build (mkApp4 (mkConst ctor d.getAppFn.constLevels!) a b x tail)
      mkLambdaFVars #[x] inside

/-- Recover the original route inputs from the calendar that supplies the stored
sites, retaining exactly the instances used by the route checker. -/
private def routeArguments (inputs : Array Expr) : MetaM (Array Expr) := do
  let mut sig := (← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports).type
  let mut available := inputs
  let mut checked := #[]
  for _ in [:inputs.size] do
    let .forallE name wanted tail kind ← whnf sig | throwError "missing original report inputs"
    let some index ← available.findIdxM? (fun x => do
      if kind.isInstImplicit then
        let actual ← inferType x
        return actual == wanted || (← withReducible <| isDefEq actual wanted)
      return (← x.fvarId!.getUserName).eraseMacroScopes == name.eraseMacroScopes)
      | throwError "missing original route parameter {name}"
    let argument := available[index]!
    checked := checked.push argument
    if name.eraseMacroScopes == `reports then return checked
    sig := tail.instantiate1 argument
    available := available.eraseIdx! index
  throwError "missing the original report family"

private def throughStored (type : Expr) : MetaM Nat := do
  let mut sig := type
  let mut count := 0
  while sig.isForall do
    count := count + 1
    if sig.bindingName!.eraseMacroScopes == `stored then return count
    sig := sig.bindingBody!
  throwError "missing the family of stored original reports"

/-- Instantiate the directory and label parameters from the retained emission. -/
private def rosterOfStoredSite (read site : Expr) : MetaM Expr := do
  let original ← SignedCalendarAt.storedReportAtOriginalSite site
  let report := mkProj ``Subtype 0 original
  let some issued ← whnfUntil (← inferType report) ``EmittedReport |
    throwError "expected the stored emitted report"
  let mut signature := (← getConstInfo ``EmittedReport).type
  let mut labels := false
  let mut parameters := #[]
  for argument in issued.getAppArgs do
    let .forallE name _ tail _ := signature | throwError "unexpected emitted-report signature"
    if name == `E then labels := true
    if name == `dir || labels then parameters := parameters.push argument
    signature := tail
  let result := mkAppN read (parameters.push report)
  let prop ← inferType result
  return mkApp2 (mkConst ``PLift.up [← getLevel prop]) prop result

/-- Use the same stored site for both the supplied packets and the supported report. -/
private def registrationRoster (sites : Expr) : MetaM Expr := do
  let reader ← properMeasuredReportReader
  let args ← inferType sites
  forallBoundedTelescope args (some (← throughStored args)) (whnfType := true) fun all _ => do
    let stored := all.back!
    let packets := mkAppN sites all
    let atCut := (mkApp (mkAppN reader (← routeArguments all.pop)) packets).headBeta
    forallBoundedTelescope (← inferType atCut) (some 1) (whnfType := true) fun measured _ => do
      let atField := mkAppN atCut measured
      let .forallE _ fieldType _ _ ← whnf (← inferType atField) | throwError "missing the original field"
      let final ← overOriginalField fieldType [`raw,`hist,`route,`subtotal,`proposed] fun f => do
        let atTeam := mkApp atField f
        forallBoundedTelescope (← inferType atTeam) (some 1) (whnfType := true) fun team _ => do
          let site := mkApp2 stored f team[0]!
          mkLambdaFVars team (← rosterOfStoredSite (mkAppN atTeam team) site)
      mkLambdaFVars (all ++ measured) final

local elab "storedRegistrationRoster%" : term => do
  let sites ← mkConstWithLevelParams ``SignedCalendarAt.siteDataOnStoredReportsAtOriginalInputs
  let value ← registrationRoster sites
  let type ← inferType value
  let level ← getLevel type
  let domain := mkSort level
  let family := mkLambda `T .default domain (.bvar 0)
  return mkApp4 (mkConst ``PSigma.mk [level.succ, level]) domain family type value

private noncomputable def originalStoredRoster : (R : Sort _) ×' R := storedRegistrationRoster%

/-- At every original field and team, the report retained by the stored family
supplies the supported roster for the continuation measured on its own native sites. -/
noncomputable def SignedCalendarAt.rosterForRegistrationOnOriginalStoredReports :
    originalStoredRoster.1 := originalStoredRoster.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRunsOnOriginalStoredReports
section
/-! # Signed finishes from a single stored family of calendar reports -/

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

local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁)
  reader.rankFits reader.boxFits).encode h

set_option maxRecDepth 14000 in
set_option maxHeartbeats 11000000 in
set_option cleanup.letToHave false in
private noncomputable def completionsOnStoredReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (stored : cal.StoredReportsAtOriginalInputs oper qpos position chart reader chargeFit values h reports) : Prop :=
  let entries := cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit values
  let valid := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let register := originalCalibratedOperation% entries through values using
    SignedCalendarAt.frozenRegistrationAtNativeNext at [h,entries,valid]
  let packets := cal.siteDataOnStoredReportsAtOriginalInputs oper qpos position chart reader chargeFit
    values h reports stored
  let source := (cal.suppliedOnOriginalReports oper qpos position chart reader chargeFit values h reports packets).2
  ∀ measured,
    let next := cal.frozenNativeNext oper.grid qpos position chart reader chargeFit (fullPin h) measured source
    ∀ raw hist v, (register next raw hist v).runs

open Lean Meta Elab Term
open TeamContraction.ProcessorSlots.BootedPinStart

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option cleanup.letToHave false

/-- Complete the stored-report predicate using the registration and funded roster at its own native route. -/
private def storedOriginalRunBody (expected : Expr) : MetaM Expr := do
  let expected := (← instantiateMVars expected).consumeMData
  let inputs := expected.getAppArgs
  unless expected.isAppOf ``completionsOnStoredReports && inputs.size == 53 do
    throwError "expected the original stored-report predicate"
  let registrations ← mkConstWithLevelParams ``SignedCalendarAt.originalRegistrationsFromReportedRosters
  let roster ← mkConstWithLevelParams ``SignedCalendarAt.rosterForRegistrationOnOriginalStoredReports
  forallBoundedTelescope expected (some 4) (whnfType := true) fun front requested => do
    let #[clockArg, rawArg, historyArg, routeArg] := front | throwError "expected the four original run inputs"
    let rule ← match requested.consumeMData with
      | .proj name 1 rule =>
        if name == ``OriginalReportRule then pure rule else throwError "expected the original rule"
      | runs =>
        if runs.isAppOfArity ``OriginalReportRule.runs 1 then pure runs.appArg!
        else throwError "expected the original rule's runs"
    let some register ← whnfUntil rule ``SignedCalendarAt.frozenRegistrationAtNativeNext
      | throwError "expected the original registration at the native continuation"
    let «fields» := register.getAppArgs
    let some next ← whnfUntil «fields»[«fields».size - 4]! ``SignedCalendarAt.frozenNativeNext
      | throwError "expected the selected native continuation"
    let attach := mkAppN registrations (inputs.pop ++ #[next.getAppArgs.back!, clockArg, rawArg, historyArg, routeArg])
    let .forallE _ rosterType _ _ ← whnf (← inferType attach) | throwError "expected the funded roster"
    let funded ← forallBoundedTelescope rosterType (some 3) (whnfType := true) fun teamArgs _ => do
      let #[reportArg, subtotalArg, teamArg] := teamArgs | throwError "expected a report, subtotal and team"
      let atRoute := mkProj ``Prod 0 routeArg
      let paid := mkAppN roster (inputs ++ #[clockArg, rawArg, historyArg, atRoute, subtotalArg, reportArg, teamArg])
      mkLambdaFVars teamArgs (mkProj ``PLift 0 paid) (generalizeNondepLet := false)
    let run := mkApp (mkProj ``OriginalReportRule 2 rule) (mkApp attach funded)
    mkLambdaFVars front run (generalizeNondepLet := false)

private def allStoredReportRuns : TermElabM Expr := do
  let predicate ← mkConstWithLevelParams ``completionsOnStoredReports
  forallTelescopeReducing (← inferType predicate) fun args _ => do
    let expected := mkAppN predicate args
    let proof ← storedOriginalRunBody expected
    mkLambdaFVars args (← mkExpectedTypeHint proof expected) (generalizeNondepLet := false)

local elab "allStoredReportRuns%" : term => allStoredReportRuns

private noncomputable def completedStoredRuns : PSigma fun statement : Prop => statement :=
  ⟨_, allStoredReportRuns%⟩

/-- For every proposed report and subtotal, each team finishes on the recovered native prefix.
The packet and its funded roster come from the same returned report at that team. -/
theorem SignedCalendarAt.runsOnOriginalStoredReports : completedStoredRuns.1 :=
  completedStoredRuns.2

end Diagonal

end BorderVNP
end Computability
end OAI
end
