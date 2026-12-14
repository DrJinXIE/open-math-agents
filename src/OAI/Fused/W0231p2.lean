-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalCalendarIssuedPost
import OAI.Fused.W0211
import OAI.Fused.W0231p0
import OAI.Fused.W0187
import OAI.Fused.W0226
import OAI.Fused.W0128
import OAI.Fused.W0228

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRoutedPostClock
section
/-! # Clock readback on the issued calendar fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

private def rosterField (application : Expr) (field : Name) : MetaM Expr := do
  let some family := application.getAppFn.constName? | throwError "expected the route's named type"
  let mut type := (← getConstInfo family).type
  for value in application.getAppArgs do
    if type.bindingName! == field then return value
    type := type.bindingBody!.instantiate1 value
  throwError "missing route field {field}"

/-- Apply the physical native writer to its own roster in the installed calendar.
The three arguments of its payload are the real positive exterior, joint prefix,
and team number. The writer takes their actual observed header. -/
private def clockAtOriginalRoute : MetaM Expr := do
  let .defnInfo issuing ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected calendar's issuing routes"
  forallTelescope issuing.value fun parameters result => do
    let some roster ← whnfUntil result ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the original native roster"
    let some i ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "expected the source tables"
    let static := parameters.extract 0 i
    let original := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let writer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPostWriterClockAt) static
    let rateType ← whnf (← inferType writer)
    unless rateType.isForall && rateType.bindingName! == `rate do
      throwError "expected the physical post rate after the fixed site arguments"
    withLocalDeclD `rate rateType.bindingDomain! fun rate => do
      let pin ← rosterField roster `pin
      let supplied := mkApp2 writer rate pin
      let selected := parameters.pop ++ #[rate,parameters.back!]
      let issued := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedWriterRequest) selected
      let some originalWriter ← withTransparency .all <|
          whnfUntil issued ``BootedPinStart.PreparedHistoryDecoder.collectOnRoutes
        | throwError "expected the writer supplied on the exact original field"
      let physicalSource := originalWriter.getAppArgs.back!
      forallBoundedTelescope (← inferType supplied) (some 5) (whnfType:=true) fun domain request => do
        unless domain.size=5 do throwError "expected exterior, prefix, team, header and its physical reading"
        let .forallE _ received measured _ ← whnf request
          | throwError "expected the deployed charge to imply the native scalar bound"
        unless !measured.hasLooseBVar 0 do throwError "the native clock must be independent of the charge proof"
        let some charge ← whnfUntil received ``RoutingISA.FragmentRows.WriterPostRequest.Charge
          | throwError "expected the physical writer charge"
        let actual := mkAppN physicalSource domain
        let source ← mkLambdaFVars domain
          (mkAppN charge.getAppFn (charge.getAppArgs.pop.push actual))
        let target ← mkLambdaFVars domain (measured.instantiate1 (mkConst ``True.intro))
        let transport ← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.headerAssertionsMap
        let term := mkAppN transport (roster.getAppArgs ++ #[original,source,target,supplied])
        -- The public entry point takes the post rate just before the registered candidate family.
        mkLambdaFVars selected term

local elab "originalPostClock%" : term => do inferType (← clockAtOriginalRoute)

/-- The implication between the calibrated writer charge and the literal native
clock at each original issued exterior and team. -/
abbrev SignedCalendarAt.RoutedPostClock : Prop := originalPostClock%

/-- Reading the charged request at every original supported field gives the
explicit native post clock on the same calibrated tuple. -/
theorem SignedCalendarAt.issuedClockOfPostRequests : SignedCalendarAt.RoutedPostClock := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← clockAtOriginalRoute)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRoutedNominalPost
section
/-! # The full original issued post family at the calibrated phase clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots RoutingISA.Evaluator.ScheduleClock

private def operandsOf (body : Expr) : MetaM (Array (Name × Expr)) := do
  let some name := body.getAppFn.constName? | throwError "expected a physical post at the calibrated field"
  let mut signature := (← getConstInfo name).type
  let mut values := #[]
  for x in body.getAppArgs do
    values := values.push (signature.bindingName!,x)
    signature := signature.bindingBody!
  return values

private def postOperand (values : Array (Name × Expr)) (n : Name) : MetaM Expr := do
  let some (_,x) := values.find? (fun p => p.1==n) | throwError "missing native post operand {n}"
  return x

/-- Return the original phase record of the measured argument/call budget. -/
private def originalCharges (budget : Expr) : MetaM Expr := do
  unless budget.isAppOfArity ``PhaseCharges.argumentsCalls 1 do
    throwError "expected the argument/call field of the calibrated phase clock"
  return budget.appArg!

/-- Use the physical clock read from the actual calibrated writer to specialize
the generic all-fields post theorem. It takes the identical phases, model,
startup, dimensions and reader clocks that appear in the literal post. -/
private def nominalPostMap : MetaM Expr := do
  let .defnInfo issuing ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the native issuing routes"
  let .defnInfo check ← getConstInfo ``SignedCalendarAt.RoutedPostClock
    | throwError "expected the calibrated scalar clock map"
  forallBoundedTelescope check.value (some (issuing.value.getForallArity+1)) fun params implication => do
    let inputs := (params.extract 0 (params.size-2)).push params.back!
    let native ← instantiateForall issuing.value inputs
    let some roster ← whnfUntil native ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the original native source roster"
    let routed := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) inputs
    let mapper := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedClockOfPostRequests) params
    let .forallE _ charged observed _ ← whnf implication | throwError "expected the native scalar implication"
    unless !observed.hasLooseBVar 0 do throwError "post data cannot depend on its evidence"
    let some outcome ← whnfUntil (observed.instantiate1 (mkConst ``True.intro))
        ``BootedPinStart.PreparedHistoryDecoder.HeaderAssertions
      | throwError "expected the assertion on the original native header"
    let predicate := outcome.getAppArgs.back!
    let typed ← forallBoundedTelescope (← inferType predicate) (some 5) fun fields _ => do
      let some exec ← whnfUntil (mkAppN predicate fields) ``RoutingISA.Evaluator.PinStart.ChargedPost
        | throwError "expected the scalar clock of the native writer"
      let values ← operandsOf exec
      let task ← postOperand values `task
      let startup ← postOperand values `A
      let cost ← originalCharges (← postOperand values `budget)
      let scalars ← #[`entryWords,`indexBits,`dim,`subt,`P,`L,`F,`H].mapM (postOperand values)
      return mkAppN (← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.allPostsOfHeaderAssertions)
        (roster.getAppArgs ++ #[routed,task,startup,cost] ++ scalars)
    withLocalDeclD `post charged fun h =>
      mkLambdaFVars (params.push h) (mkApp typed (mkApp mapper h))

local elab "nativePostClockFamily%" : term => do inferType (← nominalPostMap)

/-- The original writer charges imply the full native post family on this same calibrated roster. -/
abbrev SignedCalendarAt.NominalIssuedPostMap : Prop := nativePostClockFamily%

/-- Every native phase and the whole-field post receipt use the one recovered
writer source and the previously calibrated phase record. -/
theorem SignedCalendarAt.allIssuedPostsOfRequests : SignedCalendarAt.NominalIssuedPostMap := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← nominalPostMap)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarWriterPostBareClock
section
/-! # The original bare visits on a measured writer's post family -/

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

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α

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
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local notation "params₁" => pairedTableParameters (l+1) (size₁)
local notation "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local notation "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local notation "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local notation3 (prettyPrint := false) "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local notation "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local notation "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local notation "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local notation "readerInputs" => Fintype.card (Board.Physical params₁ (budget₁+6) w₁ identifiers)
local notation "selectedCost" => uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁

attribute [local irreducible] BootedPinStart.AllBootChargedVisits BootedPinStart.AllIssuedPost
  BootedPinStart.routedBareTuple PinStart.ChargedPost PinStart.ChargedVisit SignedCalendarAt.frozenRoutedInputs
  SignedCalendarAt.FrozenBareVisitCharges

private def onWriterPost {V I : Type} {Entries : V → Type}
    {Checks : (v : V) → I → Entries v → Type}
    {Request Nominal : (v : V) → (i : I) → (e : Entries v) → Checks v i e → Prop}
    (_ : ∀ v i e c, Request v i e c → Nominal v i e c) (atPin : I → Prop) : Prop :=
  ∀ v i e c, Nominal v i e c → atPin i

set_option cleanup.letToHave false in
set_option maxHeartbeats 6500000 in
/-- Bare charges from the very nominal post family returned by the physical
writer's request, with its exact routed fields, task, and calibrated clock. -/
noncomputable def SignedCalendarAt.WriterPostToBareRequest
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) : Prop :=
  onWriterPost
    (fun values h entries valid =>
      cal.allIssuedPostsOfRequests grid qpos position chart reader chargeFit values h entries oper.post valid)
    (fun h => cal.FrozenBareVisitCharges grid qpos position chart reader chargeFit (fullPin h))

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
/-- Transfer the actual writer's post and the original public charge together
to every positive bare tuple of the frozen reader. -/
theorem SignedCalendarAt.frozenBareVisitsOfWriterPost
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) :
    cal.WriterPostToBareRequest grid qpos position chart reader chargeFit oper := by
  unfold SignedCalendarAt.WriterPostToBareRequest onWriterPost
  intro values h entries valid post
  let decoder := cal.frozenIssuedHistoryDecoder grid qpos position chart reader chargeFit values (fullPin h)
  unfold SignedCalendarAt.FrozenBareVisitCharges
  have charged := BootedPinStart.PreparedHistoryDecoder.bareChargesFromMeasuredProfile
    (decoder:=decoder) (routed:=_) (task:=_) (A:=_) (cost:=_)
    (entryWords:=_) (indexBits:=_) (tallyDim:=_) (subt:=_) (P:=_) (L₀:=_) (F:=_) (H:=_)
    (post:=post)
    (profile:=fun historyIndex fields ex seen encoded =>
      cal.frozenSites_profile_prefix_early grid qpos position chart reader chargeFit
        oper.front oper.routing oper.startup.1 (oper.startup.2 rfl cal chart reader chargeFit)
        values historyIndex fields (fullPin h) ex seen encoded)
  exact charged

end Diagonal

end BorderVNP
end Computability
end OAI
end
