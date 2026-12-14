-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0225
import OAI.Fused.W0067a
import OAI.Fused.W0220
import OAI.Fused.W0110
import OAI.Fused.W0223
import OAI.Fused.W0162
import OAI.Fused.W0221
import OAI.Fused.W0224
import OAI.Fused.W0214
import OAI.Fused.W0217
import OAI.Fused.W0203
import OAI.Fused.W0093
import OAI.Fused.W0166

-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRegisteredRosterRequest
section
/-! # The roster requested by an original calendar registration

The argument visitor returns its private-call input after traversing the
original team's report prefix. The roster uses that input, the published
argument readings, and the control rows of the same team. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
open Cube.Physical.NativeLedger CellMacro.Generator CompactMachine
open Packing.RoutingOutputs

/-- A produced roster for the actual visit preceding the private calls. -/
def OriginalPrefixRoster {n w : ℕ} (arena : SignedTaskArena.Layout) (t : Fin arena.cube.teams)
    (team : PositiveTeam arena.id SparseExterior.driver n w) (prefixRun : team.Prefix)
    (origin cables cells entries ports : ℕ) : Prop :=
  let visited := prefixVisits team prefixRun
  let stages := (ScheduleClock.argumentVisitsEquiv team.pub (install SparseExterior.driver n team.routines)
    visited.reports.val.2.1 visited.reports.val.2.2).symm visited.arguments
  let table := bases origin cables cells entries
  let control := controlsBase origin cables cells entries ports
  ∃ (Orig : Type) (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ)
    (extras : ℕ → List CellSparse.Record)
    (source : ScheduleClock.SparseCallInput team.pub stages.2.1.val.2.2),
    ScheduleClock.ProducedRoster arena
      (arena.controlRows t.val (team.pub 0).val table.ends control table.livePairs ports)
      (readings stages.1.val.2.2) patch locations extras source

private def nativeRoster (result : Expr) : MetaM Expr := do
  let some native ← whnfUntil result ``OriginalPrefixRun | throwError "expected an original prefix run"
  let mut type := (← getConstInfo ``OriginalPrefixRun).type
  let mut args : NameMap Expr := {}
  for arg in native.getAppArgs do
    args := args.insert type.bindingName! arg
    type := type.bindingBody!
  let arg := fun name => args.find? name |>.getDM (throwError "missing original prefix parameter {name}")
  let some control ← whnfUntil (← arg `control) ``controlsBase
    | throwError "expected the original published control layout"
  let prefixArgs ← #[`n, `w, `sa, `t, `u, `pr].mapM arg
  return mkAppN (mkConst ``OriginalPrefixRoster) (prefixArgs ++ control.getAppArgs)

local elab "originalRegisteredRoster%" : term => do
  let op ← mkConstWithLevelParams ``SignedCalendarAt.frozenRegistrationAtNativeNext
  forallTelescopeReducing (← inferType op) fun parameters _ => do
    let registrar := mkAppN op parameters
    let registrations := mkProj ``TeamContraction.ProcessorSlots.BootedPinStart.OriginalReportRule 0 registrar
    forallBoundedTelescope registrations (some 3) (whnfType := true) fun coordinates goal => do
      let some registered ← whnfUntil goal ``TeamContraction.RegisteredOriginalPrefix
        | throwError "expected the registration of an original report, subtotal, and team"
      let request ← nativeRoster registered.getAppArgs.back!
      mkLambdaFVars parameters (← mkForallFVars coordinates request)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- At the given original route, every report proposal, subtotal and team
requires a roster from the private argument stage at its reached prefix. -/
noncomputable def SignedCalendarAt.rostersAtRegisteredSource := originalRegisteredRoster%

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalHostCoordinate
section
/-! # The original host reading after recovery of the complete registered route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta BorderVNP.Cube.Physical.NativeAssignments
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

private def originalReturnedHostIdentity : MetaM Expr := do
  let .defnInfo schema ← getConstInfo ``SignedCalendarAt.NativeOriginalWriterStatement |
    throwError "expected the original quantified writer return"
  forallTelescope schema.value fun inputs _ => do
    let some valueIndex ← inputs.findIdxM? (fun p => return (← p.fvarId!.getUserName) == `values) |
      throwError "missing the actual input matrices"
    let fieldValue := inputs.back!
    let history := mkProj ``Sigma 0 (mkProj ``Sigma 1 fieldValue)
    let calibrated := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRegisteredResidentCoordinates)
      ((inputs.extract 0 (valueIndex+1)).push history)
    let names := mkProj ``And 0 calibrated
    let produced := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeWriterOnOriginal) inputs
    let complete := mkProj ``And 1 (mkProj ``And 0 (mkProj ``And 1 produced))
    let some spelling ← whnfUntil (← inferType complete) ``HEq | throwError "expected the entire observed route"
    let physical := spelling.getAppArgs[1]!
    let recover ← mkConstWithLevelParams ``Routed.atRegisteredOwner_eq
    let result ← forallTelescope (← inferType recover) fun args _ => do
      let mut nativeParams : Std.HashMap FVarId Expr := {}
      for (label,actual) in [(`physical,physical),(`names,names),(`same,complete)] do
        let some schemaParam ← args.findM? (fun x => return (← x.fvarId!.getUserName) == label) |
          throwError "missing native transport argument {label}"
        let schemaType ← inferType schemaParam
        let some typeName := schemaType.getAppFn.constName? | throwError "expected a routed type or equality"
        let some actualType ← whnfUntil (← inferType actual) typeName | throwError "expected actual {typeName}"
        nativeParams := nativeParams.insert schemaParam.fvarId! actual
        for abstractParam in schemaType.getAppArgs, actualParam in actualType.getAppArgs do
          if abstractParam.isFVar then nativeParams := nativeParams.insert abstractParam.fvarId! actualParam
      let arguments ← args.mapM fun x => do
        let some originalValue := nativeParams[x.fvarId!]? |
          throwError "actual route data missing {(←x.fvarId!.getUserName)}"
        return originalValue
      return mkAppN recover arguments
    let some routeEquality ← whnfUntil (← inferType result) ``Eq | throwError "expected the original routing identity"
    let visit := mkProj ``And 1 (mkProj ``And 0 produced)
    let some visitEquality ← whnfUntil (← inferType visit) ``Eq | throwError "expected the actual physical owner visit"
    let returned := visitEquality.getAppArgs[1]!
    let pin := mkProj ``Sigma 0 fieldValue
    let words ← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords
    let predicate ← withLocalDeclD `submittedRoute routeEquality.getAppArgs[0]! fun route => do
      let reading := mkAppN words ((inputs.extract 0 (valueIndex+1)) ++ #[history,route,pin,returned])
      mkLambdaFVars #[route] reading
    mkLambdaFVars inputs (← mkCongrArg predicate result)

local elab "originalReturnedHostIdentityType%" : term => do inferType (← originalReturnedHostIdentity)

/-- Equality of the two host readings, for the original pin and the same physical
end of the owner exchange. All words of the routed payload are retained. -/
abbrev SignedCalendarAt.OriginalRegisteredHostIdentity : Prop := originalReturnedHostIdentityType%

/-- Transfer the host reading at the returned native route to the exact route submitted
with this original calendar field. -/
theorem SignedCalendarAt.frozenOriginalHostReadAtSubmitted : SignedCalendarAt.OriginalRegisteredHostIdentity := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (←originalReturnedHostIdentity)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalHostVisit
section
/-! # The source reading at an original calendar owner's returned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction BorderVNP.Cube.Physical.NativeAssignments
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

private def originalHostVisit : MetaM Expr := do
  let .defnInfo schema ← getConstInfo ``SignedCalendarAt.NativeOriginalWriterStatement |
    throwError "expected the original calendar inputs"
  forallTelescope schema.value fun inputs _ => do
    let physical := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeWriterOnOriginal) inputs
    let returned := mkProj ``And 0 physical
    let seen := mkProj ``And 0 returned
    let atVisit := mkProj ``And 1 returned
    let recovered := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalHostReadAtSubmitted) inputs
    let some (_,left,_) := (← inferType recovered).eq? | throwError "expected the original host-reading equality"
    let some reading ← whnfUntil left ``SignedCalendarAt.OwnedHostWords | throwError "expected the source reading"
    let operands := reading.getAppArgs
    let routeIndex := operands.size-3
    let some route ← whnfUntil operands[routeIndex]! ``Routed.atRegisteredOwner |
      throwError "expected the returned route at its submitted owner"
    let routeArgs := route.getAppArgs
    let originalIndex := routeArgs.size-2
    let predicate ← withLocalDeclD `v (← inferType routeArgs[originalIndex]!) fun v => do
      withLocalDeclD `rows (← inferType operands.back!) fun rows => do
        let named := mkAppN route.getAppFn (routeArgs.set! originalIndex v)
        let property := mkAppN reading.getAppFn ((operands.set! routeIndex named).set! (operands.size-1) rows)
        mkLambdaFVars #[v,rows] property
    let visit ← mkConstWithLevelParams ``PreparationFrame.OwnedRouteOn.applyAtVisit
    let fromWriter ← forallTelescope (← inferType visit) fun binders _ => do
      let mut arguments : Std.HashMap FVarId Expr := {}
      for (name,data) in [(`seen,seen),(`atVisit,atVisit)] do
        let some parameter ← binders.findM? (fun b => return (← b.fvarId!.getUserName) == name) |
          throwError "missing owner visit operand {name}"
        let pattern ← inferType parameter
        let some head := pattern.getAppFn.constName? | throwError "expected a return or an equality"
        let some actual ← whnfUntil (← inferType data) head | throwError "expected the actual {head}"
        arguments := arguments.insert parameter.fvarId! data
        for formal in pattern.getAppArgs, original in actual.getAppArgs do
          if formal.isFVar then arguments := arguments.insert formal.fvarId! original
      let mut supplied := #[]
      for b in binders do
        let label ← b.fvarId!.getUserName
        if label == `fromWriter then return mkAppN visit supplied
        if label == `P then supplied := supplied.push predicate
        else
          let some value := arguments[b.fvarId!]? | throwError "missing the native writer operand {label}"
          supplied := supplied.push value
      throwError "missing the original return continuation"
    let workerType ← whnf (← inferType fromWriter)
    unless workerType.isForall do throwError "expected the original writer continuation"
    withLocalDeclD `readOriginalWriter workerType.bindingDomain! fun source => do
      mkLambdaFVars (inputs.push source) (← mkEqMP recovered (mkApp fromWriter source))

local elab "originalHostVisitType%" : term => do inferType (← originalHostVisit)

/-- A reading on the original writer, its pin substitutions, and its observed delivered
rows gives the reading at the actual submitted field's owner visit. -/
abbrev SignedCalendarAt.OriginalHostVisitStatement : Prop := originalHostVisitType%

/-- Restore the complete submitted route and the original owner memory after reading
the source on its own physical handoff. -/
theorem SignedCalendarAt.frozenHostSourceFromOriginalWriter : SignedCalendarAt.OriginalHostVisitStatement := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalHostVisit)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalPublishedSlots
section
/-! # Original-row geometry in the physical published pointer table -/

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
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "wr₁" => cal.seed.choose_spec.choose
local notation3 (prettyPrint := false) "inputs₁" => grid.packet_inputs φ q adv c charge factor coeff cal.output
  (tape₁) (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description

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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "emission₁" late => cal.locatedEmitter grid position (initial₁) late
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "base₁" => (plan₁).frozenStart (tape₁) (order₁) position Unit
local notation3 (prettyPrint := false) "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "head₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d₁+1))
  (copies₁*GridHosts.inputBlockWidth (r₁) (l+1) axes d₁)
local notation3 (prettyPrint := false) "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local notation3 (prettyPrint := false) "steps₁" => (plan₁).compiled.tapeSteps (fmt₁) (head₁) (key₁) wr₁ hm
local notation3 (prettyPrint := false) "hist₁" => compile steps₁ T₁ le_rfl (repeatLeaf (fan S) base₁ T₁)
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

local notation3 (prettyPrint := false) "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))

open Packing.RoutingOutputs BottomReports CellPacketGeometry TerminalCells

local notation "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(dir₁).candidates
local notation3 (prettyPrint := false) "dest₁" => Allocation.dest fresh₁ cap₁ ceiling₁ (located₁).outputs w₁
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "live₁" => (R₁+1)*tiles
local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))

local notation3 (prettyPrint := false) "controlBase₁" => controlsBase dest₁ cables₁ cells₁ J₁ live₁
local notation3 (prettyPrint := false) "sortedBase₁" => descriptorBank (controlBase₁+37) (tpl₁).publicDepth


open CellPacketGeometry.History.Native GridHosts CellEntries
open Packing.CellAddressCircuit Packing.CellAddresses Packing.CellAddressPhysical

local notation3 (prettyPrint := false) "rows₁" => fun t i v => (RowTrace.seedNumber S (d₁+1) t i v).val
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁ v) h dir₁ rfl (order₁)
local notation3 (prettyPrint := false) "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)

set_option maxHeartbeats 12000000 in
/-- All private source pointers in the directory of original anchors are the
absolute native addresses of the published descriptors on this return. -/
theorem SignedCalendarAt.frozenOriginalPublishedSourceSlots
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {ram : ℕ → ℕ}
    (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history ram) :
    let dir := (cal.frozenOriginalIssuedDirectory grid qpos position chart reader chargeFit values history).val
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let ptr := fun i : Fin J₁ => (Sum.inl (Sum.inr i) : (tpl₁).Fields)
    ∃ args : (tpl₁).Fields → ℕ,
      Published dir (tpl₁).publicDepth (tpl₁).chunkDepth (controlBase₁+37) (header*logWidth r₁ (l+1)) ptr args ram ∧
      ∀ i, args (ptr i)=(task₁).cube.cellBank+(cell (host i)).val*(task₁).cube.cellStride+
        (NativeDemands.destination N cell eid pid dir₁ host live (task₁).p.privateGap (.inl i)).2 := by
  intro dir N cell host live eid pid ptr
  obtain ⟨args,out,addresses⟩ :=
    cal.frozenIssuedPublishedSourceSlots grid qpos position chart reader chargeFit values history (ram:=ram) marked
  have same : cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history = dir :=
    (cal.frozenOriginalIssuedDirectory grid qpos position chart reader chargeFit values history).property
  refine ⟨args,?_,addresses⟩
  exact Eq.mp (congrArg (fun chosen => Published chosen (tpl₁).publicDepth (tpl₁).chunkDepth
    (controlBase₁+37) (header*logWidth r₁ (l+1)) ptr args ram) same) out

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedPrefixAt
section
/-! # The issued packet on the actual routed bare tuple of the frozen calendar -/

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
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," frames ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ frames (fun _ => origin₁) (Subtype.val rt)
local notation3 (prettyPrint := false) "wiring₁" => SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1)
  prog₁ (geo₁).fits free₁ pins₁

open RoutingISA.Evaluator TeamContraction.ProcessorSlots

local notation3 (prettyPrint := false) "claims₁" =>
  Fin ((R₁+1)*(pairedTableParameters (l+1) size₁+Fintype.card scalarIDs)*w₁) → Bool
local notation3 (prettyPrint := false) "parsed(" vs ")" =>
  PreparedFields (Fin pins₁ → Bool) (histAt(vs)) claims₁
    (fun h => (coreAt(vs,h)).Route cube.width)
    (fun _ h v => (u : Fin (R₁+1)) → ReportAssignments ((rowsAt(vs,h,v,frame₁)).cells u))
local notation3 (prettyPrint := false) "wirePin(" j ")" =>
  (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode j

local notation3 (prettyPrint := false) "startAt(" j ")" => fun x u =>
  BootedPinStart.start (((cal.frozenSites_boots grid qpos position chart reader chargeFit
    (cal.frozenRouteBlock chart reader chargeFit)).2.choose (wirePin(j))) x u)

local notation3 (prettyPrint := false) "pinBank" =>
  canonicalBank (G:=wiring₁) (bounds).2.1.block (GridHosts.gridRoom wiring₁ Fintype.card_pos)

local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))
open Packing.RoutingOutputs Diagonal.ExternalSew CellPacketGeometry TerminalCells
local notation "hooks₁" => Fintype.card scalarIDs
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "live₁" => (R₁+1)*tiles
local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))


set_option maxHeartbeats 8500000 in
set_option cleanup.letToHave false in
/-- The original unfiltered report assigns every incoming row before the local
private validation.  Specialize the funded issuer to that report and that
very bootstrap return, retaining its actual patch, private calls and owner
table for every receiving team. -/
noncomputable def SignedCalendarAt.frozenFundedPrefixAt
    (values : matrices)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : histAt(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : histAt(values)) (claim : claims₁),
      CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values j i hist claim
        ((selectedTask).lookupFrame 0) (entries hist)))
    (addressShape : ℕ × ℕ := (cables₁,cells₁)) :=
  let routed := cal.frozenRoutedInputs grid qpos position chart reader chargeFit values j entries valid
  PLift.up <| fun f (u : Fin (R₁+1)) =>
  let z := BootedPinStart.routedBareTuple routed f
  let U := fun i => startAt(j) z.1 i
  let core := coreAt(values,f.2.1)
  let pin := pinBank f.1
  let owner := core.owner
  let geometry := cal.frozenOriginalGeometry grid qpos position chart reader chargeFit values f.2.1
  let tables := RoutingOutputs.bases origin₁ addressShape.1 addressShape.2 J₁
  let ctl := RoutingOutputs.controlsBase origin₁ addressShape.1 addressShape.2 J₁ live₁
  let ptr := fun i : Fin J₁ => (Sum.inl (Sum.inr i) : (tpl₁).Fields)
  fun (ram : ℕ → ℕ) {actualPorts stencilAxes keys inputDigits : ℕ} {σ : Type} [Fintype σ] =>
  (plan₁).issuedReportDataOnPrefix prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ values
    words (leafAt(values)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 f.2.1 cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p
    arenaBase cap₁ frame₁ (fun _ => origin₁) f.2.2.1.val u pin owner owner (fun _ => rfl) f.2.2.2.2 U z.2
    (hdr:=header*logWidth r₁ (l+1)) (depth₀:=(tpl₁).publicDepth) (depth₁:=(tpl₁).chunkDepth)
    (ctl:=ctl) (offsets:=tables.ends) (liveBase:=tables.livePairs) (portCount:=live₁)
    geometry.oldSchema geometry.tieSchema geometry.inputEntry geometry.known geometry.oldCap geometry.tieCap
    geometry.privateArgs geometry.reportArgs geometry.geometryArg geometry.oldPins geometry.tiePins geometry.originCell
    geometry.oldOff geometry.oldBox ptr ram (cursor:=(selectedTask).after.reportCursor)
    (actualPorts:=actualPorts) (stencilAxes:=stencilAxes) (keys:=keys) (inputDigits:=inputDigits) (σ:=σ) core.siteID

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalFundedReportTerm
section
/-! # Returning the original funded report

The issued packet contains the native launch, returned rows and placement witnesses.
Read those fields once to construct the emitted report. Reindex that same value first at
the report addresses and then at the incoming rows of the original selected network.
The resulting term is an application of the three report constructors. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.OriginalFundedReport

open Lean Meta Elab Term RoutingISA FragmentRows CellPacketGeometry

private def atHead (e : Expr) (n : Name) : MetaM Expr := do
  let some a ← whnfUntil e n | throwError "wanted native head {n} (found {e.getAppFn})"
  return a

private def projection (e : Expr) (i : Nat) : MetaM Expr := do
  let t ← whnf (← inferType e)
  let some n := t.getAppFn.constName? | throwError "missing native pair at field {i}"
  return mkProj n i e

private def byName (xs : Array Expr) (n : Name) : MetaM Expr := do
  let some v ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == n) | throwError "missing {n}"
  return v

private def chooseSpec (existsProof : Expr) : MetaM Expr := do
  let t ← atHead (← inferType existsProof) ``Exists
  return mkAppN (mkConst ``Classical.choose_spec t.getAppFn.constLevels!) (t.getAppArgs.push existsProof)

private def matchActual (actual formal : Expr) (head : Name) (xs : Array Expr)
    (input : Array (Option Expr)) : MetaM (Array (Option Expr)) := do
  let x ← atHead (← inferType actual) head
  let y ← atHead (← inferType formal) head
  let mut known := input
  for (n,v) in y.getAppArgs.zip x.getAppArgs do
    if let some j := xs.idxOf? n then known := known.set! j (some v)
  return known

/-- Apply the actual data constructor to all its operands. The original
seed, cursor and rows are taken from the checked issued return itself. -/
private def fundedSite (packet planner starts team prefixRun emission rows seed banked count directory : Expr) :
    MetaM Expr := do
  let made ← getConstInfo ``EmittedReport.fromFundedSite
  let patch ← projection packet 0
  let pair ← projection packet 1
  let launch ← projection pair 0
  let typed ← projection pair 1
  let issued := mkProj ``Subtype 0 typed
  let cert := mkProj ``Subtype 1 typed
  let right (x : Expr) := mkProj ``And 1 x
  let left (x : Expr) := mkProj ``And 0 x
  -- The saved shape is existential in the original ranges, followed by the
  -- physical placement and its source-shape proof. Both come from this return.
  let oldShape := left (right (right cert))
  let witnesses ← chooseSpec (← chooseSpec oldShape)
  let placed := left witnesses
  let geometry := right (right witnesses)
  let sourceShape ← atHead (← inferType geometry) ``TypedBatch.SourceShape
  let shapeRow := sourceShape.getAppArgs[sourceShape.getAppNumArgs-2]!
  let actualD ← atHead (← inferType directory) ``SiteWords.Directory
  let tags ← atHead actualD.getAppArgs[0]! ``Fin
  let rows₀ ← mkAppM ``Nat.pred #[actualD.getAppArgs.back!]
  let lastFields := right (right (right cert))
  let owned := left lastFields
  let reads := right lastFields
  let ownType ← atHead (← inferType owned) ``CellDispatch.OwnerTable
  -- The receipt states the logical read for every original row. The domain,
  -- index and expected call are the three operands of the final report.
  let callRead ← forallBoundedTelescope (← inferType reads) (some 1) fun i body => do
    let equality ← atHead body ``Eq
    let index := equality.getAppArgs[1]!.appArg!
    return (← inferType i[0]!, ← mkLambdaFVars i index, ← mkLambdaFVars i equality.getAppArgs.back!)
  forallTelescope made.type fun xs _ => do
    let empty : Array (Option Expr) := Array.replicate xs.size none
    let issuedData ← matchActual issued (← byName xs `issued) ``SparseEmission.IssuedReportData xs empty
    let found ← matchActual launch (← byName xs `launch) ``SparseEmission.NativeInputAt xs issuedData
    let named := [
      (`a, planner), (`U, starts), (`u, team), (`p, prefixRun), (`patch, patch),
      (`launch, launch), (`issued, issued), (`seed, seed), (`row, rows), (`emission, emission),
      (`same, left cert), (`banked, banked), (`emitted, left (right cert)), (`parameterCount, count),
      (`tags, tags.getAppArgs.back!), (`rows₀, rows₀), (`originalDirectory, directory),
      (`owner, ownType.getAppArgs.back!), (`owned, owned), (`Index, callRead.1),
      (`index, callRead.2.1), (`want, callRead.2.2), (`atCell, reads)]
    let indexLevel ← getDecLevel callRead.1
    let mut f := Lean.mkConst made.name [indexLevel]
    for x in xs, item in found do
      let n ← x.fvarId!.getUserName
      let value ← if n == `shape then do
        let expected ← whnf (← inferType f)
        let existential ← atHead expected.bindingDomain! ``Exists
        let combined ← mkAppM ``And.intro #[geometry,placed]
        let witness := Lean.mkConst ``Exists.intro existential.getAppFn.constLevels!
        pure (mkAppN witness (existential.getAppArgs ++ #[shapeRow, combined]))
      else if n == `copyCount then do
        let expected ← whnf (← inferType f)
        let equality ← atHead expected.bindingDomain! ``Eq
        mkEqRefl equality.getAppArgs[1]!
      else if let some (_,supplied) := named.find? (fun p => p.1 == n) then pure supplied
      else if let some value := item then pure value
      else throwError "the checked native issued packet does not supply {n}"
      f := mkApp f value
    return f

private def argumentName (formal : Expr) : MetaM Name := do
  let key ← formal.fvarId!.getUserName
  let type ← inferType formal
  if type.isAppOf ``Fintype && type.appArg!.isFVar then
    return (← type.appArg!.fvarId!.getUserName).appendAfter "_enum"
  return key

private def valuesOf (term : Expr) : MetaM (NameMap Expr) := do
  let some name := term.getAppFn.constName? | throwError "expected an application of a native report constructor"
  let info ← getConstInfo name
  forallBoundedTelescope info.type (some term.getAppNumArgs) fun xs _ => do
    let mut out : NameMap Expr := {}
    for x in xs, value in term.getAppArgs do out := out.insert (← argumentName x) value
    return out

private def requireValue (xs : NameMap Expr) (n : Name) : MetaM Expr := do
  let some value := xs.find? n | throwError "native declaration did not capture {n}"
  return value

private def supplyReport (op core input : Expr) : MetaM Expr := do
  -- Prefer the new report coordinates after the first reindexing. The original
  -- seed, native participant and destination still come from the issued packet.
  let raw ← valuesOf core
  let result ← atHead (← inferType input) ``Subtype
  let report ← atHead result.getAppArgs[0]! ``EmittedReport
  let view ← valuesOf report
  let same ← atHead (← inferType (← requireValue raw `same)) ``Eq
  let destFn ← atHead (← requireValue raw `recv) ``Packing.RoutingOutputs.NativeDemands.receiver
  let seed ← requireValue raw `seed
  let mut actual : NameMap Expr := raw
  for (n,v) in view.toList do actual := actual.insert n v
  actual := actual.insert `reportDirectory (← requireValue view `dir)
  actual := actual.insert `decl (← requireValue raw `declaration)
  actual := actual.insert `rows (← requireValue raw `rows₀)
  actual := actual.insert `directory (← requireValue raw `originalDirectory)
  actual := actual.insert `start (← requireValue view `live)
  actual := actual.insert `Seed (← inferType seed)
  actual := actual.insert `native same.getAppArgs.back!
  actual := actual.insert `destination (← requireValue (← valuesOf destFn) `bounds)
  forallTelescopeReducing (← inferType op) fun xs _ => do
    let vals ← xs.pop.mapM fun x => do requireValue actual (← argumentName x)
    return mkAppN op (vals.push input)

/-- Both transports have the same calibration prefix as the original source.
The address operation ends before the seed table. The demand operation also takes
that table and the history of the original field tuple. -/
private def originalOperations (origin history : Expr) (level : Level) : MetaM (Expr × Expr) := do
  let source ← atHead origin ``SignedCalendarAt.frozenFundedPrefixAt
  let declaration ← getConstInfo ``SignedCalendarAt.frozenFundedPrefixAt
  let parameters := source.getAppArgs
  let tableIndex ← forallBoundedTelescope declaration.type (some parameters.size) fun xs _ => do
    let some table ← xs.findIdxM? (fun x => return (← x.fvarId!.getUserName) == `values)
      | throwError "the original funded source is missing its seed table"
    return table
  let address := Lean.mkConst ``SignedCalendarAt.atFundedReportAddresses [level]
  let demand := Lean.mkConst ``SignedCalendarAt.fundedReportOnOriginalRows [level]
  return (mkAppN address (parameters.extract 0 tableIndex),
    mkAppN demand ((parameters.extract 0 (tableIndex+1)).push history))

/-- Construct the emitted report of the given source and history and apply its
two original reindexings. All returned data come from the same issued packet. -/
elab "originalFundedReport%" origin:term:max history:term:max planner:term:max
    starts:term:max team:term:max prefixRun:term:max emission:term:max packet:term:max
    rows:term:max seed:term:max banked:term:max count:term:max directory:term:max : term => do
  let term := fun (stx : TSyntax `term) => elabTerm stx none
  let core ← fundedSite (← term packet) (← term planner) (← term starts) (← term team)
    (← term prefixRun) (← term emission) (← term rows) (← term seed)
    (← term banked) (← term count) (← term directory)
  let level ← getDecLevel (← requireValue (← valuesOf core) `Index)
  let (addressOp, demandOp) ← originalOperations (← term origin) (← term history) level
  let addressed ← supplyReport addressOp core core
  supplyReport demandOp core addressed

end Diagonal.OriginalFundedReport

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalCellDirectory
section
/-! # The emitted cell records on the original-input directory -/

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

local notation3 (prettyPrint := false) "wr₁" => cal.seed.choose_spec.choose
local notation3 (prettyPrint := false) "wired₁" => wiringWith prog₁ P₁ selectedSites pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "rowCount₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "hookCount₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry
  cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num₁" => fun v : paid.Entry => cube.scalarNumber paid (.inl v)
local notation3 (prettyPrint := false) "packetTask₁" => (cal.locatedEmitter grid position initial₁ wired₁).task


local notation3 (prettyPrint := false) "bodies₁" => fun j : Fin J₁ =>
  (W₁).seedStored position tag₁ sites₁ edges₁ ports₁ (ExternalSew.RowTrace.groupedGridRows tape₁ axes d₁ order₁ position copies₁).edge
    (Equiv.toEmbedding (Equiv.refl (Fin tiles))) (order₁ (finProdFinEquiv.symm j).2)
local notation3 (prettyPrint := false) "dest₁" =>
  Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁

set_option maxRecDepth 8500 in
set_option maxHeartbeats 14000000 in
/-- The original-anchor directory reads the actual private and count fields
and all final records of the enriched program. -/
theorem SignedCalendarAt.frozenOriginalDirectory_returned
    (values : matrices) (hist : histAt(values)) (ram : ℕ → ℕ)
    (marked : cal.frozenPacketImage grid qpos position chart reader chargeFit values hist ram) (c : Fin rowCount₁) :
    let N := EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count (plan₁).compiled.machine (leafAt(values)) rfl hist
    let core := coreAt(values,hist)
    let dir := (cal.frozenOriginalIssuedDirectory grid qpos position chart reader chargeFit values hist).val
    let state := fun v => (core.programs v).program
    ((dir.privateWires c.castSucc=FinalCell.privateBits N (fun v => (core.cell v).val) state c.val) ∧
      dir.reports c.castSucc=DiagonalTallyCellReports.countFields
        (FinalCell.countBase N (fun v => (core.cell v).val) state c.val) hookCount₁ w₁) ∧
      ∀ headerWidth slot pb db eb scratch burst bytes,
        (dir.placed c.castSucc headerWidth slot bodies₁ pb db eb scratch burst bytes).directory =
          FinalCell.directory core.owner N (fun v => (core.cell v).val) core.siteID core.edgeID core.portID
            state c.val (dir.reports c.castSucc) := by
  intro N core dir state
  have same : cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values hist = dir :=
    (cal.frozenOriginalIssuedDirectory grid qpos position chart reader chargeFit values hist).property
  have actual := cal.frozenIssuedDirectory_returned grid qpos position chart reader chargeFit values hist ram marked c
  rw [← same]
  exact actual

end Diagonal

end BorderVNP
end Computability
end OAI
end
