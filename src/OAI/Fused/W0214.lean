-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0203
import OAI.Fused.W0181
import OAI.Fused.W0177
import OAI.Fused.W0191
import OAI.Fused.W0205
import OAI.Fused.W0182
import OAI.Fused.W0192
import OAI.Fused.W0184
import OAI.Fused.W0164
import OAI.Fused.W0156
import OAI.Fused.W0206

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPinnedReportCut
section
/-! # The assigned native report on the original calendar route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

/-- Apply the single-admission report theorem to the very same arguments that define the
calendar's route. This retains its dependent input types, boot programs and admission proof. -/
private def originalPinnedReportProof : MetaM Expr := do
  let .defnInfo route ← getConstInfo ``SignedCalendarAt.frozenRoutedAt
    | throwError "expected the original calendar route definition"
  lambdaTelescope route.value fun inputs body => do
    let some entered ← whnfUntil body ``signedAdmittedRouting
      | throwError "the calendar must enter the signed admitted route"
    let observe ← mkConstWithLevelParams ``signedAdmittedBareReportCut
    mkLambdaFVars inputs (mkAppN observe entered.getAppArgs)

local elab "originalPinnedReportType%" : term => do
  inferType (← originalPinnedReportProof)

/-- The report associated with each admitted field, its original physical route,
and the chosen sequence of cell measurements on that route. -/
abbrev SignedCalendarAt.OriginalPinnedReportObservations : Prop := originalPinnedReportType%

/-- Reading before the original field's private calls recovers its assigned cell reports. -/
theorem SignedCalendarAt.frozenPinnedReportCutAt : SignedCalendarAt.OriginalPinnedReportObservations := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← originalPinnedReportProof)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarBareReportAssignments
section
/-! # Chronological cell reports on the original calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def namedArgs (head : Name) (args : Array Expr) : MetaM (Std.HashMap Name Expr) := do
  let ci ← getConstInfo head
  forallBoundedTelescope ci.type (some args.size) fun bs _ => do
    unless bs.size == args.size do throwError "{head}: incomplete telescope"
    let mut tab : Std.HashMap Name Expr := {}
    for b in bs, a in args do
      tab := tab.insert (← b.fvarId!.getDecl).userName.eraseMacroScopes a
    return tab

private def lookupArg (m : Std.HashMap Name Expr) (n : Name) : MetaM Expr := do
  let some x := m.get? n | throwError "missing original argument {n}"
  return x

/-- Reuse the actual route family, real supplied frames, and report rows. The proof on a
single header comes directly from the original accepted calendar point-cut theorem. -/
private def originalCalendarReturns : MetaM Expr := do
  let .defnInfo orig ← getConstInfo ``SignedCalendarAt.frozenRoutedInputs
    | throwError "expected the original routed-inputs definition"
  lambdaTelescope orig.value fun xs body => do
    unless xs.size ≥ 3 do throwError "the original route needs its input, history and claim"
    let leading := xs.extract 0 (xs.size-3)
    let fields := xs.extract (xs.size-3) xs.size
    let input := fields[0]!
    let hist := fields[1]!
    let some bound ← whnfUntil body ``SignedCalendarAt.frozenRoutedAt
      | throwError "the original inputs must invoke the native calendar route"
    let single := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPinnedReportCutAt) bound.getAppArgs
    let some admitted ← whnfUntil body ``signedAdmittedRouting
      | throwError "the calendar must invoke the original admitted route"
    let native ← namedArgs ``signedAdmittedRouting admitted.getAppArgs
    let routed := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs) leading
    let some target ← whnfUntil (← inferType body) ``Equiv
      | throwError "expected the calendar's preparation equivalence"
    let some rowTuple ← whnfUntil target.appArg! ``Sigma
      | throwError "expected a routed selection paired with its team reports"
    let sigmaArgs := rowTuple.getAppArgs
    unless sigmaArgs.size == 2 do throwError "malformed report tuple"
    let routes ← mkLambdaFVars #[hist] sigmaArgs[0]!
    let reports ← mkLambdaFVars #[input,hist] sigmaArgs[1]!
    withLocalDeclD `z rowTuple fun z => do
      let selected := mkProj ``Sigma 0 z
      let supplied := mkProj ``Sigma 1 z
      let selectedCut := mkAppN single #[selected,supplied]
      let .forallE _ team _ _ ← whnf (← inferType selectedCut)
        | throwError "a source report must be available at every native team"
      withLocalDeclD `u team fun u => do
        let some point ← whnfUntil (← inferType (mkApp selectedCut u)) ``pinnedReportCutAt
          | throwError "the native calendar supplied a different source observation"
        let p := point.getAppArgs
        unless p.size ≥ 3 do throwError "missing source layout, cell list or rows"
        let rowKey := mkAppN (← mkConstWithLevelParams ``ReportInputKey.ofRows) (p.extract (p.size-3) p.size)
        let key ← mkLambdaFVars #[input,hist,z,u] rowKey
        let cuts ← mkLambdaFVars fields single
        let pointArgs ← namedArgs ``pinnedReportCutAt p
        let constructor := ``BootedPinStart.bareReturnPackageOfPointCuts
        let ci ← getConstInfo constructor
        forallTelescope ci.type fun bs _ => do
          let args ← bs.mapM fun b => do
            let n := (← b.fvarId!.getDecl).userName.eraseMacroScopes
            if n == `routed then return routed
            if n == `key then return key
            if n == `cuts then return cuts
            if n == `Hist then return ← inferType hist
            if n == `Route then return routes
            if n == `Report then return reports
            if n == `pub || n == `reg then return ← lookupArg native n
            if n == `B then return ← lookupArg native `B₀
            if n == `code then return ← lookupArg native `enc
            if n == `headerWidth then return ← lookupArg pointArgs `width
            if n == `pin then return ← lookupArg pointArgs `live
            lookupArg pointArgs n
          let result := mkAppN (← mkConstWithLevelParams constructor) args
          mkLambdaFVars leading result

local elab "originalCalendarReturnsType%" : term => do
  inferType (← originalCalendarReturns)

/-- The chronological cuts indexed by the original calendar's fields and teams. -/
abbrev SignedCalendarAt.OriginalBareReturnType := originalCalendarReturnsType%

/-- The pre-call decoder's true chronological report cuts on every original field and team. -/
noncomputable def SignedCalendarAt.frozenBareReportAssignments : SignedCalendarAt.OriginalBareReturnType := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← originalCalendarReturns)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarWriterPostShape
section
/-! # Header and control coordinates of the calendar’s physical post request -/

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

set_option maxRecDepth 11000
set_option maxHeartbeats 4300000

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
open RoutingOutputs
local notation "symbols₁" => BorderVNP.Cube.alphabet scales.α (l+1)
local notation "traffic₁" => (((R₁+1)*exterior (ξ₁) (r₁) (l+1)) : ℕ)
local notation3 (prettyPrint := false) "headerCap₁" => BorderVNP.Cube.Physical.declarationCap cube.pred symbols₁
  (BorderVNP.Cube.Physical.blocksFor traffic₁ (cube.h*cube.b) (symbols₁^(cube.pred+1))) cube.b cube.h cube.width
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
local notation3 (prettyPrint := false) "cables₁" => (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
local notation "live₁" => (R₁+1)*tiles
local notation3 (prettyPrint := false) "dest₁" => Allocation.dest ((initial₁).next+7*(dir₁).candidates)
  cap₁ ceiling₁ (located₁).outputs w₁
local notation3 (prettyPrint := false) "ctl₁" => controlsBase dest₁ cables₁ cells₁ J₁ live₁
local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "physicalDest" => Allocation.dest ((initial₁).next+7*(directory₁).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "physicalCtl" => controlsBase physicalDest
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)

/-- The directory and controls of the booted writer agree with the geometric finish
layout. The same selected cube supplies the axis count and declaration capacity. -/
theorem SignedCalendarAt.frozenWriterPostShape :
    directory₁=dir₁ ∧ physicalCtl=ctl₁ ∧ headerCap₁=(selectedTask).cube.header.cap ∧ (selectedTask).cube.n=cube.pred := by
  let task := selectedTask
  have dirEq : directory₁=dir₁ := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have cells : task.cube.cells=cells₁ :=
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) (cal.frozenEarlyTask grid qpos position chart reader chargeFit)).symm
  have cables : task.cube.cables=cables₁ :=
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cables) (cal.frozenEarlyTask grid qpos position chart reader chargeFit)).symm
  refine ⟨dirEq,?_,rfl,rfl⟩
  change controlsBase physicalDest task.cube.cables task.cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)=_
  rw [dirEq,cables,cells,(located₁).raw.reserve_size ceiling₁ (located₁).raw_bound]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReturnedMarkers
section
/-! # The actual marked cell directory on a selected calendar return -/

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

set_option maxHeartbeats 20000000 in
/-- On each reached site the inverse sort words of the actual installed table
give the true cell marker bounds of this same calendar. A header-only exterior
and any later routing of that header have exactly this property. -/
theorem SignedCalendarAt.frozenSites_marker_read
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock
      (Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁)
      (nativeTableWords ((located₁).raw.reserve ceiling₁) (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    (located₁).directories.MarkerBounds (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) (readings run.val.2.2) := by
  classical
  let actual := wired₁
  let chosen := located₁
  let emitter := (emission₁ actual)
  let shape := (cal.frozenPacketInputs grid position) grid.sites_pos
  let size := shape.2.1
  let tags := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let fresh := (initial₁).next+7*(dir₁).candidates
  let dest := Allocation.dest fresh cap₁ ceiling₁ chosen.outputs w₁
  let ctrl : Fin 37 → Fin (2^w₁) := fun i => Fin.ofNat _ (emitter.task.controls i.val)
  let banks := emitter.task.cube.cellWriter (initial₁).frame
    (controlsBase dest ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
      (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁ ((R₁+1)*tiles)) 0
  have sizeFit := size.2.2.2.2.2
  have room := size.2.2.2.2.1
  have extend := size.2.2.2.1
  have inputs := cal.frozenPacketInputs grid position grid.sites_pos
  dsimp only at inputs
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at inputs
  have dims := inputs.2.2.2.2.choose_spec.choose_spec
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,wide,_⟩ :=
    (cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit values history).down
  have late := cal.frozenSites_table grid qpos position chart reader chargeFit
  have native := (reserved_semantics hist₁ readOrder fit₁ emitter.emitter x₁ ceiling₁ (((code₁ values) history).val)).2
  have exactWords : nativeTableWords (chosen.raw.reserve ceiling₁) (((code₁ values) history).val)=
      emittedWords hist₁ readOrder fit₁ emitter.emitter x₁ (((code₁ values) history).val) := by
    change nativeTableWords ((located₁).raw.reserve ceiling₁) _=_
    rw [late.2.2.2]
    exact native
  rw [exactWords] at paths
  have image := (plan₁).frozen_bundle_directory_return tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁ wr₁ hm num₁ widths₁ slots₁ fit₁ actual grid.count owners sizeFit
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) room)) grid.block_pos (grid.block_le.trans_eq grid.link_eq) extend
    history dir₁ grid.sites_pos Fintype.card_pos extend emitter.task.cube.cellBank emitter.task.cube.cellStride
    emitter.task.p.privateGap description (Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    w₁ ctrl tags.1 tags.2 extend dims.1 room inputs.2.2.1 dims.2.2.1 dest (header*logWidth r₁ (l+1)) banks
    (BundleSort.markedDepth (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁)
    (cal.frozenWitness.frozenBundleShapes position ((fan S)^T₁) copies₁) rfl wide le_rfl paths run
  exact image.1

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

/-- The grouped, genuine finite-cell directory of this original packed
public history on the installed verifier. Its entries include the spare cell. -/
noncomputable def SignedCalendarAt.frozenIssuedDirectory
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) :
    SiteWords.Directory (Fin (CellPacketGeometry.History.roster (shape₁).sites sources₁ last₁).length)
      (Fin J₁) (cells₁+1) :=
  let size := (cal.frozenPacketInputs grid position grid.sites_pos).2.1
  let tags := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let physicalTask := (emission₁ wired₁).task
  (plan₁).frozenIssuedDirectory tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁ values x₁
    wr₁ hm num₁ widths₁ slots₁ fit₁ wired₁ grid.count owners size.2.2.2.2.2
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells₁) size.2.2.2.2.1)) grid.block_pos
    (grid.block_le.trans_eq grid.link_eq) size.2.2.2.1 history dir₁ grid.sites_pos Fintype.card_pos
    physicalTask.cube.cellBank physicalTask.cube.cellStride physicalTask.p.privateGap description hooks₁ w₁ tags.1 tags.2

/-- Every opaque pointer map of the installed cell template has its true
per-history reference count. The sorted stop bank uses exactly this count. -/
theorem SignedCalendarAt.frozenIssuedDirectory_stops
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (ptr : Fin J₁ → (tpl₁).Fields) (team frame offsets live ports : ℕ) :
    let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history
    let rows := (task₁).controlRows team frame offsets controlBase₁ live ports
    rows.stops=cells₁+1+(Schema.coords (dir.referenceRows ptr).length).length := by
  intro dir rows
  have refs : (dir.referenceRows ptr).length=(tpl₁).chunkLabels.length := by
    apply CellPacketGeometry.History.directory_reference_count
  rw [refs,Schema.coords_length]
  rfl

/-- The native sparse task's descriptor operands, its protected allocation and
all padded inverse entries on the concrete calendar output. -/
def SignedCalendarAt.frozenInverseWindow (ram : ℕ → ℕ) : Prop :=
  ∀ team frame offsets live ports,
    let rows := (task₁).controlRows team frame offsets controlBase₁ live ports
    rows.sorted=sortedBase₁ ∧ rows.padded=2^(tpl₁).chunkDepth ∧
      rows.stops=cells₁+1+(Schema.coords (tpl₁).chunkLabels.length).length ∧
      rows.sorted+2*rows.padded≤(task₁).cube.header.header ∧
      ∀ j : Fin rows.padded, ram (rows.sorted+(rows.padded+j.val))<rows.padded

set_option maxHeartbeats 20000000 in
/-- The complete inverse sort and its end bound are read on the attained
calendar return. The original report task determines the row operands. -/
theorem SignedCalendarAt.frozenSites_inverse_window
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock
      (Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁)
      (nativeTableWords ((located₁).raw.reserve ceiling₁) (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    cal.frozenInverseWindow grid qpos position chart reader chargeFit (readings run.val.2.2) := by
  classical
  let actual := wired₁
  let chosen := located₁
  let emitter := (emission₁ actual)
  let shape := (cal.frozenPacketInputs grid position) grid.sites_pos
  let size := shape.2.1
  let tags := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let fresh := (initial₁).next+7*(dir₁).candidates
  let dest := Allocation.dest fresh cap₁ ceiling₁ chosen.outputs w₁
  let ctrl : Fin 37 → Fin (2^w₁) := fun i => Fin.ofNat _ (emitter.task.controls i.val)
  let banks := emitter.task.cube.cellWriter (initial₁).frame
    (controlsBase dest ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
      (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁ ((R₁+1)*tiles)) 0
  have sizeFit := size.2.2.2.2.2
  have room := size.2.2.2.2.1
  have extend := size.2.2.2.1
  have inputs := cal.frozenPacketInputs grid position grid.sites_pos
  dsimp only at inputs
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at inputs
  have dims := inputs.2.2.2.2.choose_spec.choose_spec
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,wide,_⟩ :=
    (cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit values history).down
  have late := cal.frozenSites_table grid qpos position chart reader chargeFit
  have native := (reserved_semantics hist₁ readOrder fit₁ emitter.emitter x₁ ceiling₁ (((code₁ values) history).val)).2
  have exactWords : nativeTableWords (chosen.raw.reserve ceiling₁) (((code₁ values) history).val)=
      emittedWords hist₁ readOrder fit₁ emitter.emitter x₁ (((code₁ values) history).val) := by
    change nativeTableWords ((located₁).raw.reserve ceiling₁) _=_
    rw [late.2.2.2]
    exact native
  rw [exactWords] at paths
  have image := (plan₁).frozen_bundle_descriptor_inverse tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁ wr₁ hm num₁ widths₁ slots₁ fit₁ actual grid.count owners sizeFit
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) room)) grid.block_pos (grid.block_le.trans_eq grid.link_eq) extend
    history dir₁ grid.sites_pos Fintype.card_pos extend emitter.task.cube.cellBank emitter.task.cube.cellStride
    emitter.task.p.privateGap description (Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    w₁ ctrl tags.1 tags.2 extend dims.1 room inputs.2.2.1 dims.2.2.1 dest (header*logWidth r₁ (l+1)) banks
    (BundleSort.markedDepth (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁)
    (cal.frozenWitness.frozenBundleShapes position ((fan S)^T₁) copies₁) rfl wide le_rfl paths run
  intro team frame offsets live ports rows
  have startEq : (located₁).directories.sorted=sortedBase₁ := image.2.1
  have padEq : (located₁).directories.padded=2^(tpl₁).chunkDepth := image.2.2.1
  have stopsEq : (located₁).directories.stops=cells₁+1+(Schema.coords (tpl₁).chunkLabels.length).length := by
    rw [Schema.coords_length]
    rfl
  have protectedEnd : dest+(located₁).outputs≤(task₁).cube.header.header := by
    change dest+(located₁).outputs≤dest+(located₁).outputs+_+_
    omega
  exact ⟨startEq,padEq,stopsEq,image.2.2.2.2.trans protectedEnd,image.1⟩

/-- The selected frozen public packet, all numerical marker bounds, and
the strict order on the two operands read by its true native task. -/
def SignedCalendarAt.frozenIssuedMarkers
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) (ram : ℕ → ℕ) : Prop :=
  cal.frozenPacketImage grid qpos position chart reader chargeFit values history ram ∧
  cal.frozenInverseWindow grid qpos position chart reader chargeFit ram ∧
  ∀ team frame offsets live ports,
    let rows := (task₁).controlRows team frame offsets controlBase₁ live ports
    DescriptorRanks (cells₁+1) rows.stops (Nat.clog 2 rows.padded) rows.sorted ram

/-- All descriptor operands required by issuance, read on this one
geometry return of the chosen public history. -/
theorem SignedCalendarAt.frozenSites_issued_marker_output
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock
      (Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁)
      (nativeTableWords ((located₁).raw.reserve ceiling₁) (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history (readings run.val.2.2) := by
  obtain ⟨image,ranks⟩ := cal.frozenSites_prepared_output grid qpos position chart reader chargeFit values history paths run
  have window := cal.frozenSites_inverse_window grid qpos position chart reader chargeFit values history paths run
  refine ⟨image,window,?_⟩
  intro team frame offsets live ports rows
  obtain ⟨sorted,padded,stops,_,_⟩ := window team frame offsets live ports
  rw [sorted,padded,stops,Nat.clog_pow 2 (tpl₁).chunkDepth (by decide)]
  exact ranks.toDescriptorRanks

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedRankInputs
section
/-! # Descriptor reads on the attained public history -/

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


open CellPacketGeometry.History.Native

/-- The six register and memory facts consumed by the native report scanner
on this history and this geometry return. -/
def SignedCalendarAt.frozenIssuedRankInputs
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (ram : ℕ → ℕ) : Prop :=
  let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history
  let ptr := fun i : Fin J₁ => (Sum.inl (Sum.inr i) : (tpl₁).Fields)
  ∀ team frame offsets live ports,
    let rows := (task₁).controlRows team frame offsets controlBase₁ live ports
    rows.sorted=sortedBase₁ ∧ rows.padded=2^(tpl₁).chunkDepth ∧
      rows.stops=(task₁).cube.cells+1+(Schema.coords (dir.referenceRows ptr).length).length ∧
      sortedBase₁+2*(2^(tpl₁).chunkDepth)≤(task₁).cube.header.header ∧
      (∀ j : Fin (2^(tpl₁).chunkDepth), ram (sortedBase₁+(2^(tpl₁).chunkDepth+j.val))<2^(tpl₁).chunkDepth) ∧
      DescriptorRanks ((task₁).cube.cells+1) rows.stops (tpl₁).chunkDepth rows.sorted ram

/-- Read the sorted base, padded span, stop count, inverse ranks and their
strict order from the one emitted directory on the original machine. -/
theorem SignedCalendarAt.frozenIssuedRankInputs_of_markers
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {ram : ℕ → ℕ}
    (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history ram) :
    cal.frozenIssuedRankInputs grid qpos position chart reader chargeFit values history ram := by
  unfold SignedCalendarAt.frozenIssuedRankInputs
  intro dir ptr team frame offsets live ports rows
  obtain ⟨sorted,padded,_,fits,ranks⟩ := marked.2.1 team frame offsets live ports
  have stops := cal.frozenIssuedDirectory_stops grid qpos position chart reader chargeFit values history ptr
    team frame offsets live ports
  have ordered := marked.2.2 team frame offsets live ports
  change DescriptorRanks (cells₁+1) rows.stops (Nat.clog 2 rows.padded) rows.sorted ram at ordered
  change rows.sorted=sortedBase₁ at sorted
  change rows.padded=2^(tpl₁).chunkDepth at padded
  change rows.sorted+2*rows.padded≤(task₁).cube.header.header at fits
  change ∀ j : Fin rows.padded, ram (rows.sorted+(rows.padded+j.val))<rows.padded at ranks
  rw [padded,Nat.clog_pow 2 (tpl₁).chunkDepth (by decide)] at ordered
  rw [sorted,padded] at fits ranks
  have cells : (task₁).cube.cells=cells₁ := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁) = _
    rw [grid.depth_eq]
  rw [cells]
  exact ⟨sorted,padded,stops,fits,ranks,ordered⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReportMarkerRoom
section
/-! # Physical descriptor allocation on the original deployment -/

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



/-- The complete descriptor banks fit before the original emitted packet ends.
Identifies the native source bounds at the concrete installed task. -/
theorem SignedCalendarAt.frozenReportMarkerRoom :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let column := 2^(tpl₁).publicDepth+2^(tpl₁).publicDepth
    let ctl := controlsBase dest₁ task.cube.cables task.cube.cells J₁ live₁
    (initial₁).frame+112 ≤ fresh₁ ∧ task.cube.cells≤task.p.report.cells ∧
    task.cube.cables*3+(count task.cube.cables task.cube.cells J₁ live₁+
      ((task.cube.cells+(J₁+task.cube.cells))+(37+(column+2*task.p.padded)))) ≤ (located₁).outputs ∧
    task.cube.header.header=Allocation.stop fresh₁ cap₁ ceiling₁ (located₁).outputs w₁ w₁ ∧
    task.p.sorted=ctl+37+column ∧ task.p.padded=2^(tpl₁).chunkDepth := by
  intro task column ctl
  have cells : task.cube.cells=cells₁ := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁) = _
    rw [grid.depth_eq]
  have edges : task.cube.cables=cables₁ := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _) = _
    rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
    rfl
  have sorted : task.p.sorted=sortedBase₁ := rfl
  have padded : task.p.padded=2^(tpl₁).chunkDepth := rfl
  have tags := cal.frozenPacketTags grid position
  have outputs := cal.frozenPacketOutputs grid qpos position chart reader chargeFit tags.1 tags.2
  have low : (initial₁).frame+112 ≤ fresh₁ := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  refine ⟨low,le_rfl,?_,rfl,?_,padded⟩
  · rw [cells,edges,padded,outputs]
    dsimp only [column,signedGridOutputCount,Total]
    rw [two_mul (2^(tpl₁).chunkDepth)]
    exact Nat.le_add_right _ _
  · dsimp only [ctl,column]
    rw [cells,edges,sorted]
    rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedDirectoryWidth
section
/-! # The issued physical directory's exact enriched private dimension -/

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

set_option maxRecDepth 8500 in
set_option maxHeartbeats 14000000 in
/-- The emitted physical width in the selected signed directory is the
number of original private input coordinates of the enriched core cell,
including all of its retained and newly created site programs. -/
theorem SignedCalendarAt.frozenIssuedDirectory_width (values : matrices) (hist : histAt(values)) (c : Fin rowCount₁) :
    let N := EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count (plan₁).compiled.machine (leafAt(values)) rfl hist
    let core := coreAt(values,hist)
    (cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values hist).privateWires c.castSucc =
      Packing.CellAddresses.externalBase N core.cell c (placedSize N core.programs) := by
  intro N core
  let x := fun _ : Unit => false
  let size := (cal.frozenPacketInputs grid position grid.sites_pos).2.1
  let tags := cal.frozenPacketTags grid position
  let sourceBounds := grid.source_bounds
  let seedRoom := cal.seed.choose_spec.choose_spec
  have installed := ((plan₁).frozen_leaf_installed tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x).trans
    (SewnTape.native_grid_installed order₁ position prog₁ P₁ selectedSites (geo₁).fits)
  obtain ⟨sizeFit,countRoom,_⟩ := (cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit values hist).down
  exact (plan₁).frozen_enriched_directory_width tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x
    wr₁ hm seeds num₁ widths₁ slots₁ fit₁ wired₁ grid.count number₁ size.2.2.2.2.2
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self rowCount₁) size.2.2.2.2.1)) grid.block_pos
    (grid.block_le.trans_eq grid.link_eq) sourceBounds.1 size.2.2.2.1 sourceBounds.2 seedRoom.2.2.2.1
    hist dir₁ grid.sites_pos Fintype.card_pos (packetTask₁).cube.cellBank (packetTask₁).cube.cellStride
    (packetTask₁).p.privateGap description hookCount₁ w₁ tags.1 tags.2 installed sizeFit c (countRoom c)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSparsePlacementEvidence
section
/-! # Physical source placement retained on the original selected history -/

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
local notation3 (prettyPrint := false) "storedDirectory(" vs ")" => fun f : parsed(vs) =>
  cal.frozenIssuedDirectory grid qpos position chart reader chargeFit vs f.2.1

set_option cleanup.letToHave false in
/-- The original report packet's placement and exact logical sparse source
on one native team, indexed by the physical bare prefix and the actual
history of the frozen reader. -/
noncomputable def SignedCalendarAt.frozenSparseKeep (values : matrices)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    type_of% (PinStart.savedPlacementAt (storedDirectory(values)) (cube.cubeID paid) (startAt(j))) :=
  PinStart.savedPlacementAt (storedDirectory(values)) (cube.cubeID paid) (startAt(j))

set_option cleanup.letToHave false in
/-- The original report packet's placement and exact logical sparse source
on every native team, indexed by the physical bare prefix and the actual
history of the frozen reader. -/
noncomputable def SignedCalendarAt.frozenSparseSaved (values : matrices)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    type_of% (PinStart.savedPlacements (storedDirectory(values)) (cube.cubeID paid) (startAt(j))) :=
  PinStart.savedPlacements (storedDirectory(values)) (cube.cubeID paid) (startAt(j))

end Diagonal

end BorderVNP
end Computability
end OAI
end
