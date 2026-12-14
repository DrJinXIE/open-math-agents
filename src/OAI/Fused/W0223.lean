-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0195
import OAI.Fused.W0203
import OAI.Fused.W0211
import OAI.Fused.W0206
import OAI.Fused.W0210
import OAI.Fused.W0164
import OAI.Fused.W0215
import OAI.Fused.W0205
import OAI.Fused.W0213
import OAI.Fused.W0201
import OAI.Fused.W0131
import OAI.Fused.W0132
import OAI.Fused.W0209
import OAI.Fused.W0214
import OAI.Fused.W0147

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportObservation
section
/-! # The original report cut on the admitted calendar route

The checked calendar routing map fixes the history, private source and table
indices. We instantiate the admitted-frame cut with that map's literal
arguments. In particular each recovered report and each row-range check comes
from the same routed input. Keeping the shared arguments also avoids expanding
the entire frozen decoder at each application of the observer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open TeamContraction TeamContraction.ProcessorSlots PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

/-- Pair each argument of the admitted route with its original binder. The
route is applied to two extra arguments, its selected frames and row checks. -/
private def actualArgs (c : Expr) : MetaM (Array (Name × Expr)) := do
  let some n := c.getAppFn.constName? | throwError "expected a calibration declaration"
  let mut t := (← getConstInfo n).type
  let mut xs := #[]
  for x in c.getAppArgs do
    if !t.isForall then break
    xs := xs.push (t.bindingName!,x)
    t := t.bindingBody!.instantiate1 x
  return xs

private def param (args : Array (Name × Expr)) (key : Name) : MetaM Expr := do
  let some a := args.toList.lookup key | throwError "missing {key}"
  return a

private def calApp (p : Expr) (n : Name) : MetaM Expr := do
  let some a ← whnfUntil p n | throwError "expected {n}"
  return a

private def cutoff (args : Array (Name × Expr)) (key : Name) : MetaM (Array Expr) := do
  let some ix := args.findIdx? (fun a => a.1 == key) | throwError "missing endpoint {key}"
  return (args.extract 0 (ix+1)).map Prod.snd

/-- Both the startup frame and the physical output origin are constant on
the physical team index. -/
private def constantBody (fn : Expr) : MetaM Expr := do
  lambdaTelescope (← instantiateMVars fn) fun _ body => pure body

/-- Recover the numerical model from the existing admitted implementation.
The final input binders of the calendar route are the raw pin, history and
subtotal. The observed theorem also takes the route, proposal and team. -/
private def buildFrozenCut : TermElabM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType route) fun xs _ => do
    let calWidth ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
    let some ix := calWidth | throwError "missing matrices"
    let external := xs.extract (xs.size-3) xs.size
    let original := xs.extract 0 (xs.size-3)
    let cargs := xs.extract 0 ix
    let applied ← calApp (mkAppN route xs) ``signedAdmittedRouting
    let args ← actualArgs applied
    let point := applied.getAppArgs
    -- These are the actual arguments of the returned admitted preparation.
    let frames := point[point.size-2]!
    let passed := point.back!
    let fArgs ← actualArgs (← calApp (← inferType frames) ``AdmittedPinnedFrames)
    let align := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_frames) cargs
    let frameBase ← constantBody (← inferType align).getAppArgs.back!
    let outputBase ← constantBody (← param args `origin)
    let get := param args
    let lam := mkLambdaFVars external
    let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
      ((xs.extract 0 (ix+1)).push (← get `readerPin))
    let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) cargs
    let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
    let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
    let room := mkApp (mkConst ``Nat.le_refl) burst
    -- The honest broadcast lemma takes the history just after its lower
    -- bound hypothesis. All remaining static arguments agree with the route.
    let mut hs := (← cutoff args `hp).push external[1]!
    let bound ← cutoff args `profileBits
    let hp ← cutoff args `hp
    hs := hs ++ bound.extract hp.size bound.size
    let honest := mkAppN (← mkConstWithLevelParams ``signedBroadcastAllowed_honest) (hs.push (← get `admitted))
    let mid ← #[`clockWidth,`tallyWidth,`pub,`reg,`args,`readerPin,`layout,`fixed,`hw,`agreeWidth,`base,`hdr,`room,`enc,`B₀].mapM (fun k => liftM (get k))
    -- Reuse the actual frames and their survived checks at every original
    -- pin, decoded history and subtotal before supplying the measured clock.
    let inputs := bound ++ #[frameBase,outputBase,← get `frame] ++ mid ++
      #[← lam (← param fArgs `allowed),← lam (← get `template),← lam (← get `entries),
        ← lam frames,← lam passed,← lam honest,decoder,limit,burst,room]
    let partialRead := mkAppN (← mkConstWithLevelParams ``signedAdmittedCutAtOriginalFrame) inputs
    forallBoundedTelescope (← inferType partialRead) (some 1) fun next _ => do
      let reader := mkAppN partialRead (next.push align)
      forallTelescope (← inferType reader) fun point' _ => do
        let read := mkAppN reader point'
        let ty ← inferType read
        let down := mkApp2 (mkConst ``PLift.down [Level.zero]) ty.getAppArgs.back! read
        mkLambdaFVars (original ++ next ++ point') down

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let proof ← buildFrozenCut
  let type ← inferType proof
  -- Give the complete quantified statement a name. This keeps the theorem
  -- signature small while its proposition unfolds to the original cut.
  let claim := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalReportObservation
  addDecl (.defnDecl {
    name := claim
    levelParams := []
    type := mkSort .zero
    value := type
    hints := .abbrev
    safety := .safe })
  addDocStringCore claim "The original admitted route has a physical scanner cut at every calendar input, private report, subtotal and team."
  let n := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenOriginalReportObservation
  addDecl (.thmDecl { name:=n, levelParams:=[], type:=mkConst claim, value:=proof })
  addDocStringCore n "The original team report scanner has a physical cursor, descriptor, and argument cut for each admitted calendar route and proposed source assignment."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalChart
section
/-! # The original report chart on each deployed calendar team -/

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
set_option maxHeartbeats 3500000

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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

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
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

open DiagonalTallyAllocation Packing.RoutingOutputs CellMacro.Generator

local notation3 (prettyPrint := false) "frame₁" => fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val
local notation3 (prettyPrint := false) "nativeLayout" =>
  SeedPlan.signedNativeReportLayouts (S:=S) (R:=R₁) (r:=r₁) (link:=ℓ₁) (k:=l) (d:=d₁)
    (a:=extra₁) (T:=T₁) (header:=header) (cells:=Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
    prog₁ cube scales.α ξ₁ (selectedTask).p arenaBase cap₁ frame₁ (fun _ => origin₁)
local notation3 (prettyPrint := false) "control₁" => controlsBase origin₁ (selectedTask).cube.cables
  (selectedTask).cube.cells (dir₁).entries ((R₁+1)*tiles)

/-- The report directory selected for each team's original data uses the
task that was actually installed on the calendar. In particular its
control address counts all the physical cables, cells and live ports. -/
theorem SignedCalendarAt.frozenOriginalReportLayout (u : Fin (R₁+1)) :
    (nativeLayout) u = reportLayout (selectedTask).before (selectedTask).after (frame₁ u) control₁
      (selectedTask).p.parameters (selectedTask).p.siteWidth (selectedTask).p.bodyCap (selectedTask).cube.stop := by
  let chartAt (t : SignedTaskArena.Layout) := reportLayout t.before t.after (frame₁ u)
    (controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((R₁+1)*tiles))
    t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
  have same := (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit)
  exact congrArg chartAt same

/-- On the original team's positive boot this is the actual scanner's report
chart with its saved public operand and physical control base. -/
theorem SignedCalendarAt.frozenOriginalReportLayout_on_boot (u : Fin (R₁+1)) :
    let T := selectedSites
    let P := (signedProgram (cube.cubeID paid)).program
    let G := wiringWith prog₁ P T pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
    ∀ {gen : Fragment IO} {args : Fin (R₁+1) → UnitAddresses} {pin : Fin pins₁ → Bool}
      {ext : Exterior R₁ r₁ ℓ₁ → Bool} (B : BootedPinStart gen G T.publicWords T.registers args pin ext u),
      (nativeLayout) u = reportLayout (selectedTask).before (selectedTask).after (B.start.pub 0).val control₁
        (selectedTask).p.parameters (selectedTask).p.siteWidth (selectedTask).p.bodyCap (selectedTask).cube.stop := by
  intro T P G gen args pin ext B
  exact cal.frozenOriginalReportLayout grid qpos position chart reader chargeFit u

local notation3 (prettyPrint := false) "planner" =>
  cal.frozenPlannerTask grid qpos position chart reader chargeFit

/-- The same native chart stated directly for the task that consumes the
original funded emission, with its planner control pointer. -/
theorem SignedCalendarAt.frozenOriginalPlannerLayout_on_boot (u : Fin (R₁+1)) :
    let T := selectedSites
    let P := (signedProgram (cube.cubeID paid)).program
    let G := wiringWith prog₁ P T pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
    ∀ {gen : Fragment IO} {args : Fin (R₁+1) → UnitAddresses} {pin : Fin pins₁ → Bool}
      {ext : Exterior R₁ r₁ ℓ₁ → Bool} (B : BootedPinStart gen G T.publicWords T.registers args pin ext u),
      (nativeLayout) u = reportLayout (planner).before (planner).after (B.start.pub 0).val (controlsBase origin₁ (planner).cube.cables (planner).cube.cells (dir₁).entries ((R₁+1)*tiles))
        (planner).p.parameters (planner).p.siteWidth (planner).p.bodyCap (planner).cube.stop := by
  intro T P G gen args pin ext B
  let chartAt (t : SignedTaskArena.Layout) := reportLayout t.before t.after (B.start.pub 0).val
    (controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((R₁+1)*tiles))
    t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
  have same := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  exact (cal.frozenOriginalReportLayout_on_boot grid qpos position chart reader chargeFit u B).trans
    (congrArg chartAt same)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedSourceChart
section
/-! # The original funded report chart at the issued argument address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open Packing.RoutingOutputs

private theorem controlOfNetwork (installed planner : Layout) (cells cables origin entries ports : ℕ)
    (same : installed.withNetwork cells cables=planner) :
    controlsBase origin planner.cube.cables planner.cube.cells entries ports =
      controlsBase origin cables cells entries ports := by
  subst planner
  rfl

private theorem changeChartControl (pre : BeforeTasks) (post : AfterTasks)
    (frame control issued h H body zeroAddr : ℕ) (original : ReportLayout)
    (same : control=issued) (chart : original=reportLayout pre post frame control h H body zeroAddr) :
    original=reportLayout pre post frame issued h H body zeroAddr := by
  subst issued
  exact chart

private def applied (x : Expr) (head : Name) : MetaM Expr := do
  let some app ← whnfUntil x head | throwError "expected {head} in the funded chart"
  return app

/-- The existing boot theorem records the original chart and native control word.
Read its actual operands and transport only the cable and cell counts of that word. -/
private def chartAtIssuedControl : MetaM Expr := do
  let boot ← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalPlannerLayout_on_boot
  forallTelescopeReducing (← inferType boot) fun xs result => do
    let some cut ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `chargeFit)
      | throwError "expected the calibrated reader before the chosen team"
    let shape := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask_eq) (xs.extract 0 (cut+1))
    let geometry := (← applied (← inferType shape) ``Eq).getAppArgs
    let network := (← applied geometry[1]! ``Layout.withNetwork).getAppArgs
    let sides := (← applied result ``Eq).getAppArgs
    let chart := (← applied sides[2]! ``reportLayout).getAppArgs
    let pointer := (← applied chart[3]! ``controlsBase).getAppArgs
    let move := mkAppN (← mkConstWithLevelParams ``controlOfNetwork)
      #[network[0]!,geometry[2]!,network[1]!,network[2]!,pointer[0]!,pointer[3]!,pointer[4]!,shape]
    let target := mkAppN (mkConst ``controlsBase)
      #[pointer[0]!,network[2]!,network[1]!,pointer[3]!,pointer[4]!]
    let proof := mkAppN (← mkConstWithLevelParams ``changeChartControl)
      (chart.extract 0 4 ++ #[target] ++ chart.extract 4 chart.size ++ #[sides[1]!,move,mkAppN boot xs])
    mkLambdaFVars xs proof

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

local elab "fundedSourceChart%" : term => do inferType (← chartAtIssuedControl)

/-- The emitted report chart at all original calibration parameters and startup states. -/
abbrev SignedCalendarAt.FundedChartAtIssuedControl : Prop := fundedSourceChart%

/-- At each actual team boot, the recorded report layout uses the issued control
pointer for the published cable and cell counts of that same planner. -/
theorem SignedCalendarAt.frozenFundedLayoutAtIssuedControl : SignedCalendarAt.FundedChartAtIssuedControl := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← chartAtIssuedControl)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalPrefixRuns
section
/-! # Original prefix runs on the actual booted frozen-calendar column -/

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

/-- Retain the inferred type of the full source run together with its value.
The public team may later have a dependent continuation type. -/
private noncomputable def preparedRun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : ∀ x u, ((teams x u).pub 0).val = (initial₁).frame) :
    (A : Type 1) × A :=
  let run := cal.issuedOriginalPrefixRunsOnTeams grid qpos position chart reader chargeFit values teams stable
  ⟨_, run⟩

private noncomputable def originalTeamRunRequest
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {Next X₀ : Type} (teams : Next → X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : PositiveTeam.HasPublicFrame teams (initial₁).frame) :
    (next : Next) → (preparedRun cal grid qpos position chart reader chargeFit values
      (teams next) (stable next)).1 :=
  fun next => (preparedRun cal grid qpos position chart reader chargeFit values
    (teams next) (stable next)).2

set_option cleanup.letToHave false in
/-- The local report runs use exactly the public words of the chosen frozen
boot. The private run, ordered ownership and original route are those of the
given prepared source on that boot. -/
noncomputable def SignedCalendarAt.issuedOriginalPrefixRuns
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :=
  let teams := cal.frozenPrefixTeams grid qpos position chart reader chargeFit j
  let stable := cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit j
  originalTeamRunRequest cal grid qpos position chart reader chargeFit values teams stable

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalCableCapacity
section
/-! # The capacity of the original calendar cables on the installed packet layout -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
local notation "grid" => oper.grid
variable (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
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

open CellMacro.Generator RoutingISA.CompactMachine

open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ (oper.grid).count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "params₁" => (⟨R₁,r₁,(wired₁).program.length+(cutWidth (l+1)+extra₁),ℓ₁,
  GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "valid₁" => (⟨(oper.grid).block_pos,(oper.grid).block_le.trans_eq (oper.grid).link_eq,
  gridRoom wired₁ Fintype.card_pos⟩ : (params₁).Valid)
local notation3 (prettyPrint := false) "edgesAt[" v "," h "]" => mergedEdges params₁ valid₁ ((stageAt[v,h]).rows.edge)
local notation3 (prettyPrint := false) "portsAt" => (finProdFinEquiv : FreeBlock R₁ tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
open RoutingISA.Evaluator.ScheduleClock
open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.MeanChoice _root_.OAI.Computability.BorderVNP.Cube.LabelIndex

attribute [local irreducible] stretch Nat.clog logWidth prefixCapacity Fintype.equivFin
  UniversalMachine.programPrefix FieldProcessor.freeWidth
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000
set_option cleanup.letToHave false

private def capacityReceipt {P : Prop} (h : P) : PSigma fun q : Prop => q := ⟨P,h⟩

private noncomputable def actualCableCapacity
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (hist : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) : PSigma fun q : Prop => q :=
  let ord₀ := NativeDemands.cableOrder (netAt[values,hist]) (cellsAt[values,hist]) (edgesAt[values,hist])
  capacityReceipt <| cal.frozenSites_meanPairCapacityForOrder grid position values hist
    free₁ (planner).p.privateGap ord₀

/-- The sum of the crossing cable widths at each ordered pair of actual cell
labels fits the installed packet blocks. The network, field bits, row sizes,
private gap and cable numbering are those used by this calendar. -/
theorem SignedCalendarAt.originalArgumentPairBound
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (hist : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) :
    (actualCableCapacity cal oper qpos position chart reader chargeFit values hist).1 :=
  (actualCableCapacity cal oper qpos position chart reader chargeFit values hist).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedTeams
section
/-! # Guarded completion for the issued teams at a fixed calendar frame -/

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
local notation3 (prettyPrint := false) "params₁" => (selectedTask).p
local notation3 (prettyPrint := false) "seeds₁" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val

open CellMacro.Generator DiagonalTallyCellReports BorderVNP.Cube.Physical.NativeAssignments
attribute [local irreducible] CoreDirectory.preparedRoutedRows SeedPlan.SubstantiatedRequest

/-- Recover the particular candidate indexed by a proof about its issued rows. -/
private abbrev candidateOfRows {na nb nl nsym ncode nin nword nt ndigit outWidth : ℕ}
    {id : BorderVNP.Cube.TableEntry na nb nl nsym ncode → ℕ} {gen : Fragment IO}
    {X : UncheckedCandidate id gen nin nword nt ndigit outWidth} {report : Fin nt → ReportLayout}
    {cells : ∀ u,List (AssignedCell (report u))} (_ : X.UsesRows cells) := X

/-- Replace the parameter component after identifying the concrete arena. -/
private theorem withSourceParameters {arena : CubeArena.Layout}
    {id : BorderVNP.Cube.TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ}
    {installed : SignedTaskArena.Layout} {source stored : SignedTaskArena.Parameters}
    (layout : installed=⟨arena,id,stored⟩) (parameters : source=stored) :
    installed=⟨arena,id,source⟩ := by
  cases parameters
  exact layout

local notation3 (prettyPrint := false) "columns" => (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F
local notation3 (prettyPrint := false) "axisCount" => BorderVNP.Cube.alphabet scales.α (l+1)

set_option cleanup.letToHave false in
private noncomputable def originalTeamsCompletions
    (values : columns) (X₀ : Type)
    (teams : X₀ → Fin (R₁+1) → PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (teamFrame : ∀ x u,((teams x u).pub 0).val=(initial₁).frame) : (statement : Prop) ×' statement :=
  let bounds := cal.frozenSpliceBounds grid
  let leaf := (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x₁
  let words := (geoSeed).eval x₁
  let fields := (Boundary.seedBirthPrograms S order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values words).bankFields
  have cover : (CoverScale.sites (Cube D) (d₁+1):ℝ) ≤ r₁*((l+1:ℕ):ℝ)^(9/10:ℝ) := by
    rw [grid.depth_eq]
    exact cal.length.cover.2.2.2.1
  have capBound := (plan₁).frozenLeaf_bankCap tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x₁
  let complete := fun (capacity : ℕ) => (plan₁).substantiatedRequestWithSourceFacts (D:=D) (m:=«m») (e:=paid) (S:=S)
    (R:=R₁) (r:=r₁) («pin»:=budget₁+6) (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (s:=size₁)
    (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
    (copies:=copies₁) (T:=T₁) (header:=header) (order:=order₁) (digits:=w₁)
    (gen:=SparseExterior.driver) (reserve:=cap₁) (groups:=axisCount) (capacity:=capacity)
    cube φ ord chart prog₁ (geo₁).fits W₁ position sites₁ edges₁ ports₁ values words leaf.property
    seeds₁ free₁ grid.count bounds.2.1 scales.α ξ₁ bounds.1 (geo₁).literalSize bounds.2.2 number₁
    (selectedTask).cube (params₁).sourceDirectories (params₁).report.bundles (params₁).report.marked
    (Nat.clog 2 (r₁*(2*l+1)+1)) w₁ (params₁).siteWidth (params₁).bodyCap
    scales b cal.tally rfl rfl rfl rfl rfl fields cover cal.seed.choose_spec.choose_spec.2.2.2.2 capBound le_rfl
  have digitsEq : w₁=b.physical.tally (l+1) :=
    (b.sizes (Nat.succ_pos l)).2.2.1.trans (b.sizes (Nat.succ_pos l)).2.2.2.1.symm
  have layoutEq := withSourceParameters (b.frozenSignedTask_reportLayout cube l size₁ header (initial₁) (dir₁) cap₁ ceiling₁
    (located₁).outputs w₁ (located₁).directories rfl grid.depth_eq.symm rfl rfl number₁)
    (b.frozenSignedTask_sourceParameters cube l size₁ header (initial₁) (dir₁) cap₁ ceiling₁
      (located₁).outputs w₁ (located₁).directories)
  have localScale := grid.issuedReportScale (by omega)
  let originalAt := cal.frozenOriginalFactsOnTeams grid qpos position chart reader chargeFit values teams
  let result := fun prep base ownerTable issued raw h v guard =>
      let received := originalAt prep base ownerTable issued raw h v teamFrame
      let assigned := candidateOfRows received.1
      let hdr := cal.frozenOriginalHeader grid qpos position chart reader chargeFit values h v
      complete _ assigned hdr (fun _ => initial₁) arenaBase cap₁ (initial₁).frame origin₁
        digitsEq hm (stretch_one ..) (grid.block_le.trans_eq grid.link_eq) (cube.scalarDictionary_positive paid)
        (fun z => cube.scalarNumber_le_last paid (.inl z)) (cost:=1) (breadth:=breadth) (exponent:=E+2)
        (steps:=sourcePower) (by rw [one_mul]; exact localScale)
        cal.privateCell cal.sourceDigits rfl raw h ⟨v,guard⟩ received selectedTask layoutEq
  ⟨_,result⟩

/-- On each guarded source from the actual issued producer, the original
per-team rows, preservation of every protected operand, and full original
column sum all belong to the same completion of the installed candidate. -/
theorem SignedCalendarAt.frozenSubstantiatedOfTeams
    (values : columns) (X₀ : Type)
    (teams : X₀ → Fin (R₁+1) → PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (teamFrame : ∀ x u,((teams x u).pub 0).val=(initial₁).frame) :
    (originalTeamsCompletions cal grid qpos position chart reader chargeFit values X₀ teams teamFrame).1 :=
  (originalTeamsCompletions cal grid qpos position chart reader chargeFit values X₀ teams teamFrame).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedRuns
section
/-! # The original guarded completion on the selected calendar column -/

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
local notation "copies₁" => TeamScales.width (l+1) scales.α

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "columns" => (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F

set_option cleanup.letToHave false in
private noncomputable def originalCalendarCompletions
    (values : columns)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) : (statement : Prop) ×' statement :=
  let result := fun next =>
    cal.frozenSubstantiatedOfTeams grid qpos position chart reader chargeFit values _
      (cal.frozenPrefixTeams grid qpos position chart reader chargeFit j next)
      (cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit j next)
  ⟨_,result⟩

/-- On each guarded source from the actual issued producer, the original
per-team rows, preservation of every protected operand, and full original
column sum all belong to the same completion of the installed candidate. -/
theorem SignedCalendarAt.frozenSubstantiatedOfOriginalRuns
    (values : columns)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    (originalCalendarCompletions cal grid qpos position chart reader chargeFit values j).1 :=
  (originalCalendarCompletions cal grid qpos position chart reader chargeFit values j).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalSourceCompletion
section
/-! # Verified source runs on their original frozen prefix -/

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


/-- Both operands have already been elaborated. The kernel verifies the native
run at the protected consumer's original signed term. -/
local elab "applyOriginalRun% " f:ident " to " x:ident : term => do
  return Lean.mkApp (← Lean.Meta.getFVarFromUserName f.getId) (← Lean.Meta.getFVarFromUserName x.getId)

set_option cleanup.letToHave false in
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private noncomputable def chosenSourceCompletion
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) : (P : Prop) ×' P :=
  let run := cal.issuedOriginalPrefixRuns grid qpos position chart reader chargeFit values h
  let finish := cal.frozenSubstantiatedOfOriginalRuns grid qpos position chart reader chargeFit values h
  let joined := fun next prep base ownerTable issued raw hist v guard source =>
    let _validator := finish next prep base ownerTable issued raw hist v guard
    let _returned := run next prep base ownerTable issued raw hist v source
    applyOriginalRun% _validator to _returned
  ⟨_, joined⟩

set_option maxHeartbeats 10000000 in
/-- The original source on a single inverse has its protected terms on that very inverse. -/
theorem SignedCalendarAt.chosenOriginalSourceComplete
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    (chosenSourceCompletion cal grid qpos position chart reader chargeFit values h).1 :=
  (chosenSourceCompletion cal grid qpos position chart reader chargeFit values h).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupHostWords
section
/-! # Word widths of the host on the selected frozen calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit.Fields

variable {s e p cells depth k w : ℕ} {σ : Type*}

/-- The bit width of an owner in this physical field. -/
abbrev ownerWidth (_ : Fields s e p cells depth k w σ) : ℕ := k

/-- The bit width of a cable, auxiliary, or port width in this physical field. -/
abbrev fieldWord (_ : Fields s e p cells depth k w σ) : ℕ := w

end Packing.CellAddressCircuit.Fields

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule TeamScales TeamContraction ProcessorSlots
open VPVNP FieldProcessor RoutingISA GeometryAdvice GeometryFrameEncoding
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 8200
set_option maxHeartbeats 4000000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

/-- The issued geometry's owner and field words fit the native machine. The
original directory and planner arena use the same word for every host index. -/
theorem SignedCalendarAt.frozenLookupHostWordBounds (values : _) (hist : _) :
    let field := (cal.frozenReportGeometry oper.grid qpos position chart reader chargeFit values hist).1
    let w := b.physical.word (l+1)
    let dir := cal.frozenDirectory
    let arena := (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube
    field.ownerWidth ≤ field.fieldWord ∧ field.fieldWord ≤ w ∧ b.physical.teamsPred (l+1)+1 ≤ 2^w ∧
      stretch b.ρ (l+1) ≤ 2^w ∧ dir.fields ≤ 2^w ∧ dir.literal < 2^w ∧
      arena.cells ≤ 2^w ∧ arena.cellStride ≤ 2^w := by
  intro field w dir arena
  have short := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1.2.2.2.1
  have room := cal.frozenArgumentPublicationRoom oper.grid qpos position chart reader chargeFit oper.routing
  have layout := (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)
  obtain ⟨_, _, teams, processors, fields, literal, cells, stride, _, _⟩ := room
  exact ⟨short, le_rfl, teams, processors, fields, literal,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) layout) ▸ cells,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride) layout) ▸ stride⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOwnedHostWordsType
section
/-! # Source words on the original calendar's joint host memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

/-- Read the source operand of the installed mixed-memory theorem on its original route
and joint owner return. That operand is independent of the subsequently chosen report. -/
private def ownedHostWordView {α : Type} (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let lift ← mkConstWithLevelParams ``SignedCalendarAt.frozenLiftHostReport
  forallTelescopeReducing (← inferType lift) fun xs _ => do
    let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes
    let some owner := names.idxOf? `owned | throwError "the host lift must receive an original joint return"
    let some host := xs.back? | throwError "the host lift must receive original source words"
    let raw ← inferType host
    let some words ← whnfUntil raw ``ExternalSew.Fragments.SourceWords
      | throwError "expected the native fragment's source words"
    for x in xs.extract (owner+1) xs.size do
      if words.containsFVar x.fvarId! then
        throwError "the joint host reading cannot depend on a later report input"
    k (xs.extract 0 (owner+1)) words

local elab "ownedHostWords%" : term => do
  ownedHostWordView fun inputs words => mkLambdaFVars inputs words

/-- All fragment source bits are present on their original W-selected owners after the
joint host exchange, at the calendar's input, selector and actual owned return. -/
noncomputable abbrev SignedCalendarAt.OwnedHostWords := ownedHostWords%

private def ownedHostWordEquation : MetaM (Expr × Expr) := do
  ownedHostWordView fun inputs words => do
    let lhs := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords) inputs
    return (← mkForallFVars inputs (← mkEq lhs words), ← mkLambdaFVars inputs (← mkEqRefl words))

local elab "ownedHostEquation%" : term => do return (← ownedHostWordEquation).1

/-- The named joint reading uses the original physical state and the native slot coordinates. -/
abbrev SignedCalendarAt.OwnedHostWordIdentity : Prop := ownedHostEquation%

/-- Expand the joint reading to the exact native source operand of the installed report lift. -/
theorem SignedCalendarAt.ownedHostWords_eq : SignedCalendarAt.OwnedHostWordIdentity := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← ownedHostWordEquation).2
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalOwnedHostWords
section
/-! # The joint host reading on every original calendar field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots RoutingISA.Evaluator

private def operandMap (e : Expr) : MetaM (Std.HashMap Name Expr) := do
  let some name := e.getAppFn.constName? | throwError "expected a native routing declaration"
  let args := e.getAppArgs
  forallBoundedTelescope (← getConstInfo name).type (some args.size) fun formals _ => do
    let mut map : Std.HashMap Name Expr := {}
    for formal in formals, arg in args do
      map := map.insert (← formal.fvarId!.getDecl).userName.eraseMacroScopes arg
    return map

private def originalProjection (e : Expr) (field : Nat) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  let some name := ty.getAppFn.constName? | throwError "expected a native field tuple"
  return mkProj name field e

/-- Read the physical start and the entire prefix tuple from the already checked calendar
report family. Its report at one team determines the starting program at that team. -/
private def originalJointSource : MetaM Expr := do
  let .defnInfo registered ← getConstInfo ``SignedCalendarAt.OriginalBareReturnType
    | throwError "expected the original calendar report type"
  forallTelescope registered.value fun xs result => do
    let some bare ← whnfUntil result ``BootedPinStart.BareAssignmentReturns
      | throwError "expected the original field's report rows"
    let inputs ← operandMap bare
    let some lifted ← whnfUntil bare ``PLift | throwError "expected the chronological report family"
    let some valueAt ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "the original report family must specify its source matrices"
    forallBoundedTelescope lifted.appArg! (some 2) fun fu report => do
      let f := fu[0]!
      let u := fu[1]!
      let source := match report.consumeMData with
        | .letE _ _ val body _ => body.instantiate1 val
        | other => other
      let some tuple := source.find? (fun e =>
          e.isAppOf ``BootedPinStart.routedBareTuple && e.containsFVar f.fvarId!)
        | throwError "the acquired report must visit the original routed tuple"
      let some start := source.find? (fun e =>
          e.isAppOf ``BootedPinStart.start && e.containsFVar u.fvarId! && e.containsFVar f.fvarId!)
        | throwError "the acquired report must have the original team's native start"
      let starts ← mkLambdaFVars #[u] start
      let active ← originalProjection tuple 1
      let ctor := ``PinStart.ownedVisits
      let owned ← forallTelescope (← getConstInfo ctor).type fun binders _ => do
        let args ← binders.mapM fun x => do
          let k := (← x.fvarId!.getDecl).userName.eraseMacroScopes
          if k == `S then return starts
          if k == `p then return active
          let some a := inputs.get? k | throwError "missing native owner argument {k}"
          return a
        return mkAppN (← mkConstWithLevelParams ctor) args
      let pin ← originalProjection f 0
      let rest ← originalProjection f 1
      let history ← originalProjection rest 0
      let route ← originalProjection (← originalProjection (← originalProjection rest 1) 0) 0
      let fixedArgs := xs.extract 0 (valueAt+1)
      let words := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords)
        (fixedArgs ++ #[history,route,pin,owned])
      let family ← mkLambdaFVars xs (← mkForallFVars #[f] words)
      if family.hasFVar then throwError "the original joint source must be independent of the chosen report team"
      return family

local elab "originalJointSource%" : term => originalJointSource

/-- The original joint host state on each full field contains its W-selected source bits. -/
noncomputable abbrev SignedCalendarAt.OriginalOwnedHostWords := originalJointSource%

end Diagonal

end BorderVNP
end Computability
end OAI
end
