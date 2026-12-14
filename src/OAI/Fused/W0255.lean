-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0167
import OAI.Fused.W0248b
import OAI.Fused.W0253
import OAI.Fused.W0251
import OAI.Fused.W0189
import OAI.Fused.W0178
import OAI.Fused.W0252p1b
import OAI.Computability.BorderVNP.DiagonalCalendarMarkedArgumentInput
import OAI.Fused.W0032
import OAI.Fused.W0177
import OAI.Fused.W0175
import OAI.Computability.BorderVNP.DiagonalSelectedCalendarObservation
import OAI.Fused.W0165
import OAI.Fused.W0226
import OAI.Fused.W0250
import OAI.Fused.W0044
import OAI.Fused.W0211
import OAI.Fused.W0221
import OAI.Fused.W0231p0
import OAI.Fused.W0222
import OAI.Fused.W0203
import OAI.Fused.W0161
import OAI.Fused.W0166

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupBundleDelivery
section
/-! # Delivery to original rows on each returning lookup site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA
open Lean Meta Elab Term

private theorem atRegisteredOriginalOwner {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (receipt : OriginalReportDelivery t dir N cell hosts owner issued report packets)
    (registered : ℕ → Fin teams) (same : owner = registered) :
    OriginalReportDelivery t dir N cell hosts registered issued report packets := by
  cases same
  exact receipt

universe u

private theorem registeredOwnersAgree {A : Sort u} (left common right : A)
    (written : left = common) (retained : right = common) : left = right :=
  written.trans retained.symm

private def selectedOwnerProof (owner : Expr) : MetaM Expr := do
  let some native ← whnfUntil owner ``PreparationFrame.cellOwner |
    throwError "expected the selected frame's owner table"
  let some frame ← whnfUntil native.getAppArgs.back! ``PreparationFrame.SelectedLookupSites.installedFrame |
    throwError "expected the installed native frame"
  let selection := frame.getAppArgs.back!
  mkProjection (← mkProjection selection `projection) `owned

/-- Use both selected native frames' recorded owner equations, in their original
registrations. This does not compare the two presentations of an entire frame. -/
private def recordedOwnerEquality (left right : Expr) : MetaM Expr := do
  let first ← selectedOwnerProof left
  let second ← selectedOwnerProof right
  let some written ← whnfUntil (← inferType first) ``Eq | throwError "expected the stored source owner equation"
  let some retained ← whnfUntil (← inferType second) ``Eq | throwError "expected the destination owner equation"
  let w := written.getAppArgs
  let r := retained.getAppArgs
  return mkAppN (mkConst ``registeredOwnersAgree written.getAppFn.constLevels!) #[w[0]!,w[1]!,w[2]!,r[1]!,first,second]

/-- Restate a received report at the exact required owner, using both recorded
owner equations. The equality comes from the two native writers. -/
private def atRecordedReportOwner (original wantedOwner : Expr) : MetaM Expr := do
  let some rows ← whnfUntil (← inferType original) ``OriginalReportDelivery | throwError "expected the received original reports"
  let signature ← getConstInfo ``OriginalReportDelivery
  let index ← forallTelescope signature.type fun binders _ => do
    let names ← binders.mapM fun b => b.fvarId!.getUserName
    let some index := names.idxOf? `owner | throwError "missing report owner"
    return index
  let own ← recordedOwnerEquality rows.getAppArgs[index]! wantedOwner
  return mkAppN (mkConst ``atRegisteredOriginalOwner rows.getAppFn.constLevels!)
    (rows.getAppArgs ++ #[original,wantedOwner,own])

private theorem agreeOnFour {A B C D E : Type} (f g : A → B → C → D → E)
    (a₁ a₂ : A) (b₁ b₂ : B) (c₁ c₂ : C) (d₁ d₂ : D)
    (fn : f=g) (ha : a₁=a₂) (hb : b₁=b₂) (hc : c₁=c₂) (hd : d₁=d₂) :
    f a₁ b₁ c₁ d₁ = g a₂ b₂ c₂ d₂ := by
  cases fn
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

private theorem atOriginalPackets {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (receipt : OriginalReportDelivery t dir N cell hosts owner issued report packets)
    (registered : Fin dir.entries → ReportBundle) (same : ∀ j, packets j=registered j) :
    OriginalReportDelivery t dir N cell hosts owner issued report registered := by
  cases funext same
  exact receipt

-- The header uses the native tile, slot, host base and multiplicity. The
-- packet uses that header together with the original body, factors and marks.
private def fourPacketFields (left right : Expr) (first : Option Expr := none) : MetaM Expr := do
  let largs := left.getAppArgs
  let rargs := right.getAppArgs
  let lprefix := mkAppN left.getAppFn (largs.extract 0 (largs.size-4))
  let rprefix := mkAppN right.getAppFn (rargs.extract 0 (rargs.size-4))
  let l := largs.extract (largs.size-4) largs.size
  let r := rargs.extract (rargs.size-4) rargs.size
  let types ← l.mapM inferType
  let mut params := types ++ #[← inferType left,lprefix,rprefix]
  for i in [:4] do params := params ++ #[l[i]!,r[i]!]
  let hs ← l.mapM mkEqRefl
  let equal := match first with | some h => hs.set! 0 h | none => hs
  return mkAppN (mkConst ``agreeOnFour) (params ++ #[← mkEqRefl lprefix] ++ equal)

/-- Change the packet function by proving equality at each original ordinal.
Its calibrated slot and base remain explicit arguments to the header equality. -/
private def atPointwiseOriginalPackets (delivered goal : Expr) : MetaM Expr := do
  let some actual ← whnfUntil (← inferType delivered) ``OriginalReportDelivery | throwError "expected original packet bytes"
  let some needed ← whnfUntil goal ``OriginalReportDelivery | throwError "expected original receiving rows"
  let before := actual.getAppArgs.back!
  let target := needed.getAppArgs.back!
  let pointwise ← forallBoundedTelescope (← inferType target) (some 1) fun ordinals _ => do
    let some lhs ← whnfUntil (mkAppN before ordinals) ``BottomReports.physicalBundle | throwError "expected the native marked packet"
    let some rhs ← whnfUntil (mkAppN target ordinals) ``BottomReports.physicalBundle | throwError "expected the registered marked packet"
    let some oldHeader ← whnfUntil lhs.getAppArgs[0]! ``DeckGrid.WiredWitness.seedUseHeader | throwError "expected the native header"
    let some newHeader ← whnfUntil rhs.getAppArgs[0]! ``DeckGrid.WiredWitness.seedUseHeader | throwError "expected the registered header"
    let header ← fourPacketFields oldHeader newHeader
    let row ← fourPacketFields lhs rhs header
    mkLambdaFVars ordinals row
  return mkAppN (mkConst ``atOriginalPackets actual.getAppFn.constLevels!)
    (actual.getAppArgs ++ #[delivered,target,pointwise])

end TeamContraction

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
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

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

private theorem headerAtOriginal {source frame origin cables cells entries : ℕ} {words : ℕ → ℕ}
    (same : source = frame) (read : Packing.RoutingOutputs.Header frame origin cables cells entries words) :
    Packing.RoutingOutputs.Header source origin cables cells entries words :=
  same.symm ▸ read

open Lean Meta Elab Term in
/-- Read the retained geometric header at the origin of its selected site's public bank. -/
local elab "returnedReplayHeaders%" chosen:term:max recorded:term:max : term => do
  let sites ← elabTerm (← `(originalLookupSites% $chosen)) none
  let geometry ← elabTerm recorded none
  forallBoundedTelescope (← inferType sites) (some 2) fun coords _ => do
    let row := mkAppN geometry coords
    let counts ← mkProjection row `right
    let room ← mkProjection counts `right
    let header ← mkProjection room `right
    let origin ← mkProjection (mkAppN sites coords) `origin
    let read ← mkAppM ``headerAtOriginal #[origin,header]
    mkLambdaFVars coords read

open Lean Meta in
private def reportParameter (application : Expr) (field : Name) : MetaM Expr := do
  let info ← getConstInfo application.getAppFn.constName!
  forallTelescope info.type fun binders _ => do
    let names ← binders.mapM fun b => b.fvarId!.getUserName
    let some index := names.idxOf? field | throwError "missing report parameter {field}"
    return application.getAppArgs[index]!

open Lean Meta in
-- Apply the original-row theorem at the fields of the authentic native receipt.
private def receivedOriginalAt (supply extent receipt goal : Expr) : MetaM Expr := do
  let some physical ← whnfUntil (← inferType receipt) ``ReturnedDelivery
    | throwError "expected the returned receiving banks"
  let some required ← whnfUntil goal ``OriginalReportDelivery
    | throwError "expected the original rows on this replay"
  let supply := mkAppN supply #[← reportParameter physical `L,extent,← reportParameter physical `ext,
    ← reportParameter physical `H,receipt]
  let .forallE _ bankType _ _ ← whnfForall (← inferType supply)
    | throwError "expected the original row's mark bank"
  let bank ← forallBoundedTelescope bankType (some 2) fun indices _ => mkLambdaFVars indices (mkConst ``Bool.false)
  let mut supplied := mkApp2 supply bank (← reportParameter required `report)
  -- The field width and opaque body capacity are the two projections of the installed report layout.
  for _ in [:2] do
    let .forallE _ equality _ _ ← whnfForall (← inferType supplied)
      | throwError "expected a physical report width"
    let some (_,installedWidth,_) := equality.eq? | throwError "expected equality of report widths"
    supplied := mkApp supplied (← mkEqRefl installedWidth)
  let original ← mkProjection supplied `down
  let some rows ← whnfUntil (← inferType original) ``OriginalReportDelivery
    | throwError "expected the received originals at the selected task"
  let material := mkAppN (mkConst ``OriginalReportDelivery.onCube rows.getAppFn.constLevels!) (rows.getAppArgs.push original)
  let marked ← atPointwiseOriginalPackets material required
  atRecordedReportOwner marked (← reportParameter required `owner)

private def keepReplayProof {P : Prop} (proof : P) : PSigma (fun Q : Prop => Q) := ⟨P,proof⟩

open Lean Meta in
private def reportRuleAt (report : Expr) : MetaM Expr := do
  let some stage ← whnfUntil report ``PreparationFrame.ReportTest
    | throwError "expected the selected writer's report predicate"
  return mkAppN (mkConst ``PreparationFrame.bundleDeliveryOnReplay stage.getAppFn.constLevels!) stage.getAppArgs.pop

open Lean Meta Elab Term in
/-- Construct the full original-row callback on the native history quantifiers of the actual publication. -/
local elab "acquiredReplayRows%" stage:term:max original:term:max chosen:term:max : term => do
  let rule ← reportRuleAt (← elabTerm stage none)
  let issuedType ← forallBoundedTelescope (← inferType rule) (some 7) fun premises _ => do
    unless premises.size == 7 do throwError "expected the original report's seven inputs"
    inferType premises.back!
  let supply ← elabTerm original none
  let extent ← elabTerm (← `(originalLookupHeader% $chosen)) none
  forallTelescopeReducing issuedType fun coords required => do
    unless coords.size ≥ 2 do throwError "expected the returned delivery and receiving team"
    let rows ← receivedOriginalAt supply extent coords[coords.size-2]! required
    mkLambdaFVars coords rows

open Lean Meta Elab Term in
/-- The same report rule takes its calibrated headers and received originals directly from this replay. -/
local elab "originalReplayDelivery%" published:term:max cap:term:max opened:term:max owner:term:max
    headerRead:term:max issued:term:max : term => do
  let publication ← elabTerm published none
  let rule ← reportRuleAt (← inferType publication)
  let started := mkApp3 rule publication (← elabTerm cap none) (← elabTerm opened none)
  let .forallE _ addressType _ _ ← whnfForall (← inferType started) | throwError "expected the original host address"
  let some (_,hosts,_) := addressType.eq? | throwError "expected the original host address equality"
  return mkAppN started #[← mkEqRefl hosts,← elabTerm owner none,← elabTerm headerRead none,← elabTerm issued none]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
set_option cleanup.letToHave false in
/-- The routing header at each returned original site of this lookup. -/
private noncomputable def SignedCalendarAt.retainedReplayHeaders
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    : PSigma (fun Q : Prop => Q) :=
  let lookup := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let geometry := cal.frozenLookupFragmentGeometry oper qpos position chart reader chargeFit values h i hist claim raw allowed
  ⟨_, returnedReplayHeaders% lookup geometry⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
set_option cleanup.letToHave false in
/-- The native history's originals at each returned team and every operand of the replay. -/
private noncomputable def SignedCalendarAt.retainedOriginalRows [Fact (8≤header)]
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    : PSigma (fun Q : Prop => Q) :=
  let lookup := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let original := cal.frozenLookupOriginalDelivery oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let stage := cal.LookupBundleDeliveryAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  keepReplayProof (acquiredReplayRows% stage original lookup)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
set_option cleanup.letToHave false in
private noncomputable def SignedCalendarAt.returnedOriginalDeliveryFunction [Fact (8≤header)] :
    PSigma (fun Q : Prop => Q) :=
  let selection := cal.frozenLookupAt oper qpos position chart reader chargeFit
  let retained := cal.retainedReplayHeaders oper qpos position chart reader chargeFit
  let source := cal.retainedOriginalRows oper qpos position chart reader chargeFit
  keepReplayProof <| fun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (capacity : cal.LookupReportCapacityAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opening : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) =>
    let lookup := selection values h i hist claim raw allowed
    let projection := issuedField% projection lookup
    let headers := (retained values h i hist claim raw allowed).2
    let originals := (source values h i hist claim raw allowed).2
    originalReplayDelivery% publication capacity opening (issuedField% owned projection) headers originals

/-- Each original in a visited physical row is delivered at its published slot and
fits the row's signed layout. The proof uses the header on this same replay. -/
theorem SignedCalendarAt.frozenLookupBundleDelivery [Fact (8≤header)] :
    (cal.returnedOriginalDeliveryFunction oper qpos position chart reader chargeFit).1 :=
  (cal.returnedOriginalDeliveryFunction oper qpos position chart reader chargeFit).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupBeforeEmission
section
/-! # The native argument scanner before the returning report emission -/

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
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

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

open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native
open Packing.RoutingOutputs DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

open Lean Meta Elab Term in
/-- Use the report layout and cell banks recorded by this exact seed and allocation. -/
local elab "nativeReturnedReportFrame% " family:term:max seed:term:max alloc:term:max : term => do
  let applyRoom ← elabTerm family none
  let prepared ← elabTerm seed none
  let allocation ← elabTerm alloc none
  let some tape ← whnfUntil (← inferType prepared) ``PreparedReportInput | throwError "expected prepared report RAM"
  let some report ← whnfUntil (← inferType allocation) ``ReportAllocation | throwError "expected the original report layout"
  let indices := report.getAppArgs
  unless indices.size == 6 do throwError "unexpected layout arity {indices.size}"
  let bank := indices[2]!
  let bankPointer ← mkProjection bank `bankStart
  let complete := mkAppN applyRoom #[indices[3]!, indices[4]!, indices[5]!, bank, tape.getAppArgs.back!,
    prepared, allocation, ← mkEqRefl bankPointer]
  return .proj ``And 0 complete

open Lean Meta Elab Term in
/-- Apply the native argument scanner to the reported machine, the issued geometry
and the exact three end-address parameters already measured at that return. -/
local elab "startAtOriginalReport%" initializer:ident "with" "[" terms:term,* "]" : term => do
  let init ← elabTerm (← `(@$initializer)) none
  let arguments ← terms.getElems.mapM fun t => elabTerm t none
  let #[team, marked, report, seed, allocation, geometry, fragment, bounded, cells, cables, rows, limit] := arguments
    | throwError "expected twelve returned report and scanner operands"
  let some ret ← whnfUntil (← inferType report) ``BorderVNP.RoutingISA.Evaluator.Returns | throwError "expected the actual report return"
  let #[_, _, pub, mac, bank, mem] := ret.getAppArgs | throwError "expected the original RAM configuration"
  let some allocatedRows ← whnfUntil (← inferType allocation) ``ReportAllocation
    | throwError "expected the allocated native report"
  let #[_, _, banks, layout, reports, cursor] := allocatedRows.getAppArgs | throwError "expected six report indices"
  let some issued ← whnfUntil (← inferType geometry) ``SignedPrep.IssuedGeometry
    | throwError "expected the actual issued geometry"
  let #[_, _, _, _, _, _, _, _, profileRam, nativeSourceRam, _, _] := issued.getAppArgs
    | throwError "expected the source and reported RAM in the issued geometry"
  let #[_, _, addressOne, addressTwo, addressThree] ← reportedEndAddressOperands limit
    | throwError "expected three end-address parameters"
  let pointer ← mkProjection banks `bankStart
  return mkAppN init #[team, profileRam, marked, pub, mac, bank, mem, report, banks, layout, reports, cursor,
    nativeSourceRam, addressOne, addressTwo, addressThree, seed, allocation, ← mkEqRefl pointer,
    geometry, fragment, bounded, cells, cables, rows, limit]

private def retainReportedArgument (target required : Prop) (onEmission : required → target) :
    PSigma (fun paid : Prop => paid → target) :=
  ⟨required, onEmission⟩

open Lean Meta Elab Term Tactic in
/-- Abstract the final row-emission proof over the state of the original returning report. -/
local elab "retainOriginalReport% " goalType:term " using " steps:tacticSeq : term => do
  let claim ← elabTerm goalType (some (mkSort .zero))
  let initial ← getLCtx
  let assumptionType ← mkFreshExprMVar (mkSort .zero)
  withLocalDeclD `providedInput assumptionType fun provider => do
    let probe ← mkFreshExprSyntheticOpaqueMVar claim
    let [remaining] ← Tactic.run probe.mvarId! (evalTactic steps) | throwError "expected one remaining input"
    remaining.withContext do
      let lctx ← getLCtx
      let mut locals := #[]
      let mut parameters := #[]
      for declaration in lctx do
        if declaration.fvarId == provider.fvarId! || initial.contains declaration.fvarId then continue
        locals := locals.push declaration.toExpr
        if !declaration.isLet then parameters := parameters.push declaration.toExpr
      let target ← instantiateMVars (← remaining.getType)
      let some actual ← whnfUntil target ``CellPacketGeometry.History.Native.ReportArgumentEmission
        | throwError "expected the native report emission"
      let run := (← getLocalDeclFromUserName `run).toExpr
      let emission := (← getLocalDeclFromUserName `emission).toExpr
      unless actual.getAppArgs.contains run && actual.getAppArgs.contains emission do
        throwError "expected the original return and its sparse emission"
      let abstracted ← mkForallFVars locals target (usedOnly := false) (usedLetOnly := false)
      assumptionType.mvarId!.assign abstracted
      remaining.assign (mkAppN provider parameters)
    let proof ← instantiateMVars probe
    let result ← mkLambdaFVars #[provider] proof
    let result ← instantiateMVars result
    if result.hasMVar then throwError "native obligation still contains unresolved metavariables"
    let required ← instantiateMVars assumptionType
    return mkApp3 (Lean.mkConst ``retainReportedArgument) claim required result

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
/-- The reached packet and the original header initialize the native argument scanner once
the private evaluator has paid its emitted rows on that same return. -/
noncomputable def SignedCalendarAt.frozenLookupBeforeEmission [Fact (8≤header)]
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (capacity : cal.LookupReportCapacityAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opening : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    PSigma (fun paid : Prop => paid → cal.LookupReportArgumentsAt oper qpos position chart reader chargeFit
      values h i hist claim raw allowed) := by
  classical
  exact retainOriginalReport%
    (cal.LookupReportArgumentsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) using
    let lookup := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
    let sites := originalLookupSites% lookup
    let frame := originalLookupFrame% lookup
    refine fun operands => ?_
    let z := frame.replay (cal.frozenRouteBlock chart reader chargeFit) operands
    let exterior := z.1
    refine fun histories delivery table records writer states substitution words route result handoff observed => ?_
    let routeState := route.val
    let published := originalReportEvidence% publication at [exterior]
    let budget := originalReportEvidence% capacity at [exterior, routeState]
    have entered := opening operands histories delivery table records writer states substitution words route result handoff observed
    refine fun guard u same advance run seed alloc => ?_
    let site := sites exterior u
    have taskImage := onReturnedCalendar% lookup for SignedCalendarAt.frozenLookupReportTaskImage
      at [operands, u]
    have geom := originalIssuedGeometry% published, entered, u, advance, run, alloc, seed, taskImage
    obtain ⟨fr,_,count,_,cells,cables,_,_,sg⟩ := nativeReturnedReportFrame%
      (onReturnedCalendar% lookup for SignedCalendarAt.frozenLookupReportFragmentRoom
        at [publication, capacity, opening, operands, histories, delivery, table, records, writer, states,
          substitution, words, route, result, handoff, observed, u, advance, run]) seed alloc
    have bounded : fr.layout.count≤(planner₁).cube.maxRows :=
      count.le.trans ((Nat.le_add_right ..).trans (issuedField% records (issuedField% input site)))
    have marked := (onReturnedCalendar% lookup for SignedCalendarAt.frozenLookupReturnedSiteMarkers
      at [operands, u]).1
    have first : readings (result.pub u) 0=((selectedSites).publicWords u 0).val :=
      issuedField% frame (entered.2 u)
    have setup := ((issuedField% space published) u).controls_fit u.val
    let scanner := cal.frozenMarkedArgumentInput oper.grid qpos position chart reader chargeFit oper.funding values hist
    let atReport := startAtOriginalReport% scanner with
      [u, marked, run, same.source_seed seed, same.source_allocation alloc, geom, fr, bounded,
        cells, cables, sg, issuedField% endFit budget]
    apply atReport (by
      rw [first]
      exact setup)
    intro emission firstRun firstBank firstMem
end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupPublication
section
/-! # Geometry and private placement of the selected lookup's actual sites -/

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

local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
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


open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

open Lean Meta Elab Term in
/-- Apply the existing calibrated publication theorem with both genuine selected
memories at the very exteriors and teams in its two pointwise hypotheses. -/
local elab "realPublicationReceipts%" provider:term:max raw:term:max chosen:term:max
    places:term:max readings:term:max : term <= goal => do
  let provider ← elabTerm provider none
  let raw ← elabTerm raw none
  let lookup ← elabTerm chosen none
  let placeData := mkProj ``PSigma 1 (← elabTerm places none)
  let wordData := mkProj ``PSigma 1 (← elabTerm readings none)
  let some selected ← whnfUntil (← inferType lookup) ``PreparationFrame.SelectedLookupSites |
    throwError "expected the genuinely selected lookup"
  let original := mkAppN (Lean.mkConst ``PreparationFrame.SelectedLookupSites.issuingExterior
    selected.getAppFn.constLevels!) (selected.getAppArgs.push lookup)
  let some target ← whnfUntil goal ``SignedCalendarAt.frozenReportTest |
    throwError "expected the reached publication stage"
  let all := target.getAppArgs
  let static := provider.getAppArgs
  let tail := all.extract static.size (all.size-1)
  let (rawIndex,inventory) ← forallBoundedTelescope (← inferType provider) (some tail.size) fun ps _ => do
    let names ← ps.mapM (fun b => b.fvarId!.getUserName)
    let some rawIndex := names.idxOf? `raw | throwError "missing checked broadcast"
    let some inventory := names.idxOf? `I | throwError "missing original inventory"
    pure (rawIndex,inventory)
  let rule := Lean.mkConst ``SignedCalendarAt.frozenSiteReportPublication [← getDecLevel tail[inventory]!]
  let atSites := mkAppN (mkAppN rule static) (tail.set! rawIndex raw)
  let .forallE _ placeType _ _ ← whnfForall (← inferType atSites) | throwError "expected physical placements"
  let place ← forallBoundedTelescope placeType (some 2) fun points _ => do
    unless points.size == 2 do throwError "expected placement site and team"
    mkLambdaFVars points (mkAppN placeData points)
  let used := mkApp atSites place
  let .forallE _ wordType _ _ ← whnfForall (← inferType used) | throwError "expected actual private words"
  let words ← forallBoundedTelescope wordType (some 2) fun points _ => do
    unless points.size == 2 do throwError "expected private word site and team"
    mkLambdaFVars points (mkApp2 wordData (mkApp original points[0]!) points[1]!)
  return mkApp used words

set_option cleanup.letToHave false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
/-- The private-view rows and receiving cells of the selected public lookup
come from its attained native pin return and its actual epoch of placement. -/
theorem SignedCalendarAt.frozenLookupReportPublication
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) :
    cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed := by
  let lookup := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let placed := cal.frozenLookupExpectedPlacements oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let words := cal.frozenLookupPrivateWords oper qpos position chart reader chargeFit values h i hist claim raw allowed
  exact realPublicationReceipts% (cal.frozenSiteReportPublication oper.grid qpos position chart reader chargeFit)
    raw lookup placed words

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReturnedWriterAtExterior
section
/-! # The retained writer on the restored exterior and its observed header -/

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
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

local notation3 (prettyPrint := false) "packet(" vs "," hist ")" =>
  (plan₁).signedPackets oper.grid.count tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 (bounds₁).2.1 number₁ (selectedTask).p.privateGap hist

open VPVNP.BurstRAM RoutingISA.CompactMachine
local notation3 (prettyPrint := false) "wired₁" => CellEntries.SewnTape.wiring prog₁ (geo₁).fits free₁ pins₁
local notation3 (prettyPrint := false) "digits(" bits ")" => ((wired₁).jointGuess (fun u => (addresses u).ibase)
  (fun u => (addresses u).hbase) (fun u => (addresses u).starbase)).symm bits

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private noncomputable def exteriorWriterEvidence
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) : PSigma (fun claim : Prop => claim) :=
  let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
      (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) := ⟨(codec(values)) hist,raw.val,claim⟩
  let shape := frameSelectionLike% (cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
  let writers := cal.publishedWriterForReturnedSites oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let live := fullPin h
  let B := (cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁).2.choose live
  let post := cal.frozenPlannerPostAt oper.grid qpos position chart reader chargeFit oper.post live
  ⟨_,fun wire same frameAt (selected : shape wire same frameAt) =>
    letI := retainedInventory% 0 selected
    letI := retainedInventory% 1 selected
    fun (origin : HeaderExterior wire p.bits) (u : Fin (R₁+1)) =>
      let fromSite := (atOriginalFrame% writers selected) origin u
      let old : HeaderExterior layout₁ p.bits := (HeaderExterior.changeLayout layout₁ wire same p.bits).symm origin
      let localX := Subtype.mk old.val (cal.frozenSites_header_boot oper.grid qpos position chart reader chargeFit hold₁ live p old).choose
      fun (target : type_of% localX) (sameExterior : old.val = target.val)
        (active : PinStart.JointPrefix (planner₁).id (fun v => (B target v).start))
        (digitsAt : ∀ v, (active v).1 = digits(i) v)
        («fields» : type_of% p) (seen : «fields».bits = JointHeader.observed layout₁ target.val hold₁) =>
          show Nonempty (FragmentRows.WriterPostRequest.PublishedWriter frameAt origin
            (post target active u «fields» seen).1) from by
            have targetAt : localX = target := Subtype.ext sameExterior
            subst target
            have fieldsAt : «fields» = p := PositiveFields.bits_injective (seen.trans (old.property hold₁))
            subst «fields»
            exact fromSite active digitsAt⟩


/-- A returned site supplies the physical writer for the actual exterior, signed prefix
and positive fields observed by the restored request. -/
theorem SignedCalendarAt.publishedWriterAtRestoredExterior
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) :
    (exteriorWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).1 :=
  (exteriorWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalSelectionWriter
section
/-! # The physical writer on an original field of the enrolled calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 6200000

private def sourceInputs (type : Expr) (head : Name) : MetaM (NameMap Expr) := do
  let some app ← whnfUntil type head | throwError "expected {head} at the original field"
  let mut signature := (← getConstInfo head).type
  let mut result : NameMap Expr := {}
  for v in app.getAppArgs do
    result := result.insert signature.bindingName! v
    signature := signature.bindingBody!
  return result

private def sourceInput («fields» : NameMap Expr) (name : Name) : MetaM Expr := do
  let some v := «fields».find? name | throwError "missing original writer input {name}"
  return v

private def nextInput (term : Expr) : MetaM Expr := do
  let .forallE _ ty _ _ ← whnf (← inferType term) | throwError "expected an enrolled field or returned site"
  return ty

/-- Restore exactly the field, source, frame and native prefix of the recorded
writer. Apart from the per-field physical site and the team, all inputs below
are taken from the actual original field, ownership and reader at that field. -/
private def writerOnOriginalSites (restored original owners requests guesses observed agreement
    allowed valid cut : Expr) : MetaM Expr := do
  withLocalDeclD `f (← nextInput original) fun f => do
    let exterior := mkApp original f
    let i := mkProj ``Sigma 0 f
    let records := mkProj ``Sigma 1 f
    let history := mkProj ``Sigma 0 records
    let clauses := mkProj ``Sigma 1 records
    let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 clauses)
    let originData ← sourceInputs (← inferType (mkApp owners f)) ``PreparationFrame.ReturnedOwnershipAt
    let task ← sourceInput originData `sa
    let arena := mkApp (mkConst ``SignedTaskArena.Layout.cube) task
    let q ← sourceInput originData `v
    let raw := mkAppN (← mkConstWithLevelParams ``SignedPrep.routeBroadcast)
      #[← sourceInput originData `R, arena,← sourceInput originData `owners,q]
    let ok := mkApp2 allowed history q
    let frames := mkProj ``CheckedRouteInputs 0 (mkAppN valid #[i,history,claim])
    let align := mkApp (mkProj ``AdmittedPinnedFrames 1 frames) (mkProj ``Subtype 0 raw)
    let frame ← sourceInput originData `F
    let atFrame := mkAppN restored #[i,history,claim,raw,ok,← sourceInput originData `L,align,frame]
    withLocalDeclD `selected (← nextInput atFrame) fun selected => do
      let reached := mkApp2 atFrame selected (← sourceInput originData `origin)
      withLocalDeclD `u (← nextInput reached) fun u => do
        let seen := mkApp2 observed f cut
        let some eqn ← whnfUntil (← inferType seen) ``Eq | throwError "expected original observed header"
        let some bits ← whnfUntil eqn.getAppArgs[2]! ``JointHeader.PositiveFields.bits | throwError "expected positive fields"
        let proof := mkAppN reached #[u,mkProj ``Sigma 0 exterior,mkApp agreement f,mkProj ``Sigma 1 exterior,
          mkApp guesses f,bits.getAppArgs.back!,← mkEqSymm seen]
        let some inhabited ← whnfUntil (← inferType proof) ``Nonempty | throwError "expected the physical writer"
        let some did ← whnfUntil inhabited.getAppArgs[0]! ``FragmentRows.WriterPostRequest.PublishedWriter
          | throwError "expected the retained frame's own writer"
        let native := mkProj ``Subtype 0 (mkApp2 requests f u)
        let issued := mkAppN did.getAppFn (did.getAppArgs.pop.push native)
        let sameReport := mkApp2 (mkConst ``id [.zero]) (mkApp inhabited.getAppFn issued) proof
        mkLambdaFVars #[f,selected,u] sameReport

/-- Read the native calendar and its operative frame from the two real
public interfaces. Before the field and team the parameters differ only by
the operative execution carrying the grid; the actual pin and claims stay fixed. -/
private def writerForAdmittedInput : MetaM Expr := do
  let .defnInfo route ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the enrolled issuing route"
  let returned ← mkConstWithLevelParams ``SignedCalendarAt.publishedWriterAtRestoredExterior
  forallBoundedTelescope (← inferType returned) (some (route.value.getForallArity-2)) fun xs next => do
    unless next.bindingName! == `i do throwError "expected the original candidate's first native pin"
    let some pos ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "missing operative native execution"
    let some vals ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "missing source table"
    let exec := xs[pos]!
    let grid ← mkProjection exec `grid
    let rate ← mkProjection exec `post
    let native := xs.set! pos grid
    let afterPin ← instantiateForall route.value native
    forallBoundedTelescope afterPin (some 2) fun data roster => do
      let parameters := native ++ data
      let service (name : Name) := do return mkAppN (← mkConstWithLevelParams name) parameters
      let physical ← sourceInputs roster ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      let requests := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedPlannerPostOperands)
        (parameters.pop++#[rate,parameters.back!])
      let admit := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRouteAllowedForOwner)
        (native.extract 0 (vals+1))
      let proof ← writerOnOriginalSites (mkAppN returned xs) (← service ``SignedCalendarAt.issuedBareTupleAtOfCandidates)
        (← service ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) requests
        (← service ``SignedCalendarAt.issuedOriginalGuessOfCandidates) (← service ``SignedCalendarAt.issuedObservedAtOfCandidates)
        (← service ``SignedCalendarAt.issuedSourceExteriorOfCandidates) admit data[1]! (← sourceInput physical `fixed)
      mkLambdaFVars (xs++data) proof

local elab "originalWriterSelection%" : term => do inferType (← writerForAdmittedInput)

/-- The selected physical source of every field in the calendar's original issuing family. -/
abbrev SignedCalendarAt.OriginalWriterSelection : Prop := originalWriterSelection%

/-- At each restored field of the original accepted declarations, reading the
physical publication of the same enrolled frame gives that field's actual
native writer and final request on every team. -/
theorem SignedCalendarAt.publishedWriterOnOriginalSelectionOfCandidates : SignedCalendarAt.OriginalWriterSelection := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← writerForAdmittedInput)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalSelectionCharge
section
/-! # Charging a funded emission on its original selected frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA RoutingISA.FragmentRows

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 10500000

private def routeCheckBinder : Expr → Option Nat
  | .forallE name _ body _ =>
    if name == `valid then some 1 else (routeCheckBinder body).map Nat.succ
  | .mdata _ body => routeCheckBinder body
  | _ => none

/-- Count the calendar parameters through the family's own returned route
checker. The field and the selected site are its subsequent inputs. -/
def SignedCalendarAt.originalSelectionParameters (statement : Expr) : MetaM Nat := do
  let some size := routeCheckBinder (← whnf statement)
    | throwError "expected the original signed route checker"
  return size

private def nextReportInput (operation : Expr) : MetaM Expr := do
  let .forallE _ ty _ _ ← whnf (← inferType operation)
    | throwError "expected another original report input"
  return ty

/-- The home table in the physical report determines the number of bundles. -/
private def reportBundles (argument : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType argument) (some 2) fun args _ => do
    let .forallE _ key _ _ ← whnf (← inferType args[1]!)
      | throwError "expected the home table of the issued bundles"
    let some count ← whnfUntil key ``Fin | throwError "expected a bounded bundle index"
    return count.getAppArgs.back!

private def nativeWindow (finding : Expr) : MetaM Expr := do
  let assignments ← mkAppM ``Exists.choose_spec #[finding]
  let observed ← mkAppM ``Exists.choose_spec #[assignments]
  mkAppM ``Exists.choose #[mkProj ``And 1 observed]

/-- Use the emitted packet's own open header, prepared layout, sparse emitter
and returned memory in the measured argument. The result is the source
window on the same packet for which the writer issues the final charge. -/
private def payReturnedReport (argument writer directory request pay : Expr) : MetaM Expr := do
  let bundles ← reportBundles argument
  forallBoundedTelescope (← inferType pay) (some 4) fun schema _ => do
    let receive := mkAppN pay (schema.push bundles)
    withLocalDeclD `d (← nextReportInput receive) fun d => do
      let issued ← mkProjection d `issued
      let report := mkAppN argument #[← mkProjection issued `headerBits, ← mkProjection d `home,
        ← mkProjection issued `header, ← mkProjection issued `ready]
      withLocalDeclD `reported (← nextReportInput report) fun reported => do
        let finding := mkAppN report #[reported, ← mkProjection d `fit, ← mkProjection d `cells,
          ← mkProjection d `emission, ← mkProjection d `output_eq]
        let atReport := mkApp receive d
        withLocalDeclD `coordinates (← nextReportInput atReport) fun coordinates => do
          let rate := mkProj ``And 1 (mkProj ``And 1 (mkProj ``Subtype 1 request))
          let window ← mkAppM ``EmittedReport.windowFromNative
            #[d, coordinates, rate, ← nativeWindow finding]
          let charge := mkApp2 atReport coordinates window
          withLocalDeclD `layout (← nextReportInput charge) fun layout => do
            let owner := mkApp2 charge layout directory
            forallBoundedTelescope (← inferType owner) (some 3) fun rows _ => do
              let proof := mkApp (mkAppN owner rows) (← mkAppM ``Classical.choice #[writer])
              mkLambdaFVars (schema ++ #[d,reported,coordinates,layout] ++ rows) proof

/-- Supply the original executable grid, selected frame and actual post rate
at all the parameters of the returned argument theorem. -/
private def chargeOnReturnedSelection : MetaM Expr := do
  let argument ← mkConstWithLevelParams ``SignedCalendarAt.argumentOnOriginalSelection
  let initial ← inferType argument
  let count ← SignedCalendarAt.originalSelectionParameters initial
  forallBoundedTelescope initial (some count) fun inputs _ => do
    let some channel ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "missing the operative native execution"
    let oper := inputs[channel]!
    let valid := inputs.back!
    let native ← forallBoundedTelescope (← inferType valid) (some 3) fun _ result => do
      let some checked ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
        | throwError "expected the source pin, history and subtotal checks"
      let args := checked.getAppArgs
      return (args.extract 0 (args.size-3)).push valid
    let mut route := (← getConstInfo ``SignedCalendarAt.FrozenRouteChecks).type
    let mut operative := native
    for i in [:native.size-1] do
      if route.bindingName! == `grid then operative := operative.set! i oper
      route := route.bindingBody!
    let funded := native.pop ++ #[← mkProjection oper `post,valid]
    let payments := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.chargeReportOnOriginal) funded
    let requests := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedPlannerPostOperands) funded
    let writers := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.publishedWriterOnOriginalSelectionOfCandidates) operative
    let physical := mkAppN argument inputs
    withLocalDeclD `f (← nextReportInput writers) fun f => do
      withLocalDeclD `selected (← nextReportInput (mkApp writers f)) fun selected => do
        let source := mkApp2 writers f selected
        let directory ← mkProjection (← mkProjection selected `projection) `directory
        withLocalDeclD `u (← nextReportInput source) fun u => do
          let proof ← payReturnedReport (mkAppN physical #[f,selected,u]) (mkApp source u) directory
            (mkApp2 requests f u) (mkApp2 payments f u)
          mkLambdaFVars (inputs ++ #[f,selected,u]) proof

local elab "originalSelectionChargeType%" : term => do inferType (← chargeOnReturnedSelection)

/-- The charged native result on the report of each selected original field. -/
abbrev SignedCalendarAt.OriginalSelectionCharge : Prop := originalSelectionChargeType%

/-- The selected candidate's actual argument window and published writer
charge its original emitted report at the rate of the operative calendar. -/
theorem SignedCalendarAt.chargeReportAtOriginalSelection : SignedCalendarAt.OriginalSelectionCharge := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← chargeOnReturnedSelection)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end
