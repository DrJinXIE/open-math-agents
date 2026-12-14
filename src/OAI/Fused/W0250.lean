-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
import OAI.Fused.W0203
import OAI.Fused.W0211
import OAI.Fused.W0161
import OAI.Fused.W0198
import OAI.Fused.W0165
import OAI.Computability.BorderVNP.DiagonalRecordedGeometryTerm
import OAI.Fused.W0224
import OAI.Fused.W0191
import OAI.Fused.W0206
import OAI.Fused.W0228
import OAI.Fused.W0186
import OAI.Fused.W0167
import OAI.Fused.W0155
import OAI.Fused.W0210
import OAI.Fused.B0357
import OAI.Fused.W0218
import OAI.Fused.W0209
import OAI.Fused.W0227
import OAI.Fused.W0223
import OAI.Fused.W0212
import OAI.Fused.W0174
import OAI.Fused.W0205
import OAI.Fused.W0178
import OAI.Fused.W0213
import OAI.Fused.B0022
import OAI.Computability.BorderVNP.DiagonalSelectedCalendarObservation
import OAI.Fused.W0175
import OAI.Computability.BorderVNP.DiagonalReportOpeningDomainTerm
import OAI.Fused.W0248b
import OAI.Computability.BorderVNP.DiagonalCalendarLookupPacketLabels
import OAI.Fused.W0231p0

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldGeometry
section
/-! # The physical geometry and network at an enrolled original field -/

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
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

local notation "grid" => oper.grid

open Lean Meta Elab Term

private def serviceAt (valid : Expr) (op : Name) : TermElabM Expr := do
  forallBoundedTelescope (← inferType valid) (some 3) fun _ result => do
    let some check ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
      | throwError "expected the physical route checks on all pins"
    let args := check.getAppArgs
    let params := (args.extract 0 (args.size-3)).push valid
    return mkAppN (← mkConstWithLevelParams op) params

local elab "ownerServiceOn%" checked:term:max : term => do
  let valid ← elabTerm checked none
  serviceAt valid ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates

local elab "fieldOfChecks%" checked:term:max : term => do
  let valid ← elabTerm checked none
  let service ← serviceAt valid ``SignedCalendarAt.issuedBareTupleAtOfCandidates
  let .forallE _ domain _ _ ← whnf (← inferType service)
    | throwError "expected a registered field as the input of the original tuple"
  return domain

/-- Supply the actual retained wire and frame from this owner's native receipt. -/
local elab "forReturnedOwner%" writers:term:max owner:term:max aligned:term:max : term => do
  let physical ← Lean.Elab.Term.elabTerm owner none
  let some info ← Lean.Meta.whnfUntil (← Lean.Meta.inferType physical) ``PreparationFrame.ReturnedOwnershipAt
    | throwError "expected a returned native owner"
  let mut signature := (← Lean.getConstInfo ``PreparationFrame.ReturnedOwnershipAt).type
  let mut wire := none
  let mut frame := none
  for x in info.getAppArgs do
    if signature.bindingName! == `L then wire := some x
    if signature.bindingName! == `F then frame := some x
    signature := signature.bindingBody!
  let some L := wire | throwError "missing the original native wire"
  let some F := frame | throwError "missing the original registered frame"
  let service ← Lean.Elab.Term.elabTerm writers none
  let same ← Lean.Elab.Term.elabTerm aligned none
  return Lean.mkAppN service #[L,same,F]

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private noncomputable def physicalOnOriginal
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim) : PSigma (fun q : Prop => q) :=
  let network := (cal.plannerNetworkOnPacket oper.grid qpos position chart reader chargeFit values).down
  ⟨_, fun (f : fieldOfChecks% valid) =>
    let owner := (ownerServiceOn% valid) f
    let checked := valid f.1 f.2.1 f.2.2.2.1
    let route := f.2.2.1.val
    let declared := SignedPrep.routeBroadcast (cal.frozenPlannerTask grid qpos position chart reader chargeFit).cube _ route
    let ok := cal.frozenRouteAllowedForOwner grid qpos position chart reader chargeFit values f.2.1 route
    let shape := frameSelectionLike% (cal.frozenLookupAt oper qpos position chart reader chargeFit values h
      f.1 f.2.1 f.2.2.2.1 declared ok)
    let atFrame := forReturnedOwner% shape ((ownerServiceOn% valid) f) (checked.sites.extent declared.val)
    fun (selected : atFrame) (u : Fin (R₁+1)) =>
      let reached := originalLookupStages% selected
      let evidence := (reached owner.sourceExterior u).1.choose_spec
      let native := evidence.2
      let measured := geometryFromNative% (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit)
        oper.routing values f.2.1 u native.2.2.1 native.2.2.2.1 native.2.2.2.2.1 evidence.1
      let physical := measured.down
      let live := network f.2.1 _ physical.2.1
      And.intro physical live⟩

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 18000 in
/-- Every enrolled original field and team have compatible physical geometry
and writer network on their own admitted site. -/
theorem SignedCalendarAt.registeredPhysicalOnOriginalSelection
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim) :
    (physicalOnOriginal cal oper qpos position chart reader chargeFit values h entries valid).1 :=
  (physicalOnOriginal cal oper qpos position chart reader chargeFit values h entries valid).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldWriter
section
/-! # Native publication and host retention on original issued fields -/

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
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

local notation "grid" => oper.grid

open Lean Meta Elab Term in
/-- Apply the native readback using the circuits, sites and fields carried by
this returned pin. This keeps elaboration from recomputing their indices from
the full network and the candidate's independently measured layout. -/
local elab "registeredOperandWriter%" proof:term:max candidate:term:max operand:term:max
    same:term:max frame:term:max : term => do
  let publication ← elabTerm proof none
  let site ← elabTerm candidate none
  let publicOperand ← elabTerm operand none
  let operandEq ← elabTerm same none
  let frameEq ← elabTerm frame none
  let some pinType ← whnfUntil (← inferType publication) ``PublishedPin
    | throwError "expected the registered native publication"
  let epoch ← mkProjection site `epoch
  let published ← mkProjection site `published
  let middle ← mkProjection site `middle
  let middleEq ← mkProjection site `epochMemory
  return mkAppN (Lean.mkConst ``PublishedPin.writer_at_frame_of_returns pinType.getAppFn.constLevels!)
    (pinType.getAppArgs ++ #[publication, epoch, published, publicOperand, middle, operandEq, frameEq, middleEq])

open Lean Meta Elab Term in
local elab "registeredDomain%" service:term:max : term => do
  let actual ← elabTerm service none
  let .forallE _ domain _ _ ← whnf (← inferType actual)
    | throwError "expected the original registered fields or selected frames"
  return domain

open Lean Meta Elab Term in
private def checkedOperands (application : Expr) : MetaM (NameMap Expr) := do
  let info ← getConstInfo application.getAppFn.constName!
  forallTelescope info.type fun binders _ => do
    let mut table : NameMap Expr := {}
    for binder in binders, originalArg in application.getAppArgs do
      let name ← binder.fvarId!.getUserName
      table := table.insert name originalArg
    return table

open Lean Meta Elab Term in
local elab "returnedHostAt%" starts:term:max active:term:max team:term:max receipt:term:max
    writers:term:max source:term:max : term => do
  let U ← elabTerm starts none
  let activeTrace ← elabTerm active none
  let u ← elabTerm team none
  let owned ← elabTerm receipt none
  let done ← elabTerm writers none
  let readers ← elabTerm source none
  let some observed ← whnfUntil (← inferType owned) ``PreparationFrame.ReturnedOwnershipAt
    | throwError "expected the original returned ownership proof"
  let some written ← whnfUntil (← inferType done) ``RoutingISA.Evaluator.ReturnedWriters
    | throwError "expected the completed writer of this frame"
  let fromOwnership ← checkedOperands observed
  let fromWriter ← checkedOperands written
  let mut table := fromOwnership
  for (formal, original) in [(`a,`sa),(`sites,`t),(`pins,`d),(`livePin,`pin),(`wire,`L),
      (`common,`header),(`publicAt,`pub),(`macroAt,`mac),(`regsAt,`reg),(`memoryAt,`mem),
      (`seen,`origin),(`ext,`exterior),(`template,`template₀),(`rows,`count),(`route,`v)] do
    let some value := fromOwnership.find? original | throwError "missing returned ownership index {original}"
    table := table.insert formal value
  for (formal, original) in [(`writerReg,`r),(`writerEnd,`t),(`entered,`m),(`after,`mt),(`events,`es),(`W,`H)] do
    let some value := fromWriter.find? original | throwError "missing actual native writer index {original}"
    table := table.insert formal value
  for (key, value) in [(`U,U),(`active,activeTrace),(`teamSlot,u),(`atOwned,owned),(`done,done),(`source,readers)] do
    table := table.insert key value
  let lemmaName := ``RoutingISA.Evaluator.PinStart.issued_writer_host
  let info ← getConstInfo lemmaName
  forallTelescope info.type fun binders _ => do
    let mut arguments := #[]
    for binder in binders do
      let key ← binder.fvarId!.getUserName
      let some value := table.find? key | throwError "missing original writer operand {key}"
      arguments := arguments.push value
    return mkAppN (← mkConstWithLevelParams lemmaName) arguments

set_option cleanup.letToHave false in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 25000000 in
private noncomputable def writerOnOriginal
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim) : PSigma (fun q : Prop => q) :=
  let originalTuple := cal.issuedBareTupleAtOfCandidates grid qpos position chart reader chargeFit values h entries valid
  let ownerAt := cal.frozenIssuedOwnershipAtOriginalOfCandidates grid qpos position chart reader chargeFit values h entries valid
  let physicalAt := cal.registeredPhysicalOnOriginalSelection oper qpos position chart reader chargeFit values h entries valid
  let boots := cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)
  let pin := (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h
  let nodes := boots.2.choose pin
  let room := cal.frozenFundedDirectoryRoom grid qpos position chart reader chargeFit oper.routing
  ⟨_, fun (f : registeredDomain% physicalAt) =>
    let cut := ownerAt f
    let nativeAt := physicalAt f
    let z := originalTuple f
    let U := fun v => (nodes z.1 v).start
    fun (selected : registeredDomain% nativeAt) (u : Fin (R₁+1)) =>
      let physical := nativeAt selected u
      let banked := physical.1
      let site := (originalLookupSites% selected) cut.sourceExterior u
      let boot := nodes z.1 u
      let frameAt := boot.start_frame_of_public (cal.frozenSites_frame grid qpos position chart reader chargeFit u)
      let emitted := registeredOperandWriter% (banked.2.2) site ((U u).pub)
        (boot.start_public_words) frameAt
      let hdr := boot.start_routing_header banked.1
      let done := (recordedWriters% selected) cut.sourceExterior u
      let readers := ((originalLookupStages% selected) cut.sourceExterior u).2.2.2.2
      let bundle := And.intro emitted (And.intro hdr (And.intro banked.2.1 (And.intro physical.2
        (And.intro banked.2.2 (And.intro done (And.intro readers (And.intro room.reserved
          (And.intro room.originFit room.low))))))))
      let actual := returnedHostAt% U (z.2) u cut done readers
      let kept := FiniteEvaluator.CubeAllocation.HostRetention.at_written_memory emitted.1 actual
      And.intro bundle kept⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 25000000 in
/-- For every original positive field, the selected site on its admitted frame
provides the physical header, published packet, network, and native slotted
writer at the original team's public operand. The field's actual owned return
retains the RAM published by that same writer. -/
theorem SignedCalendarAt.writerOnOriginalSelection
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim) :
    (writerOnOriginal cal oper qpos position chart reader chargeFit values h entries valid).1 :=
  (writerOnOriginal cal oper qpos position chart reader chargeFit values h entries valid).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalSelectionArgument
section
/-! # The actual argument and private-call charge on an original selected frame -/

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

attribute [local irreducible] stretch Nat.clog logWidth prefixCapacity Fintype.equivFin
  UniversalMachine.programPrefix FieldProcessor.freeWidth
set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 17000000

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter CellMacro.Generator RoutingISA.CompactMachine
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
open ResidueIndex ResidueBox

attribute [local instance] portFintype

private theorem headerAboveCables {a b : SignedTaskArena.Layout} {origin : ℕ}
    (same : a=b) (above : origin+3*b.cube.cables ≤ b.cube.header.header) :
    origin+3*a.cube.cables ≤ a.cube.header.header := by
  cases same
  exact above

open Lean Meta Elab Term

/-- Read the parameters of a native receipt from its proved statement. -/
private def originalInputSpine (value : Expr) (head : Name) : TermElabM (NameMap Expr) := do
  let some app ← whnfUntil value head | throwError "expected {head} on the original packet"
  let mut signature := (← getConstInfo head).type
  let mut result : NameMap Expr := {}
  for arg in app.getAppArgs do
    result := result.insert signature.bindingName! arg
    signature := signature.bindingBody!
  return result

private def issuedInputs (proof : Expr) (head : Name) : TermElabM (NameMap Expr) := do
  originalInputSpine (← inferType proof) head

private def assignInputs (result source : NameMap Expr) (fields : Array (Name × Name)) :
    TermElabM (NameMap Expr) := do
  let mut result := result
  for (target, name) in fields do
    let some indexedValue :=  source.find? name | throwError "missing original operand {name} for {target}"
    result := result.insert target indexedValue
  return result

private def originalInstanceNames (head : Name) : TermElabM (Array Name) := do
  let mut signature := (← getConstInfo head).type
  let mut names := #[]
  while signature.isForall do
    if signature.bindingInfo!.isInstImplicit then names := names.push signature.bindingName!
    signature := signature.bindingBody!
  return names

private def originalEnumeration (source : NameMap Expr) (head : Name) : TermElabM Expr := do
  let #[name] ← originalInstanceNames head | throwError "expected one native enumeration in {head}"
  let some enumeration := source.find? name | throwError "missing native enumeration in {head}"
  return enumeration

/-- Compare the library on the registered publication with the same installed
library at the current field's actual boot. -/
local elab "returnedLibrary% " source:term:max raw:term:max current:term:max : term => do
  let site ← elabTerm source none
  let published ← elabTerm raw none
  let node ← elabTerm current none
  let restored ← restoredPinEvidence site published
  let some boot ← whnfUntil (← inferType node) ``BootedPinStart
    | throwError "expected the original field's native boot"
  let installed := mkAppN (← mkConstWithLevelParams ``BootedPinStart.installed_routines_at) (boot.getAppArgs.push node)
  mkEqTrans (← mkEqSymm restored.macros) installed

private def requiredType (name : Name) : Bool :=
  #[`ids, `wordFit, `positive, `liveWidth, `pubAt, `decoded, `team].contains name

private def dynamicInput (name : Name) : Bool :=
  #[`packetBits, `box, `body, `ready, `reported, `fragmentFit, `fragmentCells, `emission, `bank].contains name

-- Construct the nine trailing report binders from the lower theorem's own
-- types. Its physical arguments have already been fixed by the original
-- network, publication, site and returned owner.
private partial def nativeArgumentFunction (app signature : Expr) (prefixArgs bound : Array Expr)
    (known : NameMap Expr) (written : NameMap Syntax) : TermElabM Expr := do
  unless signature.isForall do return ← mkLambdaFVars bound app
  let name := signature.bindingName!
  let domain := signature.bindingDomain!.instantiateRev prefixArgs
  let info := signature.bindingInfo!
  if dynamicInput name then
    withLocalDecl name info domain fun x =>
      nativeArgumentFunction (mkApp app x) signature.bindingBody! (prefixArgs.push x) (bound.push x) known written
  else
    let x ← match known.find? name, written.find? name with
      | some v, none => pure v
      | none, some stx =>
        if name == `header then
          routingHeaderOnOperands (← elabTerm stx none) domain
        else
          elabTerm stx (if requiredType name then some domain else none)
      | none, none =>
        if info.isInstImplicit then synthInstance domain else throwError "no original operand for {name}"
      | _, _ => throwError "duplicate original operand {name}"
    nativeArgumentFunction (mkApp app x) signature.bindingBody! (prefixArgs.push x) bound known written

/-- A named input of the recorded native argument-window theorem. -/
declare_syntax_cat frozenWindowInput

/-- Bind a native operand name to the term read from the original calendar. -/
syntax "(" ident ":=" term ")" : frozenWindowInput

/-- Apply the native argument-window proof using the original four dependent
receipts, in particular the retained header, layout, bank and cardinalities. -/
local elab "nativeArgumentWindow% " reached:term:max chosen:term:max represents:term:max pub:term:max
    controlEq:term:max "[" args:frozenWindowInput* "]" : term => do
  let own ← elabTerm reached none
  let site ← elabTerm chosen none
  let native ← elabTerm represents none
  let published ← elabTerm pub none
  let controlProof ← elabTerm controlEq none
  let ownerFields ← issuedInputs own ``PreparationFrame.ReturnedOwnershipAt
  let siteFields ← issuedInputs site ``SignedPrep.CandidateSite
  let netFields ← issuedInputs native ``Packing.CellAddressPhysical.Represents
  let pubFields ← issuedInputs published ``PublishedPin
  let some privatePairs := siteFields.find? `pp | throwError "missing the returned site's original placements"
  let privateFields ← originalInputSpine privatePairs ``Packing.RoutingOutputs.NativeDemands.privatePair
  let some ctrl ← whnfUntil (← inferType controlProof) ``Eq | throwError "expected the returned site's control address"
  let mut known : NameMap Expr := {}
  known ← assignInputs known ownerFields #[(`R,`R),(`r,`r),(`t,`t),(`pins₀,`d),(`link,`link),(`inner,`inner),
    (`e₀,`n),(`w,`w),(`Edge,`Edge),(`G,`G),(`pin,`pin),(`ext,`exterior),(`L,`L),(`decl,`decl),
    (`template,`template₀),(`count,`count),(`common,`header),(`publicAt,`pub),(`macroAt,`mac),
    (`regAt,`reg),(`memAt,`mem),(`frame,`F),(`seen,`origin),(`routeOwner,`owners),(`q,`v)]
  known ← assignInputs known netFields #[(`D,`D),(`s,`s),(`n,`n),(`d,`d),(`k,`k),(`b,`w),(`P,`P),(`σ,`σ),
    (`bits,`bits),(`N,`N),(`cell,`cell),(`aux,`aux),(`siteID,`siteID),(`edgeID,`edgeID),
    (`portID,`portID),(`F,`F),(`x,`x)]
  known ← assignInputs known siteFields #[(`X,`X),(`word,`word),(`owner,`owner),(`group,`group),(`guess,`guess),
    (`I,`I),(`A,`A),(`host,`host),(`keys,`key),(`sizes,`sizes),(`dest,`recv),(`amount,`amount)]
  -- The publication reads the original-site embedding as a function. Recover
  -- the embedding itself from the original private placement.
  known ← assignInputs known privateFields #[(`original,`old)]
  known ← assignInputs known pubFields #[(`task,`task),(`dir,`dir),(`packetDim,`d),(`bankDim,`g),
    (`live,`live),(`a,`a),(`slotTeam,`u),(`slot,`slot),(`packet,`packet),
    (`origin,`origin),(`gap,`gap),(`bf,`f),(`hdr,`hdr),(`fields,`fields),(`bitsAt,`v),
    (`postPin,`postPin),(`pinMem,`pinMem),(`sourcePub,`pub),(`sourceMac,`mac)]
  known := known.insert `net native |>.insert `site site |>.insert `publication published |>.insert `returned own
    |>.insert `control ctrl.getAppArgs.back! |>.insert `controlAt controlProof
  let mut values : NameMap Syntax := {}
  for arg in args do
    match arg with
    | `(frozenWindowInput| ($n:ident := $e:term)) => values := values.insert n.getId e
    | _ => throwUnsupportedSyntax
  let some imageProof := values.find? `image | throwError "expected the original packet image"
  let imageValue ← elabTerm imageProof none
  let imageFields ← issuedInputs imageValue ``Packing.RoutingOutputs.Image
  values := values.erase `image
  known := known.insert `image imageValue
  let #[portInst, dataInst, siteInst] ← originalInstanceNames ``PreparationFrame.ReturnedOwnershipAt.reindexed_candidate_argument
    | throwError "expected the port, alphabet and site enumerations of the native window"
  known := known.insert portInst (← originalEnumeration pubFields ``PublishedPin)
    |>.insert dataInst (← originalEnumeration imageFields ``Packing.RoutingOutputs.Image)
    |>.insert siteInst (← originalEnumeration siteFields ``SignedPrep.CandidateSite)
  let lower ← mkConstWithLevelParams ``PreparationFrame.ReturnedOwnershipAt.reindexed_candidate_argument
  nativeArgumentFunction lower (← inferType lower) #[] #[] known values

open Lean Meta Elab Term

/-- Recover the calibrated argument list from the type of the real route
checker, retaining its actual parameters and their instances. -/
private def selectionArguments (checks : Expr) : TermElabM (Array Expr) := do
  forallBoundedTelescope (← inferType checks) (some 3) fun _ result => do
    let some enrolled ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
      | throwError "expected a checker on the original native pin, history and report"
    let args := enrolled.getAppArgs
    return (args.extract 0 (args.size-3)).push checks

local elab "selectionService% " op:ident checks:term:max : term => do
  let params ← selectionArguments (← elabTerm checks none)
  return mkAppN (← mkConstWithLevelParams (← resolveGlobalConstNoOverload op)) params

local elab "selectionPhysical% " exec:term:max checks:term:max : term => do
  let params ← selectionArguments (← elabTerm checks none)
  let mut decl := (← getConstInfo ``SignedCalendarAt.FrozenRouteChecks).type
  for idx in [:params.size] do
    if decl.bindingName! == `grid then
      let calibrated := params.set! idx (← elabTerm exec none)
      return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.registeredPhysicalOnOriginalSelection) calibrated
    decl := decl.bindingBody!
  throwError "expected the grid parameter of the operative calendar"

open Lean Meta Elab Term in
local elab "argumentDomain% " service:term:max : term => do
  let applied ← elabTerm service none
  let .forallE _ domain _ _ ← whnf (← inferType applied)
    | throwError "expected a function on original fields or selected frames"
  return domain

/-- Use the candidate site whose actual registers occur in the returned pin
publication. This is the same site's memory read by its routing header. -/
local elab "originalPublishedSite% " receipt:term:max : term => do
  let parameters ← issuedInputs (← elabTerm receipt none) ``PublishedPin
  let some before := parameters.find? `preRegs | throwError "missing native pin registers"
  let site := match before with
    | .proj _ _ candidate => candidate
    | e => e.getAppArgs.back!
  let _ ← issuedInputs site ``SignedPrep.CandidateSite
  return site

/-- The stage certificate and site share the selected lookup, source exterior
and team stored in the pin publication. -/
local elab "originalPublishedStages% " site:term:max : term => do
  let some returned ← whnfUntil (← elabTerm site none) ``PreparationFrame.SelectedLookupSites.returnedSite
    | throwError "expected the native pin's returned candidate site"
  let stages := Lean.mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages returned.getAppFn.constLevels!
  return mkAppN stages returned.getAppArgs

/-- The start at each team is already an index of the issued tuple's actual
return. Recover it before comparing the physical header and command words. -/
local elab "originalTeamStarts% " active:term:max : term => do
  let returned ← elabTerm active none
  forallBoundedTelescope (← inferType returned) (some 1) fun teams result => do
    let fields ← originalInputSpine result ``PinStart.Prefix
    let some start := fields.find? `T | throwError "missing original native starting state"
    mkLambdaFVars teams start

local elab "originalNetworkLayout% " same:term:max : term => do
  let some equality ← whnfUntil (← inferType (← elabTerm same none)) ``Eq
    | throwError "expected the planner network equality"
  return equality.getAppArgs[1]!

/-- Abstract the original field, frame and report evidence over the actual
parameters of the enrolled physical service. Both declarations below use this
same native application. -/
private def originalWindowFamily (body : Syntax) : TermElabM Expr := do
  let physical ← mkConstWithLevelParams ``SignedCalendarAt.registeredPhysicalOnOriginalSelection
  let signature ← inferType physical
  withLCtx {} {} <| forallBoundedTelescope signature (some signature.getForallArity) fun xs _ => do
    unless (← xs.back!.fvarId!.getDecl).userName == `valid do
      throwError "expected the original field checker after {xs.size} operands, found {(← xs.back!.fvarId!.getDecl).userName}"
    let proof ← elabTerm body none
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars xs (← instantiateMVars proof)

local elab "originalWindowType% " body:term : term => do
  inferType (← originalWindowFamily body)

open Lean.Elab.Tactic in
local elab "original_window_proof " body:term : tactic => do
  withMainContext do
    (← getMainGoal).assign (← originalWindowFamily body)
    replaceMainGoal []

local macro "declare_original_window " body:term : command => do
  let statement := mkIdent `SignedCalendarAt.OriginalArgumentSelection
  let result := mkIdent `SignedCalendarAt.argumentOnOriginalSelection
  `(section
    /-- The native argument and private-call window on each enrolled original
    field, returned frame, team and sparse report. -/
    def $statement : Prop := originalWindowType% ($body)
    /-- The original returned reports and their measured calls fit the chosen
    signed calendar's argument allowance. -/
    theorem $result : $statement := by original_window_proof ($body)
    end)

declare_original_window
  let originalTuple := selectionService% SignedCalendarAt.issuedBareTupleAtOfCandidates valid
  let deployed := cal.frozenSites_boots oper.grid qpos position chart reader chargeFit
    (cal.frozenRouteBlock chart reader chargeFit)
  let nodes := deployed.2.choose
    ((boxPinCodec (pairedTableParameters (l+1) (stretch b.σ (l+1))) reader.rankFits reader.boxFits).encode h)
  let ownerAt := selectionService% SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates valid
  let fieldsAt := selectionPhysical% oper valid
  let numeric := cal.frozenPlannerArgumentRate oper.grid qpos position chart reader chargeFit oper.arguments oper.post
  let room := cal.frozenArgumentPublicationRoom oper.grid qpos position chart reader chargeFit oper.routing
  let scalar := cal.frozenArgumentScalars oper.grid qpos position chart reader chargeFit oper.routing
  let sort := cal.frozenPacketSortShape oper.grid position
  let geomToPlanner := cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit
  let taskEq := geomToPlanner.symm.trans (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit)
  fun (f : argumentDomain% fieldsAt) =>
    let nativeAt := fieldsAt f
    let own := ownerAt f
    let hist := f.2.1
    fun (selected : argumentDomain% nativeAt) (u : Fin (b.physical.teamsPred (l+1)+1)) =>
      let banked := (nativeAt selected u).1
      let site := originalPublishedSite% (banked.2.2)
      let evidence := originalPublishedStages% site
      let retained := evidence.1.choose_spec.1
      letI := site.issuedEnumeration
      let published := restoredPublicationOnReturn% (banked.2.2) site
      let z := originalTuple f
      let U := originalTeamStarts% (z.2)
      let native := (cal.frozenWriterTopology oper.grid qpos position chart reader chargeFit values hist).down
      let cross := cal.originalArgumentPairBound oper qpos position chart reader chargeFit values hist
      let ownerCoordinates := cal.frozenSites_meanOwner oper.grid qpos position chart reader chargeFit values hist
      let keyWidth := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1.2.2.2.1
      nativeArgumentWindow% own site (native.1) published (issuedField% controlBase retained) [
        (physical:=originalNetworkLayout% geomToPlanner) (same:=geomToPlanner) (u:=u)
        (ids:=fun _ => rfl) (wireFit:=native.2) (hk:=keyWidth) (wordFit:=le_rfl) (positive:=Fintype.card_pos)
        (liveWidth:=fun _ => rfl) (bounds:=scalar.1) (U:=U) (active:=z.2) (alphabet:=scalar.2.1)
        (pubAt:=rfl) (macAt:=returnedLibrary% site (banked.2.2) (nodes z.1 u)) (header:=banked.1) (image:=issuedArgumentImage% (banked.2.1))
        (scratch:=room.1) (originFit:=room.2.1) (teams:=room.2.2.1) (processors:=room.2.2.2.1)
        (fieldCount:=room.2.2.2.2.1) (literal:=room.2.2.2.2.2.1)
        (cells:=(congrArg (fun a : SignedTaskArena.Layout => a.cube.cells≤2^(b.physical.word (l+1))) taskEq).mpr room.2.2.2.2.2.2.1)
        (stride:=(congrArg (fun a : SignedTaskArena.Layout => a.cube.cellStride≤2^(b.physical.word (l+1))) taskEq).mpr room.2.2.2.2.2.2.2.1)
        (below:=headerAboveCables taskEq room.2.2.2.2.2.2.2.2.1)
        (source:=evidence.2.2.2.2) (decoded:=rfl) (templateFit:=room.2.2.2.2.2.2.2.2.2)
        (team:=rfl) (cap:=cross) (ownerCoordinates:=heq_of_eq ownerCoordinates)
        (p:=sort.1) («d₁»:=sort.2.1) (J:=(cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube.teams) (parameters:=(cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).p.parameters)
        (expBits:=Nat.clog 2 ((stretch b.ρ (l+1))*(2*l+1)+1)) (budget:=(scales.chosenSignedWindows cube E (l+1) (stretch b.ρ (l+1))).argumentsCalls)
        (Kpos:=scalar.2.2.1) (wpos:=scalar.2.2.2.1) (desc:=scalar.2.2.2.2) (rate:=numeric)]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldReportWords
section
/-! # The signed report following an issued field's original native writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator TeamContraction

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private def argumentOf (app : Expr) (key : Name) : MetaM Expr := do
  let info ← getConstInfo app.getAppFn.constName!
  let mut type := info.type
  for value in app.getAppArgs do
    let .forallE binder _ body _ := type | throwError "unexpected argument to {info.name}"
    if binder == key then return value
    type := body
  throwError "missing {key} in {info.name}"

/-- Follow the projections reading the memory of the original owned return. -/
private partial def originalVisit (read : Expr) : MetaM Expr := do
  if read.isAppOf ``PinStart.visits then return read
  match read with
  | .app _ arg | .proj _ _ arg | .mdata _ arg => originalVisit arg
  | _ => throwError "expected the native visit whose owned RAM the writer retained"

private def wordsFollowingWriter (kept : Expr) : MetaM Expr := do
  let some state ← whnfUntil (← inferType kept) ``FiniteEvaluator.CubeAllocation.HostRetention
    | throwError "expected the slotted writer's actual retained publication"
  let arena ← argumentOf state `a
  unless arena.isAppOf ``SignedTaskArena.Layout.cube do throwError "expected the selected native task's cube"
  let visit ← originalVisit (← argumentOf state `returned)
  let some initial ← whnfUntil (← argumentOf state `initial) ``RoutingISA.readings
    | throwError "expected readings from the initial physical RAM"
  let some published ← whnfUntil (← argumentOf initial `s) ``Packing.Directory.ISA.publish
    | throwError "expected the directory published in the writer's initial RAM"
  let frame ← argumentOf published `frame
  let args := #[← argumentOf visit `R, ← argumentOf visit `n, ← argumentOf visit `w, arena.appArg!,
    ← argumentOf visit `U, ← argumentOf visit `u, ← argumentOf visit `localRun,
    ← argumentOf published `m, frame, ← argumentOf published `base, ← argumentOf published `rows,
    ← argumentOf state `written, ← mkEqRefl frame, kept]
  return mkAppN (← mkConstWithLevelParams ``PinStart.retainedReportWords) args

private def reportOnSelectedWriter : MetaM Expr := do
  let writer ← mkConstWithLevelParams ``SignedCalendarAt.writerOnOriginalSelection
  forallTelescopeReducing (← inferType writer) fun inputs _ => do
    let stored := mkAppN writer inputs
    let emitted := mkProj ``And 0 (mkProj ``And 0 stored)
    let slotted := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 emitted))
    let words ← wordsFollowingWriter (mkProj ``And 1 stored)
    let result := mkAppN (mkConst ``And.intro) #[← inferType slotted, ← inferType words, slotted, words]
    mkLambdaFVars inputs result

local elab "originalFieldReportWords%" : term => reportOnSelectedWriter

private noncomputable def originalFieldReports : PSigma fun claim : Prop => claim :=
  ⟨_,originalFieldReportWords%⟩

/-- Each issued field's selected native writer supplies a slotted directory. Its
signed report reads the publication retained through that team's original owned return. -/
theorem SignedCalendarAt.reportWordsOnOriginalSelection : originalFieldReports.1 :=
  originalFieldReports.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupOwnerReadback
section
/-! # The owning team at each declared cell of the attained calendar frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction

/-- Apply the owner read to the actual returned frame. The selected-site operation
shares its fifty parameters with the selected record, including its finite enumerations.
The attained writer's stored owner is its declared-team word at each original cell. -/
private def calendarLookupOwnerRead : MetaM Expr := do
  let lookup ← getConstInfo ``SignedCalendarAt.frozenLookupAt
  let origin := mkConst lookup.name (lookup.levelParams.map Level.param)
  let owner ← getConstInfo ``PreparationFrame.SelectedLookupSites.ownerOnDeclaredCell
  forallTelescopeReducing lookup.type fun inputs shape => do
    let some record ← whnfUntil shape ``PreparationFrame.SelectedLookupSites
      | throwError "expected the original calendar's selected physical frame"
    let selected := mkAppN origin inputs
    -- The owner lemma uses the selected port and inventory universes. Its finite
    -- receiver rows are in Type, the final universe parameter of the selected record.
    let levels := record.getAppFn.constLevels!.take owner.levelParams.length
    let read := mkAppN (mkConst owner.name levels) (record.getAppArgs.push selected)
    let written ← forallTelescope (← whnf (← inferType read)).bindingDomain! fun cell declared => do
      let some (_, physical, _) := declared.eq? | throwError "expected the stored declared owner word"
      mkLambdaFVars cell (← mkEqRefl physical)
    mkLambdaFVars inputs (mkApp read written)

/-- The full original calendar, matching declaration, and cell quantifiers of the
attained native read, taken from its physical frame. -/
elab "calendarLookupOwnerReadType%" : term => do inferType (← calendarLookupOwnerRead)

/-- The native owner words of the attained frame at the selected calendar's original
pin, history, shared subtotal claim, and broadcast. -/
abbrev SignedCalendarAt.LookupOwnerReadback : Prop := calendarLookupOwnerReadType%

/-- Every original cell of every matching route on the attained calendar frame reads
the very team assigned to it by its checked broadcast. -/
theorem SignedCalendarAt.frozenLookupOwnerReadback : SignedCalendarAt.LookupOwnerReadback := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← calendarLookupOwnerRead)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupSourceOwners
section
/-! # The owner allocation of the selected writer and the published report source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction

/-- Recover the source published at the actual issuing teams' addresses. This uses the
same calendar as the lookup, projecting its execution grid and retaining its history. -/
private def publishedLookupSource (inputs : Array Expr) : MetaM Expr := do
  let mut byName : NameMap Expr := {}
  for arg in inputs do
    byName := byName.insert (← arg.fvarId!.getUserName) arg
  let some oper := byName.find? `oper | throwError "missing the calendar execution"
  let some execution ← whnfUntil (← inferType oper) ``FrozenExecutionAt
    | throwError "expected the attained calendar's execution"
  let grid := mkAppN (mkConst ``FrozenExecutionAt.grid execution.getAppFn.constLevels!) (execution.getAppArgs.push oper)
  byName := byName.insert `grid grid
  let some history := byName.find? `hist | throwError "missing the selected history"
  let source ← getConstInfo ``SignedCalendarAt.issuedReportSource_atCommonFrame
  let mut claim := mkConst source.name (source.levelParams.map Level.param)
  let mut ty := source.type
  while ty.isForall do
    let .forallE name expected body kind := ty | unreachable!
    let arg ← if kind.isInstImplicit then synthInstance expected
      else if name == `h then pure history
      else match byName.find? name with
        | some recorded => pure recorded
        | none => throwError "missing calendar source parameter {name}"
    claim := mkApp claim arg
    ty := body.instantiate1 arg
  let some (_, published, _) := (← whnf (← inferType claim)).eq? | throwError "expected the equality at the common frame"
  return published

/-- Compare the allocation accepted by the literal native routing program with the
one indexing the source of the original W reports on the same calendar. -/
private def originalLookupSourceOwners : MetaM (Expr × Expr) := do
  let lookup ← getConstInfo ``SignedCalendarAt.frozenLookupAt
  let read ← getConstInfo ``SignedCalendarAt.frozenLookupOwnerReadback
  forallTelescopeReducing lookup.type fun inputs _ => do
    let observation := mkAppN (mkConst read.name (read.levelParams.map Level.param)) inputs
    let actualRoute := (← whnf (← inferType observation)).bindingDomain!
    let some routed ← whnfUntil actualRoute ``Cube.Physical.NativeAssignments.Routed
      | throwError "expected the selected native routing allocation"
    let published ← publishedLookupSource inputs
    let some source ← whnfUntil (← inferType published) ``RoutingISA.Evaluator.SignedPrep.SourceReports
      | throwError "expected the original published report source"
    let physical := routed.getAppArgs.back!
    let mathematical := source.getAppArgs.back!
    return (← mkForallFVars inputs (← mkEq physical mathematical),
      ← mkLambdaFVars inputs (← mkEqRefl physical))

/-- The equality at the original cal, pin, history, and broadcast, including every
selector and group accepted in the native word universe. -/
elab "calendarLookupSourceOwnersType%" : term => do return (← originalLookupSourceOwners).1

/-- Equality of the numerical owner functions used by native routing and the W source. -/
abbrev SignedCalendarAt.LookupSourceOwnerEquality : Prop := calendarLookupSourceOwnersType%

/-- The attained calendar writer allocates every selector and group to the team used
by its original published source. -/
theorem SignedCalendarAt.frozenLookupSourceOwners : SignedCalendarAt.LookupSourceOwnerEquality := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← originalLookupSourceOwners).2
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupEmissionOwners
section
/-! # The native receiving team of each cell on a proposed lookup report -/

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
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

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

open Lean Meta Elab Term in
private def selectedOwnerObserver (inputs : Array (Name × Expr)) : TermElabM Expr := do
  let head ← mkConstWithFreshMVarLevels ``SignedPrep.CandidateReportPublication.proposedOwnersAtSource
  forallTelescope (← inferType head) fun args _ => do
    let mut values : Std.HashMap FVarId Expr := {}
    for (name, actual) in inputs do
      let some parameterExpr ← args.findM? fun v => return (← v.fvarId!.getDecl).userName == name |
        throwError "missing original owner operand {name}"
      values := values.insert parameterExpr.fvarId! actual
      unless name == `ownerAt do
        let formalType ← inferType parameterExpr
        let some c := formalType.getAppFn.constName? | throwError "expected an original report or equality"
        let some actualType ← whnfUntil (← inferType actual) c | throwError "expected original {c}"
        unless ← isDefEq formalType.getAppFn actualType.getAppFn do throwError "original owner universe mismatch"
        for formal in formalType.getAppArgs, native in actualType.getAppArgs do
          if formal.isFVar then values := values.insert formal.fvarId! native
    let mut parameters := #[]
    for x in args do
      let name := (← x.fvarId!.getDecl).userName
      if name == `u then return mkAppN head parameters
      let some value := values[x.fvarId!]? | throwError "original report did not supply parameter {name}"
      parameters := parameters.push value
    throwError "missing original receiving team"

-- Infer the native parameters once from the returned records and the two
-- equalities. The resulting operation still quantifies every possible report.
open Lean Meta Elab Term in
local elab "selectedOwnerObserver% " p:term:max o:term:max owner:term:max
    labels:term:max allocated:term:max : term => do
  selectedOwnerObserver #[ (`K, ← elabTerm p none), (`opening, ← elabTerm o none),
    (`ownerAt, ← elabTerm owner none), (`names, ← elabTerm labels none),
    (`allocated, ← elabTerm allocated none)]

private def storeEmissionOwners {P : Prop} (proof : P) : PSigma (fun Q : Prop => Q) :=
  ⟨P, proof⟩

open Lean Meta Elab Term in
local elab "storeEmissionOwners% " report:term : term => do
  let proof ← withoutErrToSorry (elabTerm report none)
  return mkApp2 (mkConst ``storeEmissionOwners) (← inferType proof) proof

private noncomputable def lookupEmissionOwners
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opened : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma (fun Q : Prop => Q) :=
  let s := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let installed := originalLookupFrame% s
  let projectedOwner := issuedField% owned (issuedField% projection s)
  let labels := onReturnedCalendar% s for SignedCalendarAt.frozenLookup_packetLabel
  let owners := onReturnedCalendar% s for SignedCalendarAt.frozenLookupSourceOwners
  storeEmissionOwners% atReportOpening% (type_of% @opened) with
      operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed as AtReturn =>
    let opening : AtReturn := opened operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed
    let z := installed.replay hold₁ operands
    let exterior := z.1
    let K := originalReportEvidence% publication at [exterior]
    let observedWord := onReturnedCalendar% s for SignedCalendarAt.frozenLookupOwnerReadback at [q.val, q.property.1]
    let registered := publishedOwnerRead% observedWord via projectedOwner
    selectedOwnerObserver% K opening registered labels owners

/-- The physical owner array for every possible report and its sparse emission, on the installed
lookup replay of this calendar and the matching routed declaration. -/
theorem SignedCalendarAt.frozenLookupEmissionOwners
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opened : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (lookupEmissionOwners cal oper qpos position chart reader chargeFit values h i hist claim raw allowed publication opened).1 :=
  (lookupEmissionOwners cal oper qpos position chart reader chargeFit values h i hist claim raw allowed publication opened).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReturnedPublishedWriter
section
/-! # The physical writer of a returned calendar candidate

The native pin and the directory and shared writer returns determine the
published writer for the request issued at that prefix. The calculation
applies to every retained frame on the original calendar sites. -/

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

open Lean Meta Elab Term in
/-- Read the site or cable enumeration stored in this returned lookup. -/
elab (name := retainedSiteInventory) "retainedInventory%" index:num source:term:max : term => do
  let chosen ← elabTerm source none
  let some stored ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites |
    throwError "expected the selected lookup sites"
  let mut rest := (← getConstInfo ``PreparationFrame.SelectedLookupSites).type
  let mut records := #[]
  for arg in stored.getAppArgs do
    let .forallE _ domain body binder := rest | throwError "unexpected lookup parameters"
    if binder.isInstImplicit && domain.isAppOf ``Fintype then records := records.push arg
    rest := body
  let some record := records[index.getNat]? | throwError "missing selected inventory {index}"
  return record

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private noncomputable def returnedWriterEvidence
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (_allowed : (elig(values,hist)) raw.val) : PSigma (fun claim : Prop => claim) :=
  let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
      (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) := ⟨(codec(values)) hist,raw.val,claim⟩
  let shape := frameSelectionLike% (cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw _allowed)
  let live := fullPin h
  let B := (cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁).2.choose live
  let post := cal.frozenPlannerPostAt oper.grid qpos position chart reader chargeFit oper.post live
  ⟨_,fun wire same frameAt (selected : shape wire same frameAt) =>
    letI := retainedInventory% 0 selected
    letI := retainedInventory% 1 selected
    let sites := originalLookupSites% selected
    let reached := originalLookupStages% selected
    fun (origin : HeaderExterior wire p.bits) (u : Fin (R₁+1)) =>
      let site := sites origin u
      let stages := reached origin u
      let attained := stages.1.choose_spec
      let onReturn := attained.1
      let native := attained.2
      let old : HeaderExterior layout₁ p.bits := (HeaderExterior.changeLayout layout₁ wire same p.bits).symm origin
      let x := Subtype.mk old.val (cal.frozenSites_header_boot oper.grid qpos position chart reader chargeFit hold₁ live p old).choose
      let T := fun v => (B x v).start
      fun (active : PinStart.JointPrefix (planner₁).id T) (digitsAt : ∀ v, (active v).1=digits(i) v) =>
        let request := post x active u p (old.property hold₁).symm
        have originalPin : digits(i) u = (active u).1 := (digitsAt u).symm
        let geometry := (geometryFromNative% (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit)
          oper.routing values hist u native.2.2.1 native.2.2.2.1 native.2.2.2.2.1 onReturn).down
        let receipt := issuedField% receipt site
        show Nonempty (FragmentRows.WriterPostRequest.PublishedWriter frameAt origin request.1) from
          ⟨writerAtGuess% originalPin request.2.1.symm
            (show old.val = x.val from rfl) (by rfl) (issuedField% geometryMemory onReturn) native.2.2.1
            (issuedField% directory (issuedField% projection selected)) geometry.2.2
            (issuedField% epoch site) (issuedField% published site) (issuedField% history receipt)
            ((recordedWriters% selected) origin u) stages.2.2.2.2⟩⟩


/-- Reconstruct the calendar post writer from a returned family of physical sites,
at each exterior and team, when its signed prefix has the originally issued digits. -/
theorem SignedCalendarAt.publishedWriterForReturnedSites
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) :
    (returnedWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).1 :=
  (returnedWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).2


set_option cleanup.letToHave false in
private noncomputable def physicalLookupWriterEvidence
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) : PSigma (fun claim : Prop => claim) :=
  let original := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let all := cal.publishedWriterForReturnedSites oper qpos position chart reader chargeFit values h i hist claim raw allowed
  ⟨_, atOriginalFrame% all original⟩

/-- The specific installed calendar lookup has its original physical post writer
on every returning prefix with those digits. -/
theorem SignedCalendarAt.publishedWriterForPhysicalLookup
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) :
    (physicalLookupWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).1 :=
  (physicalLookupWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).2

end Diagonal

end BorderVNP
end Computability
end OAI
end
