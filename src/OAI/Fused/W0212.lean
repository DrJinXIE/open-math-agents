-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0191
import OAI.Fused.W0203
import OAI.Fused.W0154
import OAI.Fused.W0172
import OAI.Fused.W0204
import OAI.Fused.W0169
import OAI.Fused.W0035
import OAI.Fused.W0206
import OAI.Fused.W0205
import OAI.Fused.W0176

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarProtectedLead
section
/-! # The lead reader of the actual calendar deployment -/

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

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical


local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "qp" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size₁)
  (budget₁+6) w₁ (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "gp" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size₁)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

/-- Any positive boot on the calendar's own signed deployment has a
protected lead reader at the selected live column. Its room and startup
clock come from the original grid and from the selected native finish
address bounds. -/
noncomputable def SignedCalendarAt.frozenProtectedLead
    {ctl fitReserve fitAxes fitGroups fitCap : ℕ}
    (address : (selectedTask).FinishAddresses initial₁ ctl fitReserve fitAxes fitGroups fitCap w₁ w₁ qp gp reader.gates)
    (teams : (selectedTask).cube.teams=R₁+1) :=
  let W := cal.frozenWitness
  let named := W.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
  let P := (withStartup (signedBody (cube.cubeID paid))).program
  let blank := TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
  let checked := cal.frozenBootBounds grid qpos position chart reader chargeFit
  reader.deployedLeadPacketAt prog₁ P blank (geo₁).fits W position sites edges ports copies₁
    ((fan S)^T₁) header layout₁ ((located₁).raw.reserve ceiling₁) selectedTask (TeamScales.exterior ξ₁ r₁ (l+1))
    (cal.frozenRouteBlock chart reader chargeFit) checked.1 checked.2.2.2.2.1 checked.2.2.2.2.2.1
    checked.2.2.2.2.2.2.1 checked.2.1 checked.2.2.1 checked.2.2.2.1 teams (teams ▸ address.teamsFit)
    address.position address.endFit le_rfl (fun _ => cal.frozen_unit_clock chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCompletedPacket
section
/-! # Completed packets on the calendar’s actual supported prefix -/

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
set_option Elab.async false
set_option maxHeartbeats 2600000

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

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical


local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "qp" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size₁)
  (budget₁+6) w₁ (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "gp" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size₁)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "machine" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "sewn" => CellEntries.SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1)
  (prog₁) (geo₁).fits ((selectedSites).enrichedFree prog₁ machine (l+1) ec₁ ℓ₁) pins₁
local notation3 (prettyPrint := false) "scalars" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "live" h => (boxPinCodec (pairedTableParameters (l+1) size₁)
  reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "chosenBoot" z:arg => (cal.frozenSites_boots grid qpos position chart reader chargeFit
  (cal.frozenRouteBlock chart reader chargeFit)).2.choose z

/-- Complete a guarded source packet on the exact boot chosen by the calendar
for this Fourier column. What remains after fixing its feasible native layout
is the jointly reached continuation and prepared prefix, its checked completion,
the lead team's kept words and the decoder's original pin digits. -/
noncomputable def SignedCalendarAt.frozenCompletedPacketAt
    {constraintDir : Packing.Directory.Layout} {ctl res nAxis groups cap wp wd digits outside publicCost localCost fee : ℕ}
    (feasible : (selectedTask).DeployedFeasiblePost initial₁ constraintDir ctl res nAxis groups cap w₁ qp gp reader.gates
      pins₁ r₁ wp wd digits outside publicCost localCost fee (R₁+1) (pairedTableParameters (l+1) size₁) scalars)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    reader.SupportedColumnPackets selectedTask initial₁ _ (live h) (chosenBoot (live h))
      (selectedSites).limit.val (selectedSites).burst.val le_rfl := by
  apply ChosenReader.completedPacketAtSupported
  · intro x
    exact cal.frozenProtectedLead grid qpos position chart reader chargeFit feasible.addresses feasible.teamCount
      (live h) x ((chosenBoot (live h)) x 0)
  · exact feasible.parametersAt
  · exact feasible.scalarsAt.symm
  · exact feasible.teamCount

/-- On the deployed Fourier column, a single guarded completion supplies its
actual checked packet and every exact original column count to the issued
calendar executor. -/
theorem SignedCalendarAt.frozenGuardedPacketsAt
    {constraintDir : Packing.Directory.Layout} {ctl res nAxis groups cap wp wd digits outside publicCost localCost fee : ℕ}
    (feasible : (selectedTask).DeployedFeasiblePost initial₁ constraintDir ctl res nAxis groups cap w₁ qp gp reader.gates
      pins₁ r₁ wp wd digits outside publicCost localCost fee (R₁+1) (pairedTableParameters (l+1) size₁) scalars)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    reader.GuardedDecodedColumn selectedTask initial₁ _ (live h) (chosenBoot (live h))
      (selectedSites).limit.val (selectedSites).burst.val le_rfl := by
  apply ChosenReader.guardedPacketsAtDecoded
  · intro x
    exact cal.frozenProtectedLead grid qpos position chart reader chargeFit feasible.addresses feasible.teamCount
      (live h) x ((chosenBoot (live h)) x 0)
  · exact feasible.parametersAt
  · exact feasible.scalarsAt.symm
  · exact feasible.teamCount


end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFinishShape
section
/-! # The actual sort widths and published directories of the calendar gate table -/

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
set_option maxHeartbeats 4800000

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

open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open GeometryAdviceRate

/-- The two sort depths that fix the native output arity also define the
physical directories stored in the same public gate table. The descriptor
sort reserves its spare receiving cell and its original chunk list. -/
theorem SignedCalendarAt.locatedGateTable_finishShape (initial : StartupArena) :
    let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
    let cables := (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
    let live := (R₁+1)*tiles
    let marked := BottomReports.BundleSort.markedDepth cells J₁
    let t := cal.locatedGateTable grid qpos position initial
    let dest := Allocation.dest (initial.next+7*(dir₁).candidates) cap₁ ceiling₁ t.outputs w₁
    let ctl := controlsBase dest cables cells J₁ live
    let start := Retained.packetBase dest cables cells J₁ live 37
    ∃ wp wd chunks, t.outputs=signedGridOutputCount cables cells J₁ live 37 (Total wp wd)+(2^marked+2^marked) ∧
      t.directories=GeometryDirectories.published start wp wd (cells+1) chunks ctl (Total wp wd) marked ∧
      Total wp wd ≤ t.outputs := by
  intro cells cables live marked t dest ctl start
  refine ⟨_,_,_,rfl,rfl,?_⟩
  exact ((((Nat.le_add_left _ 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
    (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFinishSortShape
section
/-! # The original concrete sort dimensions of the selected calendar table -/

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
set_option maxHeartbeats 4800000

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

open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open GeometryAdviceRate

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation "live₁" => (R₁+1)*tiles
local notation "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat tape₁ order₁ position copies₁

local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes dir₁ rfl num₁ grid.sites_pos
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation "tagCap₁" => ProgramSchemas.signedTagCapacity (e:=paid)
local notation "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local notation3 (prettyPrint := false) "tpl₁" "(" hs "," hf ")" => template sources₁ last₁ boxes₁ hs hf priv₁ reports₁

/-- The public sort depth, descriptor sort depth and number of chunks
used by the terminal packet from this very seed tape. -/
noncomputable def SignedCalendarAt.frozenPacketSortShape : ℕ × ℕ × ℕ := by
  have lit := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output (tape₁) lit grid.link_eq.symm
    (order₁) position description grid.sites_pos
  dsimp only at inputs
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at inputs
  let tpl := tpl₁(inputs.2.2.2.2.choose,inputs.2.2.2.2.choose_spec.choose)
  exact (tpl.publicDepth,tpl.chunkDepth,tpl.chunkLabels.length)

/-- All admissible proofs of the schema tag bounds give exactly the
same two sort depths and original chunk count on the deployed template. -/
theorem SignedCalendarAt.frozenPacketSortShape_eq
    (hs : ∀ j, ((sources₁).tags j).length≤tagCap₁) (hf : ∀ j, ((last₁).tags j).length≤tagCap₁) :
    cal.frozenPacketSortShape grid position =
      ((tpl₁(hs,hf)).publicDepth,(tpl₁(hs,hf)).chunkDepth,(tpl₁(hs,hf)).chunkLabels.length) := rfl

/-- The original lowering uses the same concrete sort dimensions in its
output arity and its installed directory, down to the chunk and marker addresses. -/
theorem SignedCalendarAt.locatedGateTable_finishSortShape (initial : StartupArena) :
    let dims := cal.frozenPacketSortShape grid position
    let t := cal.locatedGateTable grid qpos position initial
    let dest := Allocation.dest (initial.next+7*(dir₁).candidates) cap₁ ceiling₁ t.outputs w₁
    let ctl := controlsBase dest cables₁ cells₁ J₁ live₁
    let start := Retained.packetBase dest cables₁ cells₁ J₁ live₁ 37
    t.outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37 (Total dims.1 dims.2.1)+(2^marked₁+2^marked₁) ∧
      t.directories=GeometryDirectories.published start dims.1 dims.2.1 (cells₁+1) dims.2.2 ctl
        (Total dims.1 dims.2.1) marked₁ ∧ Total dims.1 dims.2.1 ≤ t.outputs := by
  intro dims t dest ctl start
  refine ⟨rfl,rfl,?_⟩
  exact ((((Nat.le_add_left _ 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
    (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFeasiblePost
section
/-! # The scanner address and finish budgets of the installed calendar task -/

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
set_option maxHeartbeats 4300000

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

local notation "par₁" => pairedTableParameters (l+1) (size₁)
local notation "cubeEntries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (paid.Entry ⊕ cubeEntries)
local notation "query₁" => Fintype.card (Board.Physical (par₁) (budget₁+6) w₁ (paid.Entry ⊕ cubeEntries))
local notation "guess₁" => Fintype.card (Guess (Fin (par₁)) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))


open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open TeamContraction.JointHeader RoutingISA.Evaluator.ScheduleClock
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
local notation3 (prettyPrint := false) "start₁" => Retained.packetBase dest₁ cables₁ cells₁ J₁ live₁ 37
local notation "digits₁" => Nat.clog 2 (r₁*(2*l+1)+1)
local notation "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local notation "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local notation "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊

private theorem placed_ranges (task : SignedTaskArena.Layout) (a : StartupArena)
    (candidates reserve gates originals live p d depth chunks field w outputs : ℕ)
    (shape : outputs=signedGridOutputCount task.cube.cables task.cube.cells originals live 37 (Total p d)+(2^depth+2^depth)) :
    let fresh := a.next+7*candidates
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctl := controlsBase dest task.cube.cables task.cube.cells originals live
    let start := Retained.packetBase dest task.cube.cables task.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (task.cube.cells+1) chunks ctl (Total p d) depth
    task.cube.header.header=Allocation.stop fresh reserve gates outputs field w →
    task.p.sorted=dirs.sorted → task.p.padded=dirs.padded → task.cube.cells≤task.p.report.cells →
    task.SparsePlacement a.frame ctl ∧ task.p.sorted+task.p.padded≤task.cube.header.packetBase ∧
      ctl+37≤task.cube.header.packetBase ∧ a.next≤ctl ∧ a.next≤task.p.sorted := by
  subst outputs
  intro fresh dest ctl start dirs base sorted padded cells
  obtain ⟨location,safe,space⟩ := Retained.signed_finish_directories task a candidates reserve gates originals
    live p d depth field w chunks base sorted padded cells
  have startBelow : a.next+7*candidates≤dest := by dsimp only [dest,fresh,Allocation.dest,Allocation.temp]; omega
  have ctlAbove : a.next≤ctl := ((Nat.le_add_right ..).trans startBelow).trans (by dsimp only [ctl,controlsBase,bases]; omega)
  have sortedAbove : ctl≤task.p.sorted := by
    rw [sorted]
    change ctl≤(ctl+37)+(2^p+2^p)
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨location,safe,space,ctlAbove,ctlAbove.trans sortedAbove⟩

/-- The physical calendar's own sort arrays, pinned reader and declared cube
share these finish bounds at the chosen length. The two batch inequalities
were measured before the field chart or execution was selected. -/
theorem SignedCalendarAt.frozenDeployedFeasiblePostOfShape
    (rates : CalendarPostRateAt cube b φ q adv c charge (l+1))
    {wp wd chunks : ℕ}
    (arity : (located₁).outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37 (Total wp wd)+(2^marked₁+2^marked₁))
    (directories : (located₁).directories=GeometryDirectories.published start₁ wp wd (cells₁+1) chunks
      ctl₁ (Total wp wd) marked₁) (total : Total wp wd ≤ (located₁).outputs) :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    task.DeployedFeasiblePost initial₁ dir₁ ctl₁ cap₁ cube.pred symbols₁ headerCap₁ w₁ query₁ guess₁ reader.gates
      pins₁ r₁ wp wd digits₁ (exterior ξ₁ r₁ (l+1)) public₁ local₁ reader.charge (R₁+1) par₁ gadgets := by
  intro task
  have nc : task.cube.cells=cells₁ := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁)=_
    rw [grid.depth_eq]
  have ne : task.cube.cables=cables₁ := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _)=_
    rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
    rfl
  have geometry := placed_ranges task initial₁ (dir₁).candidates cap₁ ceiling₁ J₁ live₁ wp wd marked₁ chunks
    w₁ w₁ (located₁).outputs (by rw [ne,nc]; exact arity)
  dsimp only at geometry
  rw [ne,nc] at geometry
  have sorted : task.p.sorted=(located₁).directories.sorted := rfl
  have padded : task.p.padded=(located₁).directories.padded := rfl
  obtain ⟨place,sortBound,ctlBound,above,protectedSort⟩ := geometry rfl
    (sorted.trans (congrArg GeometryDirectories.sorted directories))
    (padded.trans (congrArg GeometryDirectories.padded directories)) (nc ▸ (le_rfl : task.cube.cells≤task.p.report.cells))
  have saved := cal.frozenTask_room grid qpos position chart reader chargeFit
  have endFit : task.endAddress w₁ query₁ guess₁ reader.gates<2^w₁ := saved.2.1
  have fits := task.finish_word_room endFit
  have hdr : (initial₁).header=PositiveFields.width cap₁ cube.pred symbols₁ headerCap₁ task.cube.teams task.dim w₁ :=
    (cal.frozenLayout_fields chart reader chargeFit).1
  have addrFit : task.FinishAddresses initial₁ ctl₁ cap₁ cube.pred symbols₁ headerCap₁ w₁ w₁ query₁ guess₁ reader.gates :=
    ⟨endFit,saved.2.2.1,hdr,le_rfl,fits.1,fits.2.1,fits.2.2.1,place,sortBound,ctlBound,rfl,rfl,rfl,
      fun z => (Fintype.equivFin (paid.Entry ⊕ cubeEntries) (.inr z)).isLt,above,protectedSort⟩
  obtain ⟨slots,rectangle⟩ := rates l rfl chart reader chargeFit
  have ξsmall : (ξ₁) ≤ 1 := by linarith [scales.tau_small,scales.alpha_small]
  have budgets := post_window_capacities (a:=cube.pred+1) (D:=E+2) (α:=scales.α) (ξ:=ξ₁)
    (Nat.succ_pos l) (stretch_one b.ρ (l+1)) (Nat.succ_pos (R₁)) ξsmall addrFit.wordPos addrFit.wordPos
    total (located₁).packet_bound slots
  have copied : reader.packetBitCount≤r₁ := (cal.frozenBootBounds grid qpos position chart reader chargeFit).2.1
  have count : reader.packetBitCount=w₁*(6+3*reader.gates+query₁+81)+pins₁ := rfl
  have arena := reader.frozenTask_startupArena geo₁ ℓ₁ (layout₁).header
  have literalPositive : 1≤literal scales.α (l+1) := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast Nat.succ_pos l : 1≤((l+1:ℕ):ℝ))
      (show 0≤1-(scales.α:ℝ)/3 by linarith [scales.alpha_small]))
  refine ⟨addrFit,⟨slots,rectangle,budgets.1,budgets.2.1,budgets.2.2⟩,rfl,rfl,rfl,rfl,cube.block_pos,
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _),?_,?_,?_,saved.2.2.2.2.1⟩
  · intro pp lp
    exact Nat.add_le_add_right ((dir₁).directory_length_le pp lp) _
  · change (6+3*reader.gates+query₁)*w₁ ≤ reader.packetBitCount
    rw [count,Nat.mul_comm (6+3*reader.gates+query₁)]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  · have extent : (initial₁).count = r₁*literal scales.α (l+1) := congrArg StartupArena.count arena
    exact (((Nat.le_add_left ..).trans (count ▸ copied)).trans (Nat.le_mul_of_pos_right _ literalPositive)).trans_eq extent.symm

/-- On the deployed calendar the calibrated finish uses the actual private
scanner, the two installed sort depths and the common pin banks. -/
theorem SignedCalendarAt.frozenDeployedFeasiblePost (rates : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let dims := cal.frozenPacketSortShape grid position
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    task.DeployedFeasiblePost initial₁ dir₁ ctl₁ cap₁ cube.pred symbols₁ headerCap₁ w₁ query₁ guess₁ reader.gates
      pins₁ r₁ dims.1 dims.2.1 digits₁ (exterior ξ₁ r₁ (l+1)) public₁ local₁ reader.charge (R₁+1) par₁ gadgets := by
  intro dims task
  obtain ⟨arity,placed,total⟩ := cal.locatedGateTable_finishSortShape grid qpos position initial₁
  exact cal.frozenDeployedFeasiblePostOfShape grid qpos position chart reader chargeFit rates arity placed total

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarWriterFinishWindows
section
/-! # Finish windows at the dimensions read by the physical writer -/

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
set_option maxHeartbeats 4300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "ξ₁" => (scales.τ : ℝ)/5

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


open RoutingISA.Evaluator.ScheduleClock

/-- The native writer uses the deployed sort depths and power digits, with
its public and local work computed from the cube stored in the task. -/
theorem SignedCalendarAt.frozenWriterFinishWindows
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let dims := cal.frozenPacketSortShape grid position
    task.FinishWindows r₁ w₁ dims.1 dims.2.1 (Nat.clog 2 (r₁*(2*l+1)+1)) (exterior ξ₁ r₁ (l+1))
      ⌈publicWork (task.cube.n+1) scales.α r₁ (l+1) (R₁+1)⌉₊
      ⌈localWork (task.cube.n+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊ reader.charge := by
  intro task dims
  have axis : task.cube.n = cube.pred := rfl
  rw [axis]
  exact (cal.frozenDeployedFeasiblePost grid qpos position chart reader chargeFit rate).windows

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarArgumentBudget
section
/-! # The chosen argument budget at the actual number of calendar teams -/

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
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local notation3 (prettyPrint := false) "wired₁" => CellEntries.SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁)
  (width:=w₁+1) prog₁ (geo₁).fits free₁ pins₁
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


/-- The selected argument window uses the same native team count and width as
the funded window on the original calendar. -/
theorem JointSchedule.normalizedArgumentBudget :
    (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls=(selectedCost).argumentsCalls := by
  unfold EpochScales.chosenSignedWindows EpochScales.signedWindows
  rw [(b.sizes (Nat.succ_pos l)).1]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedFinishAddresses
section
/-! # Reader finish addresses on the actual issued report control rectangle -/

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
set_option maxHeartbeats 4300000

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

local notation "par₁" => pairedTableParameters (l+1) (size₁)
local notation "cubeEntries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (paid.Entry ⊕ cubeEntries)
local notation "query₁" => Fintype.card (Board.Physical (par₁) (budget₁+6) w₁ (paid.Entry ⊕ cubeEntries))
local notation "guess₁" => Fintype.card (Guess (Fin (par₁)) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))


open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open TeamContraction.JointHeader RoutingISA.Evaluator.ScheduleClock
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
local notation3 (prettyPrint := false) "start₁" => Retained.packetBase dest₁ cables₁ cells₁ J₁ live₁ 37
local notation "digits₁" => Nat.clog 2 (r₁*(2*l+1)+1)
local notation "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local notation "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊

local notation3 (prettyPrint := false) "issued" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "actualTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "actualOrigin" => Allocation.dest ((initial₁).next+7*(issued).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁

set_option cleanup.letToHave false in
/-- The observed header dimensions and the actual source directory point at
the same reader and sparse-call placement after the last registered report. -/
theorem SignedCalendarAt.frozenIssuedFinishAddresses (rates : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := actualTask
    let ctl := controlsBase actualOrigin task.cube.cables task.cube.cells (issued).entries ((issued).teams*(issued).sites)
    task.FinishAddresses initial₁ ctl task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      w₁ w₁ query₁ guess₁ reader.gates := by
  intro task ctl
  have nc : task.cube.cells=cells₁ := by
    change (actualTask).cube.cells=_
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    rfl
  have ne : task.cube.cables=cables₁ := by
    change (actualTask).cube.cables=_
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    change (boundary S (d₁+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) (d₁+1))=_
    rw [grid.tiles_eq,Nat.mul_assoc]
    rfl
  have origin := (cal.frozenIssuedPlacement grid qpos position chart reader chargeFit).2.2.1
  have same : ctl=ctl₁ := by
    dsimp only [ctl]
    rw [origin,nc,ne]
    rfl
  have dims : task.cube.header.profile=cap₁ ∧ task.cube.n=cube.pred ∧ task.cube.header.d=symbols₁ ∧
      task.cube.header.cap=headerCap₁ := by
    change (actualTask).cube.header.profile=cap₁ ∧ (actualTask).cube.n=cube.pred ∧
      (actualTask).cube.header.d=symbols₁ ∧ (actualTask).cube.header.cap=headerCap₁
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [same,dims.1,dims.2.1,dims.2.2.1,dims.2.2.2]
  exact (cal.frozenDeployedFeasiblePost grid qpos position chart reader chargeFit rates).addresses

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPublishedBanks
section
/-! # The published reader input on the actual calendar boot and supported prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- The original boot family recovers its published source on every team,
for every returning joint prefix and its actual observed header. -/
def PublishedReadbackFamily {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (A : StartupArena) (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (dest entries indices : ℕ) : Prop :=
  ∀ x (active : PinStart.JointPrefix task.id (fun u => (boot x u).start)) u
      (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim w), p.bits=observed L x.val fixed →
      BootedPinStart.PublishedSourceReadback task (boot x) active u A p dest entries indices

end TeamContraction.ProcessorSlots.BootedPinStart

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
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))


local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
local notation3 (prettyPrint := false) "seedStrings" => (cal.frozenWitness).seedLiteralMatrix position tag₁ sites₁ edges₁ ports₁
  copies₁ ((fan S)^T₁) (header*logWidth (r₁) (l+1))


open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "address₁" => fun u : Fin (R₁+1) => (initial₁).unitAddresses ad₁ (packet₁ u)
local notation3 (prettyPrint := false) "frame₁" u => (wired₁).transferFrame u (layout₁).header (initial₁).broadcastBase
local notation "first₁" => freeStartWith prog₁ r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "stripeStart" => Allocation.stripe fresh₁ cap₁ (table₁).size (located₁).outputs w₁
  ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "bits₁" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=w₁) fresh₁
  (Allocation.packed fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) table₁
  (fun i => (initial₁).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "raw₁" => SignedTaskArena.rawAddress initial₁ (selectedTask).cube.header.profile
  (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
local notation3 (prettyPrint := false) "full₁" u => signedProfileExtension selectedTask (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells raw₁ (Fin.val u) w₁ fresh₁ cap₁
  (table₁).size (located₁).outputs w₁ ((initial₁).literal/4) stripe₁

local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation "query₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁)) (budget₁+6) w₁
  (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))

private theorem startupTeams_word (area : StartupArena) {w : ℕ} (hp : 0<area.processors) (hl : 0<area.link)
    (fit : area.next<2^w) : area.teams<2^w := by
  have width : area.teams-1 ≤ area.stride :=
    (Nat.le_mul_of_pos_right _ hl).trans (Nat.le_add_left _ _)
  have start : area.stride ≤ area.frame := Nat.le_mul_of_pos_left _ hp
  dsimp only [StartupArena.next, StartupArena.hbase, StartupArena.ibase, StartupArena.broadcastBase, StartupArena.dense] at fit
  omega

/-- The frozen reference packet contains all signed routing, cube and scanner words
of the actual board at this team. -/
theorem SignedCalendarAt.frozenPublicationLiteral (u : Fin (R₁+1)) :
    (packet₁ u).extension=full₁ u := by
  exact signed_geometry_packet selectedTask (signedBudgetWords w₁ outside₁) directory₁ origin₁
    (selectedTask).cube.cables (selectedTask).cube.cells raw₁ u.val w₁ fresh₁ cap₁ (table₁).size (located₁).outputs
    w₁ ((initial₁).literal/4) stripe₁

/-- The pin layout in the original calendar boot is the layout used by the
native packet, including the offset of its reference strip. -/
theorem SignedCalendarAt.frozenPublicationPinLayout (u : Fin (R₁+1)) :
    ((initial₁).operands u ad₁ (packet₁ u)).layout =
      (wired₁).pinLayout u ((address₁ u).ibase) ((address₁ u).hbase) ((address₁ u).starbase) := rfl

/-- Protected words and pointers at the observed headers of the calendar's selected
boot family, for every simultaneous returning prefix. -/
def SignedCalendarAt.PublishedBanks (fixed : Routing.Block (R₁+1)) (live : Fin pins₁ → Bool) : Prop :=
    BootedPinStart.PublishedReadbackFamily selectedTask
      ((cal.frozenSites_boots grid qpos position chart reader chargeFit fixed).2.choose live)
      initial₁ layout₁ fixed origin₁ (6+3*reader.gates+query₁) pins₁

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9200000 in
/-- At the original issued prefix, the calendar publication's source recovers
both protected banks and the installed extended pointer array. The decoded
header is the one recorded on the original exterior. -/
theorem SignedCalendarAt.frozenPublishedReadback (fixed : Routing.Block (R₁+1)) (live : Fin pins₁ → Bool) :
    cal.PublishedBanks grid qpos position chart reader chargeFit fixed live := by
  let chosen := cal.frozenSites_boots grid qpos position chart reader chargeFit fixed
  intro x active u p same wire₀ hdr₀ len₀ pub₀ op₀ regs₀ mem₀ who sourceFrame site proto amount route owned
  have bounds := cal.frozenBootBounds grid qpos position chart reader chargeFit
  have room := cal.frozenTask_room grid qpos position chart reader chargeFit
  have count : R₁+1<2^w₁ := startupTeams_word (initial₁) (by
    change 0<r₁
    exact stretch_one b.ρ (l+1)) (grid.block_pos.trans_le (grid.block_le.trans_eq grid.link_eq)) bounds.2.2.1
  exact reader.deployed_published_source_banks (R:=R₁) (r:=r₁) (rw:=w₁) (pinWidth:=budget₁+6)
    (s:=size₁) (k:=l) (ec:=ec₁) («a»:=a₁) (link:=ℓ₁) («axes»:=axes) (d:=d₁) (gridOrder:=order₁)
    prog₁ program₁ blank₁ (geo₁).fits cal.frozenWitness position sites₁ edges₁ ports₁
    copies₁ ((fan S)^T₁) header layout₁ table₁ selectedTask outside₁ fixed
    bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 rfl count room.2.2.1 room.2.1
    (fun i => ⟨(chosen.1 i).1,cal.frozenPacketClock grid qpos position chart reader chargeFit i⟩)
    live x (chosen.2.choose live x) active u p same sourceFrame site owned

end Diagonal

end BorderVNP
end Computability
end OAI
end
