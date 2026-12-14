-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0191
import OAI.Fused.W0141
import OAI.Fused.W0131
import OAI.Fused.W0192
import OAI.Fused.W0183
import OAI.Fused.W0098
import OAI.Fused.W0106
import OAI.Fused.W0178
import OAI.Fused.W0094
import OAI.Fused.W0167
import OAI.Fused.W0153
import OAI.Fused.W0159
import OAI.Fused.W0193
import OAI.Fused.W0169
import OAI.Fused.W0185
import OAI.Fused.W0196

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReportInventory
section
/-! # Original-bundle capacity of the deployed signed reader -/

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

open Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "trueTask" => cal.frozenTask grid qpos position chart reader chargeFit

/-- The installed calendar task and the chosen source report use the same
cube arena, included scalar ID deck, signed allocation and all 37 controls. -/
theorem SignedCalendarAt.frozenTask_eq_selected :
    let V := CoverScale.sites (Epoch.Cube D) (d₁+1)
    let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
    let arenaBase := GeometryAdvice.Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁
      (located₁).outputs (w₁) (w₁)
    let arena := (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet scales.α (l+1))
      ((R₁+1)*exterior (ξ₁) (r₁) (l+1)) cells ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*V))
      (dir₁).candidates (R₁+1) (r₁) (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
    let params := SignedTaskArena.physicalParameters arena (located₁).directories (l+1) ((fan S)^T₁*V)
      (seedSiteCapacity (l+1) (r₁) axes (d₁)) (pairedTableParameters (l+1) (size₁))
      (Nat.clog 2 ((r₁)*(2*l+1)+1))
      (Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)) (w₁)
      (header*logWidth (r₁) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁)
        (Fintype.card (Direction axes))))
    trueTask=SignedTaskArena.Layout.mk arena (cube.cubeID paid) params := by
  exact b.frozenSignedTask_eq_selected cube (size₁) header (initial₁) (dir₁) cap₁ ceiling₁ (located₁).outputs
    (w₁) (located₁).directories rfl rfl rfl grid.depth_eq rfl rfl rfl
      (Fintype.equivFin ((Epoch.Cube D) → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))

set_option maxHeartbeats 2000000 in
/-- The chosen site's actual task has room for the original report census at
each owner, each marked one-copy body, and the full expanded use sum. The
addresses and the transmitted use bits are the ones in the original roster. -/
theorem SignedCalendarAt.frozenReportInventory
    {bundles names countCases ce ca : ℕ}
    (original : Fin bundles ≃ Fin ((fan S)^T₁) × (Fin axes → Deck (d₁+2)))
    (code : PairedParameters l (size₁) ↪ ℕ)
    (siteID : (cal.frozenWitness.routedFine position).Site ↪ Fin names)
    (edgeID : (cal.frozenWitness.routedFine position).Edge ↪ Fin countCases)
    {np : ℕ} (portID : Fin (r₁) × Fin (publicWidth (tape₁)) ↪ Fin np)
    (channels : ((Fin axes → Deck (d₁+2)) × Direction axes) ↪ Fin ce)
    (groups : Fin tiles ↪ Fin ca) (slot base : Fin bundles → ℕ) (bank : Fin bundles → ℕ → Bool)
    {cells : ℕ} (owner : Fin bundles → Fin cells) :
    let source := fun i : Fin bundles => cal.frozenWitness.seedUseBundle position code siteID edgeID portID channels groups
      (original i).2 (slot i) (base i) (copies₁) (bank i)
    (∀ c : Fin cells, supplementWords ((Packing.BundleDirectory.sourceRows owner c.val).map source)≤(trueTask).p.report.supplementStride) ∧
    (∀ i,(source i).positions.length≤(trueTask).p.report.marked) ∧
    (∑ i,(source i).useCount)=(trueTask).p.report.uses := by
  exact b.frozenReportBundle_room cube cal.frozenWitness position original code siteID edgeID portID channels groups
    slot base bank (initial₁) (dir₁) header cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories rfl
    grid.depth_eq.symm rfl grid.count owner

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCommonFrame
section
/-! # The common physical report frame of the frozen signed calendar -/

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
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "blank₁" =>
  TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

/-- Register zero of each deployed calendar team contains the natural startup
frame. The size bound rules out truncation when this address is made a word. -/
theorem SignedCalendarAt.frozenSites_frame (u : Fin (R₁+1)) :
    ((selectedSites).publicWords u 0).val=(initial₁).frame := by
  have room := (cal.frozenTask_room grid qpos position chart reader chargeFit).2.2.2.2.1
  have operands := reader.deployed_publicOperands prog₁ P₁ blank₁ (geo₁).fits W₁ position sites₁ edges₁ ports₁
    copies₁ ((fan S)^T₁) header layout₁ table₁ selectedTask outside₁ u
  have value := congrArg (fun pub : Arg → Word w₁ => (pub 0).val) operands
  exact value.trans (Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt room))

/-- All report layouts of the installed evaluator use the same starting frame. -/
theorem SignedCalendarAt.frozenSites_frames :
    (fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val) = fun _ => (initial₁).frame :=
  funext (cal.frozenSites_frame grid qpos position chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCanonicalPaths
section
/-! # All canonical original histories return on the selected calendar -/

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
local notation3 (prettyPrint := false) "emission₁" late => SeedPlan.locatedFrozenEmission (tape₁) (order₁) position
  cal.frozenWitness cube b (initial₁) l (size₁) coeff grid.count grid.block_pos (grid.block_le.trans_eq grid.link_eq)
  grid.sites_pos inputs₁ late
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


open CellMacro.Generator RoutingISA.CompactMachine
open private profilePaths_eq from OAI.Fused.B0358

local notation3 (prettyPrint := false) "registers₁" => (physical₁).registers
local notation3 (prettyPrint := false) "mac₁" => TeamSiteEvents.macros (w:=w₁) (siteLibrary SparseExterior.driver) (nativeClock (l+1))
local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local notation3 (prettyPrint := false) "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "loc₁" => fun j : Fin (R₁+1) => ReaderPlacement.inArena initial₁
  (placed₁ j).valuation (placed₁ j).entry (placed₁ j).totals (fields₁ j)
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
local notation3 (prettyPrint := false) "seedStrings" => (cal.frozenWitness).seedLiteralMatrix position tag₁ sites₁ edges₁ ports₁
  copies₁ ((fan S)^T₁) (header*logWidth (r₁) (l+1))

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 9000 in
/-- The code of a specified original history suffices to construct all of its
returning pin paths, including the true stored boot fields, the measured clock
and every word of the installed signed geometry packet. -/
theorem SignedCalendarAt.frozenSites_canonical_paths
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (encoded : ((code₁ values) h).val=p.profile) (wire : HeaderExterior layout₁ p.bits)
    (u : Fin (R₁+1)) (pin : Fin pins₁ → Bool) (mac : TeamOpcode.Macros w₁ 8) (bank : Bank w₁) :
    let op := reader.siteOperandsWith prog₁ program₁ ordinary₁ loc₁ (geo₁).fits (layout₁).header u
    let pk := packet₁ u
    let pub := (physical₁).publicWords u
    let F := (wired₁).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
    let frame := (wired₁).transferFrame u (layout₁).header op.broadcastBase
    let mem := processorMemory F w₁
    let time := jointBudget pk.bits.length w₁+frame.readTicks+2+((pinSetup.slots+17*op.layout.count+1)+
      GeometryAdviceRate.ticks ceiling₁ cap₁ (located₁).outputs w₁ w₁)
    ∃ fields : Pins.ProcessorFields ((initial₁).operands u ad₁ pk).layout, HEq fields F ∧
      ProfilePaths (withStartup pinGeometry) op.layout.guessWidth pub mac bank mem True time origin₁
        (nativeTableWords (table₁) ((code₁ values) h).val)
        (BootResidence (F:=fields) initial₁ u ad₁ pk frame op.advice pub mac p.bits mem bank) := by
  intro op pk pub F frame mem time
  have room := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have size := (located₁).reserved_size
  have address := room.2.2.2.2.1
  rw [size] at address
  have header := (cal.frozenLayout_fields chart reader chargeFit).1
  obtain ⟨fields,align,read⟩ := reader.frozen_profile_chosen_paths_physical prog₁ program₁ ordinary₁ (geo₁).fits
    (fun u => (placed₁ u).valuation) (fun u => (placed₁ u).entry) (fun u => (placed₁ u).totals) (fun u => pin₁ u)
    layout₁ plan₁ tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁ values x₁ wr₁ hm widths₁ slots₁ fit₁
    (emission₁ tape₁).emitter directory₁ ceiling₁ (signedBootStripe (freeStartWith prog₁ r₁ 32 64 w₁ (l+1)))
    (fun _ => []) seedStrings p (located₁).raw_bound (p.bits_length.trans header.symm)
    wire u pin mac bank room.2.2.2.1 room.2.1 le_rfl address h encoded
  have words := (reserved_semantics hist₁ readOrder fit₁ (emission₁ tape₁).emitter x₁ ceiling₁ ((code₁ values) h).val).2
  have dest := congrArg (fun z => Allocation.dest fresh₁ cap₁ z (located₁).outputs w₁) size
  exact ⟨fields,align,profilePaths_eq read Iff.rfl rfl dest.symm words.symm⟩

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 9000 in
/-- The actual local native program returns precisely on the raw codes of the
original histories, for every positive declaration and every exterior carrying it. -/
theorem SignedCalendarAt.frozenSites_valid_iff_code
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (p : headers₁) (wire : HeaderExterior layout₁ p.bits) (u : Fin (R₁+1)) (pin : Fin pins₁ → Bool)
    (mac : TeamOpcode.Macros w₁ 8) (bank : Bank w₁) :
    let op := reader.siteOperandsWith prog₁ program₁ ordinary₁ loc₁ (geo₁).fits (layout₁).header u
    let F := (wired₁).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
    Nonempty (Returns (withStartup pinGeometry) ((physical₁).publicWords u) mac bank (processorMemory F w₁)) ↔
      ∃! h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index, ((code₁ values) h).val=p.profile := by
  intro op F
  have room := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have size := (located₁).reserved_size
  have address := room.2.2.2.2.1
  rw [size] at address
  have header := (cal.frozenLayout_fields chart reader chargeFit).1
  exact (reader.frozen_profile_positive_sites prog₁ program₁ ordinary₁ (geo₁).fits
    (fun u => (placed₁ u).valuation) (fun u => (placed₁ u).entry) (fun u => (placed₁ u).totals) (fun u => pin₁ u)
    layout₁ plan₁ tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁ values x₁ wr₁ hm widths₁ slots₁ fit₁
    (emission₁ tape₁).emitter directory₁ ceiling₁ (signedBootStripe (freeStartWith prog₁ r₁ 32 64 w₁ (l+1)))
    (fun _ => []) seedStrings p (located₁).raw_bound (p.bits_length.trans header.symm)
    wire u pin mac bank room.2.2.2.1 room.2.1 le_rfl address).1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFrontRates
section
/-! # Uniform route and header bounds on each selected calendar reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Epoch Packing Diagonal.ExternalSew PackedHistoryCircuit.Normalized
open Filter TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator.ScheduleClock
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar Cover

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) {hm : 0 < m} {adv : ℕ → ℕ}

/-- The actual common-header width and the native path estimate for all readers of this batch. -/
def CalendarPrefixRatesAt (c charge n : ℕ) : Prop :=
  CoreAt scales.α ((scales.τ:ℝ)/5) n ∧
      ∀ {l : ℕ}, n=l+1 → ∀ {header C A₀ a B₀ b₀ J j coeff addr power cut factor : ℕ}
        (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
        {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
          (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
          (adv (adviceScale b.σ b.ρ (l+1))+6))
        (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge),
        ((cal.frozenLayout chart reader chargeFit).header:ℝ) ≤ stretch b.ρ (l+1)*((l+1:ℕ):ℝ)^(24/25:ℝ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 500000 in
/-- One cutoff controls the true link header and the route evaluator for all physical
calendar readers at every later length. -/
theorem JointSchedule.eventually_calendar_prefix_rates (poly : PolynomiallyBounded adv) (c charge : ℕ) :
    ∀ᶠ n : ℕ in atTop, CalendarPrefixRatesAt cube b φ q (hm:=hm) (adv:=adv) c charge n := by
  have positive : 0 < (scales.α:ℝ) := by exact_mod_cast scales.alpha_pos
  have route := eventually_core_at (α:=(scales.α:ℝ)) (ξ:=(scales.τ:ℝ)/5) (by linarith [scales.tau_small])
  filter_upwards [route,b.eventually_common_route_header (aux:=φ ∘ cube.table) (q:=q) cube adv poly c charge] with n core fit
  unfold CalendarPrefixRatesAt
  refine ⟨core,?_⟩
  intro l eqn header C A₀ a B₀ b₀ J j coeff addr power cut factor cal ord common chart prime alg reader chargeFit
  subst n
  rw [(cal.frozenLayout_fields chart reader chargeFit).1]
  exact (fit.2 chart reader chargeFit).2.1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenExecutionRange
section
/-! # A common length threshold for the signed processor's public and private runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover ExternalSew PackedHistoryCircuit.Normalized SelectedSchedule VPVNP TeamScales
open Packing.DeckGrid Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Packing TeamContraction.ProcessorSlots
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k header : ℕ) {hm : 0 < m}

local notation3 (prettyPrint := false) "slots₁" => (CubeConstants.install (cube.cubeID G)).slots
local notation3 (prettyPrint := false) "arguments₁" =>
  Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "finish₁" =>
  ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width arguments₁
local notation3 (prettyPrint := false) "reader₁" =>
  Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

/-- The same length serves the original signed grid, the two marked sort
banks, the actual argument construction and every charged residue reader. -/
structure FrozenExecutionAt (n : ℕ) : Prop where
  grid : LocatedSignedGridAt cube b header n
  front : LocatedTableFrontAt cube b (E+2) slots₁ finish₁ reader₁ n
  routing : LocatedFrozenRoutingAt cube b φ q adv c k n
  arguments : LocatedTableArgumentAt cube b n
  startup : CalendarPrefixRatesAt cube b φ q (hm:=hm) (adv:=adv) c k n
  post : CalendarPostRateAt cube b φ q adv c k n
  dictionary : CubeConstants.valueBound (cube.cubeID G) < 2^(b.physical.word n)
  funding : FrozenPrivateFundingAt cube b header n
  scanner : ∀ l size (initial : StartupArena) (dir : Directory.Layout)
        (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
      task.p.siteWidth ≤ b.physical.word n ∧ task.p.siteWidth + task.p.bodyCap < 2^b.physical.word n

  bundleSortRoom : let r := stretch b.ρ n
      let T := epochs scales.τ n
      let d := CoverScale.initialDepth (Epoch.Cube D) r n-1
      let axes := Fintype.card (Epoch.Cube D)
      let J := (epochCopies S)^T*GridHosts.tileCount axes d
      let copies := width n scales.α
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      ∀ w ≥ 60*logWidth r n, ∀ cells ≤ r*n,
        copies < 2^w ∧ cap < 2^w ∧ desc < 2^w ∧ 2^Nat.clog 2 J*desc < 2^w ∧
          cells < 2^(60*logWidth r n) ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ 2^w

/-- Choose the common threshold before the field chart, team, residue input
or returned history. The phase coefficients are those of the signed calendar. -/
theorem JointSchedule.eventually_frozen_execution_windows (poly : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, FrozenExecutionAt cube b φ q adv c k header (hm:=hm) n := by
  filter_upwards [b.eventually_located_signed_grid cube header,
    b.eventually_located_table_front cube (E+2) slots₁ finish₁ reader₁ le_rfl,
    b.eventually_located_frozen_routing cube φ q adv c k poly,b.eventually_located_table_argument cube,
    b.eventually_calendar_prefix_rates cube φ q (hm:=hm) poly c k,
    b.eventually_calendar_post_rate cube φ q adv c k poly,b.eventually_signed_dictionary_values G cube,
    b.eventually_frozen_private_funding cube header ((show E+2 ≤ 5*(E+2) by omega).trans (le_max_left _ _)),
    b.eventually_frozen_report_scanner_room cube header,b.eventually_signed_bundle_sort_room header]
    with n grid front routing arguments prefixRate postRate dictionary funding scanner bundleSort
  exact ⟨grid,front,routing,arguments,prefixRate,postRate,dictionary,funding,scanner,bundleSort⟩

/-- For one fixed shortening, select the cube, the actual word and gate
budgets, and a single batch before the field reader. After the advice bound
is given, one length threshold provides the numbered source and the measured
execution windows together. -/
theorem exists_frozen_execution_calendar (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) :
    ∃ cube : FixedCube K, 1 ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∃ scales : EpochScales S (cube.pred+1) 1, ∃ C p coeff A₀ a B₀ b₀ J j : ℕ,
    let g := Fintype.card (G.Entry ⊕ Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) 0
    ∃ b : JointSchedule.{0} scales 2 (max (5*3) p) 1 3076 (breadth+10) 1,
      ∀ cut : ℕ, ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm 8 C A₀ a B₀ b₀ J j coeff addr pow cut f c k factor n ∧
        FrozenExecutionAt cube b φ q f c k 8 (hm:=hm) n := by
  obtain ⟨_,cube,dimension,S,source,chooseScale⟩ := exists_chosen_signed_calendar G φ q hm 1
  obtain ⟨scales,C,p,chooseCoefficient⟩ := chooseScale 1
  obtain ⟨coeff,chooseBatch⟩ := chooseCoefficient 1
  obtain ⟨A₀,a,B₀,b₀,J,j,select⟩ := chooseBatch 0 0 0 0
  obtain ⟨b,_,lengths⟩ := select 1 zero_lt_one
  refine ⟨cube,dimension,S,source,scales,C,p,coeff,A₀,a,B₀,b₀,J,j,b,?_⟩
  intro cut f hf c k factor
  obtain ⟨addr,pow,selected⟩ := lengths cut f hf c k factor
  refine ⟨addr,pow,?_⟩
  filter_upwards [selected,b.eventually_frozen_execution_windows cube φ q f c k 8 (hm:=hm) hf]
    with n calendar windows
  exact ⟨calendar,windows⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFrozenHeaders
section
/-! # Real local acceptance and the clocked signed packet on calendar exteriors -/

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
local notation3 (prettyPrint := false) "emission₁" late => SeedPlan.locatedFrozenEmission (tape₁) (order₁) position
  cal.frozenWitness cube b (initial₁) l (size₁) coeff grid.count grid.block_pos (grid.block_le.trans_eq grid.link_eq)
  grid.sites_pos inputs₁ late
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


open CellMacro.Generator RoutingISA.CompactMachine
open private profilePaths_eq from OAI.Fused.B0358

local notation3 (prettyPrint := false) "registers₁" => (physical₁).registers
local notation3 (prettyPrint := false) "mac₁" => TeamSiteEvents.macros (w:=w₁) (siteLibrary SparseExterior.driver) (nativeClock (l+1))
local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local notation3 (prettyPrint := false) "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "loc₁" => fun j : Fin (R₁+1) => ReaderPlacement.inArena initial₁
  (placed₁ j).valuation (placed₁ j).entry (placed₁ j).totals (fields₁ j)
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
local notation3 (prettyPrint := false) "seedStrings" => (cal.frozenWitness).seedLiteralMatrix position tag₁ sites₁ edges₁ ports₁
  copies₁ ((fan S)^T₁) (header*logWidth (r₁) (l+1))

set_option maxHeartbeats 14500000 in
set_option maxRecDepth 9000 in
/-- A real local geometry return on this calendar's literal tape exists
exactly for a unique original history. Every declaration with that same raw
profile then has the full real signed packet on each of its physical pins.
The packet, its local boot fields and the bound on its return clock refer to
the same actual RAM run. -/
theorem SignedCalendarAt.frozenSites_headers (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (p : headers₁) (first : HeaderExterior layout₁ p.bits) (team : Fin (R₁+1)) (live : Fin pins₁ → Bool) :
    let start := reader.siteOperandsWith prog₁ program₁ ordinary₁ loc₁ (geo₁).fits (layout₁).header team
    let initialFields := (wired₁).processorFields team live first.val start.layout.ibase start.layout.hbase start.layout.starbase
    Nonempty (Returns (withStartup pinGeometry) ((physical₁).publicWords team) mac₁ (registers₁ team)
      (processorMemory initialFields (w₁))) ↔
    ∃! h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index, ((code₁ values) h).val=p.profile ∧
      ∀ (other : headers₁), other.profile=p.profile → ∀ (wire : HeaderExterior layout₁ other.bits) (u : Fin (R₁+1))
        (pin : Fin pins₁ → Bool) (mac : TeamOpcode.Macros w₁ 8) (bank : Bank w₁),
        let op := reader.siteOperandsWith prog₁ program₁ ordinary₁ loc₁ (geo₁).fits (layout₁).header u
        let pk := packet₁ u
        let pub := (physical₁).publicWords u
        let F := (wired₁).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
        let frame := (wired₁).transferFrame u (layout₁).header op.broadcastBase
        let mem := processorMemory F w₁
        let time := jointBudget pk.bits.length w₁+frame.readTicks+2+((pinSetup.slots+17*op.layout.count+1)+
          GeometryAdviceRate.ticks ceiling₁ cap₁ (located₁).outputs w₁ w₁)
        ∃ fields : Pins.ProcessorFields ((initial₁).operands u ad₁ pk).layout, HEq fields F ∧
          ProfilePaths (withStartup pinGeometry) op.layout.guessWidth pub mac bank mem True time origin₁
            (nativeTableWords (table₁) ((code₁ values) h).val)
            (BootResidence (F:=fields) initial₁ u ad₁ pk frame op.advice pub mac other.bits mem bank) := by
  intro start initialFields
  have room := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have size := (located₁).reserved_size
  have address := room.2.2.2.2.1
  rw [size] at address
  have header := (cal.frozenLayout_fields chart reader chargeFit).1
  have select := reader.frozen_profile_header_selection prog₁ program₁ ordinary₁ (geo₁).fits
    (fun u => (placed₁ u).valuation) (fun u => (placed₁ u).entry) (fun u => (placed₁ u).totals) (fun u => pin₁ u)
    layout₁ plan₁ tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁ values x₁ wr₁ hm widths₁ slots₁ fit₁
    (emission₁ tape₁).emitter directory₁ ceiling₁ (signedBootStripe (freeStartWith prog₁ r₁ 32 64 w₁ (l+1)))
    (fun _ => []) seedStrings p (located₁).raw_bound (p.bits_length.trans header.symm)
    room.2.2.2.1 room.2.1 le_rfl address first team live mac₁ (registers₁ team)
  constructor
  · intro answer
    obtain ⟨h,⟨code,paths⟩,_⟩ := select.mp answer
    refine ⟨h,⟨code,?_⟩,?_⟩
    · intro other same wire u pin mac bank
      obtain ⟨fields,align,read⟩ := paths other same wire u pin mac bank
      have words := (reserved_semantics hist₁ readOrder fit₁ (emission₁ tape₁).emitter x₁ ceiling₁ ((code₁ values) h).val).2
      have dest := congrArg (fun z => Allocation.dest fresh₁ cap₁ z (located₁).outputs w₁) size
      exact ⟨fields,align,profilePaths_eq read Iff.rfl rfl dest.symm words.symm⟩
    · intro z matchCode
      apply (code₁ values).injective
      exact Subtype.ext (matchCode.1.trans code.symm)
  · rintro ⟨h,⟨_,paths⟩,_⟩
    obtain ⟨_,_,observed⟩ := paths p rfl first team live mac₁ (registers₁ team)
    exact observed.passes.mpr trivial

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarArgumentWindow
section
/-! # The argument window on the calendar's two actual sorted packet banks -/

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
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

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

open RoutingISA.Evaluator.ScheduleClock _root_.OAI.Computability.BorderVNP.Cube

include grid in
/-- Recover the selected packet's tag bound directly from the calendar grid. -/
private theorem argumentPacketTags :
    (∀ j, ((sources₁).tags j).length≤tagCap₁) ∧ (∀ j, ((last₁).tags j).length≤tagCap₁) := by
  have literal := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output tape₁ literal grid.link_eq.symm
    order₁ position description
  have bound := inputs grid.sites_pos
  dsimp only at bound
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at bound
  exact ⟨bound.2.2.2.2.choose,bound.2.2.2.2.choose_spec.choose⟩

private theorem slots_with_banks {a b e live words saved : ℕ} :
    signedGridOutputCount a b e live 37 words+saved =
      signedGridOutputCount a b e live (37+saved) words := by
  unfold signedGridOutputCount
  omega

/-- Once both numerical rates hold at the calendar length, every genuine
label directory of its deployed sparse emitter fits its argument window.
The two depths are fixed by the very template installed in the frozen
gate table, including its two original-bundle sort banks. -/
theorem SignedCalendarAt.frozenSites_argument_window
    (bound : LocatedTableArgumentAt cube b (l+1))
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let ar := task.cube
    let dir := dir₁
    let tags := argumentPacketTags cal grid position
    let tpl := tpl₁(tags.1,tags.2)
    let powers := ar.teams*(task.p.parameters*Nat.clog 2 (r₁*(2*l+1)+1))
    let ext := exterior (ξ₁) (r₁) (l+1)
    let fixed := (CubeConstants.install task.id).slots
    let coeff := cubeCoefficient ar.n ar.b ar.h ar.K ar.s (Tally.argumentWidth ar.n ar.b ar.h ar.K ar.s)
    ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ),
      let labels := LabelIndex.layout frame after
      let groups := LocalRow.weightLayout ar frame axis
      let owners := LocalRow.teamLayout ar (R₁)
      labels.cells=ar.cells → labels.cableCount=ar.cables →
      labels.deliveryCount=(dir.directory pp lp).length → labels.labels=ar.alphabet →
      fixed+argumentDirectory ar.cells dir.entries+
        32*descriptorTicks labels after (ar.alphabet-1) (ar.n+1) groups owners+
        (82*labels.cableCount+coeff*(ar.alphabet^2+ext+1))+
        cellWork (w₁) (2^tpl.publicDepth+2^tpl.chunkDepth) powers ext ≤
          (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls := by
  intro task ar dir tags tpl powers ext fixed coeff pp lp frame axis after labels groups owners hc he hr hl
  have slots : powers ≤ r₁ := (rate l rfl chart reader chargeFit).1
  have endFit := (cal.frozenTask_room grid qpos position chart reader chargeFit).2.1
  have before : task.before.limit < 2^w₁ := (task.finish_word_room endFit).2.2.2
  have full : ar.stop ≤ task.before.limit := by
    change task.cube.stop ≤ task.before.limit
    apply le_trans _ (show task.before.start ≤ task.before.limit by rw [task.before.footprint]; omega)
    apply le_trans _ task.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have stop : ar.stop < 2^w₁ := full.trans_lt before
  have level : (d₁)+1=CoverScale.initialDepth (Cube D) (r₁) (l+1) := Nat.sub_add_cancel (Nat.succ_pos _)
  have cables : ar.cables=cables₁ := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _) =
      (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
    calc
      _ = (boundary S ((d₁)+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) ((d₁)+1)) :=
        congrArg (fun start => (boundary S start T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) start)) level.symm
      _ = _ := by
        rw [←seedPortCount (D:=D) d₁,Nat.mul_assoc]
        rfl
  have cells : ar.cells=cells₁ :=
    congrArg (fun start => CoverScale.sites (Cube D) (EnrichedOuter.depth S start T₁)) level.symm
  have emit : (located₁).outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37
      (Total tpl.publicDepth tpl.chunkDepth)+(2^marked₁+2^marked₁) := rfl
  let t := located₁
  have shape : t.outputs = signedGridOutputCount ar.cables ar.cells dir.entries live₁
      (37+(2^marked₁+2^marked₁)) (Total tpl.publicDepth tpl.chunkDepth) := by
    rw [cells,cables]
    exact emit.trans slots_with_banks
  have dirEq : dir=b.signedStartupDirectory (l+1) description := (grid.template_directory (pins₁) (geo₁)).2
  have measured := bound initial₁ description ceiling₁ l (size₁) header tiles J₁ t
  rw [←dirEq] at measured
  exact measured tpl.publicDepth tpl.chunkDepth live₁ (37+(2^marked₁+2^marked₁)) powers shape slots
    pp lp frame axis after stop hc he hr hl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalibratedProposalSparseFields
section
/-! # Paid sparse rows for each original report proposal on a frozen signed execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 9000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local notation3 (prettyPrint := false) "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

open BurstRAM CompactMachine SparseExterior CellMacro.Generator
open FragmentRows TypedTaskBuilder SignedTaskArena
open Packing.RoutingOutputs CellAddressPhysical
open CellSparse
local notation3 (prettyPrint := false) "literalW" => (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a)
local notation3 (prettyPrint := false) "pp" => NativeDemands.privatePair net (B).cell (B).edgeID port deliveries original live gap
local notation3 (prettyPrint := false) "lp" => NativeDemands.livePair net (B).cell (B).edgeID port deliveries original live gap

open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellPacket CellPacket.Supplement Packing.InheritedBank
local notation3 (prettyPrint := false) "keyN" => fun v => ((B).cell v).val
local notation3 (prettyPrint := false) "progs" => fun v => ((B).programs v).program
local notation3 (prettyPrint := false) "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*mass
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)

local notation3 (prettyPrint := false) "fragmentOf(" p ", " r ")" =>
  FragmentRows.Layout.fromFrame (readings p 0) (readings (r).val.2.2)
local notation3 (prettyPrint := false) "controlScan(" u ", " p ", " o ", " c ", " l ", " n ")" =>
  (task).controlRows (u).val (readings p 0) o c l n
local notation3 (prettyPrint := false) "endDataAt(" g ", " room ", " bits ", " v ")" =>
  Fragments.endData net (B).cell (B).edgeID port (fillFree g room bits (fun _ => false))
    (routedEnds net (B).cell (B).owners (B).slot v)

/-- The scheduled packing bound supplies every physical sparse row for this report return. -/
theorem issuedCalibratedSparseFields (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (src : ∀ t, ReportAssignments ((received v).cells t))
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {bank : RoutingISA.Bank rw} {initial : Memory rw}
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (report : Evaluator.Returns prepareCellReports pub mac bank initial)
    {ctl offsets liveBase portCount : ℕ}
    (hg : 0<seedBlock) (freeRoom : r*(2*literalW+R*link)≤tiles*seedBlock) (input : FreePort R r literalW → Bool)
    (owners published : Fin (B).siteRows → ℕ) (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    {tags hdr depth₀ depth₁ : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ) {args : Key → ℕ}
    (seed : PreparedReportInput (l:=charts u) pub initial ((received v).cells u) cursor (deliveries).description)
    (allocation : ReportAllocation (task).before (task).after banks (charts u) ((received v).cells u) cursor)
    (headers : CellPacket.WordsAt (readings initial) (charts u).headers (((received v).cells u).flatMap
      ReportCell.headerWords))
    (choice : (assignedReportReturnEquiv (w:=rw) (pub:=pub) (m:=initial) (l:=charts u)
      (cs:=((received v).cells u)) (q:=cursor) (description:=(deliveries).description) seed mac bank).symm report=src u)
    (fits : (fragmentOf(pub,report)).Fits rw (readings report.val.2.2)) (cc : (readings report.val.2.2) ((readings pub
      0)+11)=(task).cube.cells)
    (emission : SparseEmission (task) (fragmentOf(pub,report)) report.val.2.2 fits cc.symm)
    (ownerAfter : ∀ c : Fin cells, (controlScan(u,pub,offsets,ctl,liveBase,portCount)).owner (readings emission.output)
      c.val=(((fun c : Fin cells => (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width
      v.1)))) c).val)
    (bankStart : banks.bankStart=(arena).cellBank) (stride : banks.stride=(arena).cellStride)
    (wiring : Fragments.CableRows net (B).cell (B).edgeID port (fragmentOf(pub,report)).host (readings report.val.2.2))
    (counts : ∀ c : Fin cells, (readings report.val.2.2) ((fragmentOf(pub,report)).supplied+c.val)=suppliedSize net (B).cell
      c)
    (bases : ∀ c : Fin cells, (readings report.val.2.2)
      ((fragmentOf(pub,report)).host.cells+2*c.val+1)=(arena).cellBank+c.val*(arena).cellStride)
    (memories : Fin (R+1) → Memory rw) (atTeam : memories u=report.val.2.2)
    (source : Fragments.SourceWords net (B).cell (B).edgeID port hg freeRoom lp (arena).cellBank (arena).cellStride
      input (routedEnds net (B).cell (B).owners (B).slot v) (fun c => readings (memories (((fun c : Fin cells => (B).owners
        v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1)))) c))))
    {rawBase : ℕ} {placed : Memory rw} {written : ℕ → ℕ} {I : Type*} [Fintype I]
    {host : I → Fin cells} {index : I ↪ ℕ} {width : I → ℕ} {pinRegion : RoutingISA.Pins.Layout}
    (slotted : Evaluator.SlottedWriter arena deliveries pp lp pinRegion pub placed rawBase host index width)
    (retained : ReportWords (task) (readings pub 0) (readings (Directory.ISA.publish placed (readings pub 0) rawBase
      ((deliveries).directory pp lp))) written (readings report.val.2.2) true)
    (arenaFit : (arena).stop<2^rw)
    (scratch : (task).p.scratchStride=SignedTaskArena.scratchWindow (k+1))
    (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ j,args (ptr j)=(sourceSlot) j)
    (hf : cells+1+directory.words.length+(cells+1)≤2^depth₀)
    (hs : cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1)≤2^depth₁)
    (hm : 0 < m) (hr : 0 < r) (short : seedBlock≤link) (gpos : 0 < parameters.report.gadgets)
    (ids : ∀ z, num (pos z)≤parameters.report.gadgets-1) (occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (digits : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (hw : 0<rw) (hW : rw≤k+1)
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst
        bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)):
    let emitted := readings emission.output
    ∃ size : (controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
      (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells=((received v).cells u).length,
      ∃ rows : (i : Fin ((controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
        (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells)) → SparseCell (task) (fragmentOf(pub,report))
        report.val.2.2 (endDataAt(hg,freeRoom,input,v)) i.val,
        (∀ i,(rows i).number.val=globalCell (controlScan(u,pub,offsets,ctl,liveBase,portCount)).toLayout emitted i.val) ∧
        (∀ i,(rows i).number=((received v).order ⟨u,Fin.cast size i⟩) ∧ (rows i).tail=(((src u).val.get (Fin.cast (src
          u).length.symm (Fin.cast size i)))).bits) ∧
        (∀ i,(readings report.val.2.2) ((fragmentOf(pub,report)).supplied+(rows i).number.val)=suppliedSize net (fun s =>
          ((B).cell s).val) (rows i).number.val) ∧
        ∀ i : Fin ((received v).cells u).length, let c := ((received v).order ⟨u,i⟩)
          ((emission.globalCells (a:=task) (team:=u.val) (frame:=(readings pub 0)) (offsets:=offsets) (ctl:=ctl)
            («live»:=liveBase)
            (ports:=portCount) rows c.val).field).values=List.ofFn ((pathSupply net (B).cell (B).edgeID (B).portID
              (B).owners (B).slot (fillFree hg freeRoom input (fun _ => false)) v) c)++(((src u).val.get (Fin.cast (src
              u).length.symm (i)))).bits := by
  let places := Terminal.placeAt (signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr)
    directory ptr base sourceSlot body (controlScan(u,pub,offsets,ctl,liveBase,portCount)) (readings emission.output) hf hs)
  let logical (i : Fin ((received v).cells u).length) := SparseExterior.logicalCell (places ((received v).order ⟨u,i⟩).val)
    (seedExtras ((received v).cells u) cursor ((received v).order ⟨u,i⟩).val) ((⟨((src u).val.get (Fin.cast (src
      u).length.symm (i))).supplied,Fragments.spans ((fragmentOf(pub,report)).stream (readings report.val.2.2))
      (endDataAt(hg,freeRoom,input,v)) ((received v).order ⟨u,i⟩).val,((src u).val.get (Fin.cast (src u).length.symm
      (i))).bits⟩ : SparseExterior.Field))
  apply plan.issuedSparseFieldsBeforeArguments p fit W position code sites edges ports table words good seeds free count pos
    num
    hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u src report hg freeRoom input
      seed
    allocation headers choice fits cc.symm emission ownerAfter bankStart stride wiring counts bases memories atTeam source
    slotted retained arenaFit (fun i => (logical i).directory) (fun i => (logical i).privateWires) hw hW scratch
  intro sorted sourceWidth i
  have naturalWidth (j : Fin ((received v).cells u).length) : (readings report.val.2.2)
    ((fragmentOf(pub,report)).supplied+(((received v).order ⟨u,j⟩)).val)=suppliedSize net keyN (((received v).order
    ⟨u,j⟩)).val :=
    (sourceWidth j).trans (FinalReports.bank_sizes net (B).cell progs (((received v).order ⟨u,j⟩))).2.2.symm
  exact (plan.issuedProposalBudget p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u owners published agree src directory
      ptr base
    report out addresses allocation fits cc emission (endDataAt(hg,freeRoom,input,v)) sorted naturalWidth hm hr short gpos
      ids occupied scale scheduled digits
    hw hW returned hf hs i).1

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
