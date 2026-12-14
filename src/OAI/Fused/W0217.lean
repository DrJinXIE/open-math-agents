-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0203
import OAI.Fused.W0128
import OAI.Fused.W0126
import OAI.Fused.W0164
import OAI.Fused.W0186
import OAI.Fused.W0205
import OAI.Fused.W0206
import OAI.Fused.W0057
import OAI.Fused.W0153
import OAI.Fused.W0184
import OAI.Fused.W0168
import OAI.Fused.W0130
import OAI.Fused.W0201
import OAI.Fused.W0180

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarClockReceipts
section
/-! # The measured original and issued prefixes of the selected calendar -/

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

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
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

/-- The original signed boots of a live pin fit the given phase windows on every
supported exterior and every actual choice of a returning prefix. -/
noncomputable def SignedCalendarAt.FrozenClockAtPin (pin : Fin pins₁ → Bool) (cost : PhaseCharges) : Prop :=
  BootedPinStart.SupportedBootClock ((boots₁).2.choose pin) (selectedTask).id cost

/-- The original positive exterior and its returned prefix supply all physical
charges, including the data for each locally returning private call. -/
noncomputable def SignedCalendarAt.FrozenBareVisitCharges (pin : Fin pins₁ → Bool) : Prop :=
  BootedPinStart.AllBootChargedVisits ((boots₁).2.choose pin) (selectedTask).id selectedCost selectedTask initial₁
    (6+3*reader.gates+readerInputs) pins₁ qdim w₁ public₁ local₁ finish₁ read₁

set_option cleanup.letToHave false in
/-- Each restored physical tuple supplies the measured arguments, reader and
post-call runs at the very same team as its charged public prefix. -/
noncomputable def SignedCalendarAt.FrozenIssuedVisitCharges
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values h i hist claim
        ((selectedTask).lookupFrame 0) (entries hist))) : Prop :=
  let B := (boots₁).2.choose (fullPin h)
  let routed := fun i hist claim =>
    cal.frozenRoutedInputs grid qpos position chart reader chargeFit values h entries valid i hist claim
  ∀ f, let z := BootedPinStart.routedBareTuple routed f
    ∀ u, PinStart.ChargedVisit (selectedTask).id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
      selectedCost selectedTask initial₁ (6+3*reader.gates+readerInputs) pins₁ qdim w₁
      public₁ local₁ finish₁ read₁ z.2 u

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReportReadbackAt
section
/-! # Both native report readbacks at an original selected history and physical team -/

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
local notation3 (prettyPrint := false) "calcOrigin" =>
  Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁
local notation3 (prettyPrint := false) "cells₁" => Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "arena₁" => (RoutingISA.CubeArena.selectedSizes arenaBase
  (BorderVNP.Cube.alphabet scales.α (l+1)) ((R₁+1)*TeamScales.exterior ξ₁ r₁ (l+1))
  cells₁ ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) (d₁+1)))
  (dir₁).candidates (R₁+1) r₁ (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task₁" => SignedTaskArena.Layout.mk arena₁ (cube.cubeID paid) (selectedTask).p
local notation3 (prettyPrint := false) "ctl(" o ")" => Packing.RoutingOutputs.controlsBase o (arena₁).cables cells₁
  (dir₁).entries ((R₁+1)*tiles)
local notation3 (prettyPrint := false) "report(" fr "," o ")" =>
  DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after fr (ctl(o))
    (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (arena₁).stop
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," o ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ (fun _ => (initial₁).frame) (fun _ => o) (Subtype.val rt)


open RoutingISA.Evaluator.SignedPrep DiagonalTallyAllocation RoutingISA.Evaluator.ScheduleClock VPVNP.BurstRAM
open Packing.RoutingOutputs EnrichedOuter Diagonal.ExternalSew.RowTrace

local notation3 (prettyPrint := false) "bundleAt(" vs "," h ")" =>
  (plan₁).signedReportBundle prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs words
    (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids (bounds).2.1 h
    cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p arenaBase cap₁
local notation3 (prettyPrint := false) "homeAt(" vs "," h ")" =>
  (plan₁).signedReportHome prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs words
    (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids (bounds).2.1 h
    cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p
local notation3 (prettyPrint := false) "nports" => (R₁+1)*tiles

/-- The frozen field writer and its selected original history enumerate the same cells. -/
theorem SignedCalendarAt.frozenIssuedReportCellCount : (selectedTask).cube.cells=cells₁ := by
  change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁)=_
  rw [grid.depth_eq]
  rfl

local notation3 (prettyPrint := false) "nativeReadback(" vs "," hist₀ "," uu "," storedBits "," width₀ ")" =>
  (let field := bundleAt(vs,hist₀)
  let roster := (descriptionOrder (leafAt(vs)).val.pack ((fan S)^T₁) tiles J₁ rfl (order₁)).trans
    (Equiv.sigmaEquivProd (Fin ((fan S)^T₁)) (Fin axes → Deck (d₁+2)))
  let columns := (groupedGridRows tape₁ axes d₁ order₁ position copies₁).edge
  let group := (Equiv.refl (Fin tiles)).toEmbedding
  let counted := cal.frozenIssuedReportCellCount grid qpos position chart reader chargeFit
  let home := fun j : Fin J₁ => Fin.cast counted.symm (homeAt(vs,hist₀) j)
  b.frozenIssuedReportReadback cube (copies:=copies₁) W₁ position roster labelIDs sites₁ edges₁ ports₁
    columns group (fun j => (field j).header.siteSlot) (fun j => (field j).header.boxBase) storedBits
    initial₁ dir₁ header cap₁ ceiling₁ (located₁).outputs w₁ (located₁).directories rfl
    grid.depth_eq.symm rfl rfl uu origin₁ (((selectedSites).publicWords uu 0).val) nports width₀ home)

set_option maxHeartbeats 3500000 in
/-- Run the original scanner and allocator on one actual frozen calendar.
The source entries, old box bases, reserved absolute slot addresses and
their reduced receiver come from the selected history. The two chronological
report streams can be read on any genuine return of the native controls. -/
theorem SignedCalendarAt.frozenReportReadbackAt
    (values : matrices) (hist : histAt(values)) (u : Fin (R₁+1))
    (bank : Fin J₁ → ℕ → Bool) (headerBits : ℕ) :
    type_of% (nativeReadback(values,hist,u,bank,headerBits)) :=
  nativeReadback(values,hist,u,bank,headerBits)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOpeningBundleFit
section
/-! # Native scanner bounds for the original bundles of a signed calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Packing Packing.DeckGrid Packing.BottomReports
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales
open Branch ExternalSew

open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < m} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "short₁" => 60*logWidth r₁ (l+1)
local notation "T₁" => epochs scales.τ (l+1)
local notation "d₁" => CoverScale.initialDepth (Cube D) r₁ (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*GridHosts.tileCount axes d₁
local notation "desc₁" => seedDescriptionWidth (l+1) r₁ axes d₁ (header*logWidth r₁ (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) r₁ axes d₁ (Fintype.card (Direction axes))))

variable (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

attribute [local irreducible] Nat.clog TeamScales.logWidth Fintype.equivFin ChosenReader.charge stretch
  Branch.pairedTableParameters
set_option maxRecDepth 7000 in
set_option maxHeartbeats 3500000 in
/-- The scan of the original bundles fits the native word, from the sorted cell keys
through every selected copy count and original source interval. -/
theorem SignedCalendarAt.frozenOpeningBundleFit :
    let task := cal.frozenTask (ord:=ord) (common:=common) oper.grid qpos position chart reader chargeFit
    let shapes : Fin J₁ → BundleSort.Shape := cal.frozenWitness.frozenBundleShapes position ((fan S)^T₁) copies₁
    task.cube.cells < 2^short₁ ∧ desc₁ < 2^w₁ ∧ 2^Nat.clog 2 J₁*desc₁ < 2^w₁ ∧
      (∀ i, (shapes i).copies < 2^w₁) ∧
      ∀ i, bottomStride ((shapes i).fine+(shapes i).incoming) (shapes i).cap < 2^w₁ := by
  intro task shapes
  have packet := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1
  have fit := oper.bundleSortRoom w₁ packet.2.2.2.1 0 (Nat.zero_le _)
  have keys : task.cube.cells < 2^short₁ := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁) < _
    rw [←oper.grid.depth_eq]
    exact (Nat.le_succ _).trans_lt packet.2.2.2.2.1
  refine ⟨keys,fit.2.2.1,fit.2.2.2.1,fun _ => fit.1,?_⟩
  intro i
  let order := (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
  exact (cal.frozenWitness.seedBundleShape_stride position (order (finProdFinEquiv.symm i).2) copies₁).trans_lt fit.2.1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPairCapacity
section
/-! # Pair traffic on the selected signed calendar -/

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
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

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
local notation3 (prettyPrint := false) "netAt(" vs "," h ")" =>
  EnrichedTape.network (pins := pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (leafAt(vs)) rfl h
local notation3 (prettyPrint := false) "packetAt(" vs "," h ")" =>
  (plan₁).signedPackets grid.count tape₁ order₁ position W₁ labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property cube scales.α ξ₁ (bounds).1 (geo₁).literalSize
    (bounds).2.2 (bounds).2.1 number₁ (selectedTask).p.privateGap h

open BorderVNP.Cube.Physical RoutingOutputs RoutingOutputs.NativeDemands in
/-- The crossing cables of each original frozen history fit the task's
allocated capacity at every ordered pair of packet labels. -/
theorem SignedCalendarAt.frozenSites_pairCapacity (values : matrices) (hist : histAt(values)) :
    let N := netAt(values,hist)
    let B := coreAt(values,hist)
    let P := packetAt(values,hist)
    let cables := cableOrder N B.cell B.edgeID
    ∀ pair, load (cablePair cables (crossSrc N B.cell) (crossDst N B.cell) P.label)
      (crossWidth N B.cell ∘ cables.symm) pair ≤
      (selectedTask).cube.header.blocks*((selectedTask).cube.h*(selectedTask).cube.b) :=
  (plan₁).signedCore_pairCapacity prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ values
    words (leafAt(values)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 hist cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p.privateGap

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedCandidateReportEmission
section
/-! # Preparing every sampled sparse report on the selected native network -/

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

open DiagonalTallyCellReports

/-- The iterator's physical ordinal is the number of its semantic report
row once the emitted row map and the table's stable ordering agree. -/
private theorem emittedReportOrdinals {l : ReportLayout} {rs : List (ReportCell l)} {n totalCells : ℕ}
    {pick : Fin rs.length → Fin totalCells} {rows : Fin n → Fin totalCells} {numberAt : ℕ → ℕ}
    (count : n=rs.length) (numbered : ∀ i : Fin rs.length, rs[i].number=(pick i).val)
    (ordered : ∀ i, (rows i).val=numberAt i.val) (matchRow : ∀ i,rows i=pick (Fin.cast count i)) :
    ∀ i : Fin rs.length,rs[i].number=numberAt i.val := by
  subst n
  intro i
  exact (numbered i).trans ((congrArg Fin.val (matchRow i)).symm.trans (ordered i))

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
open FiniteEvaluator FragmentRows TypedTaskBuilder SignedTaskArena
open Packing.RoutingOutputs CellAddressPhysical
open CellSparse CellSparse.Packet CellSparse.Packet.Source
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
set_option quotPrecheck false
set_option cleanup.letToHave false in
set_option maxHeartbeats 24000000 in
/-- On an actual control and report return, the selected writer's emitted
roster, delivered boxes, compact fields and per-call work bounds all hold
on the same original packet. This precedes the private argument scan. -/
theorem issuedCandidateReportEmission (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {regs : RoutingISA.Bank rw} {ownedMem : Memory rw}
    (H : OpenSuffix.Inputs)
    (opened : Evaluator.Returns Evaluator.SignedPrep.controls pub mac regs ownedMem)
    (report : Evaluator.Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {cursor : ReportCursor} {ctl offsets liveBase portCount : ℕ} {axis : Fin ((task).cube.n+1)}
    (hg : 0<seedBlock) (freeRoom : r*(2*literalW+R*link)≤tiles*seedBlock) (input : FreePort R r literalW → Bool)
    (owners published : Fin (B).siteRows → ℕ) (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    {tags hdr depth₀ depth₁ : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ) {args : Key → ℕ} :
    let initial := opened.val.2.2
    let banks := (task).cube.cellWriter (pub 0).val ctl axis
    let head := readings pub 0
    let mem := readings report.val.2.2
    let f := FragmentRows.Layout.fromFrame head mem
    let scan := (task).controlRows u.val head offsets ctl liveBase portCount
    let rr := received v
    let rl := charts u
    let reports := rr.cells u
    let who := fun c : Fin cells => (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))
    let ends := routedEnds net (B).cell (B).owners (B).slot v
    ∀ (_ready : OpenSuffix.Ready H (pub 0).val (readings ownedMem) rw)
    (_openedPlacement : OpenSuffix.Placement H (task).cube (task).before (pub 0).val (readings ownedMem))
    (_firstFrame : (pub 0).val+112≤(task).cube.header.header) (_fieldWidth : rl.fieldWidth=hdr)
    (_intervals : SiteIntervals (l:=rl) reports (deliveries).description (arena).cellStride)
    (_fromHost : ∀ j : Fin (deliveries).entries, (∃ c∈reports, c.number=(home j).val) →
      (bundle j).delivered rl (deliveries).description (OpenSuffix.hostImage (pub 0).val (readings ownedMem)) ∧
      (bundle j).SiteRoom rl rw (deliveries).description)
    (_originals : ∀ c : Fin cells, ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc → home j=c)
    (_seed : PreparedReportInput pub initial reports cursor (deliveries).description)
    (_allocation : ReportAllocation (task).before (task).after banks rl reports cursor)
    (_headers : CellPacket.WordsAt (readings initial) rl.headers ((reports).flatMap ReportCell.headerWords))
    (fits : (f).Fits rw mem) (cc : mem (head+11)=(task).cube.cells)
    (emission : SparseEmission (task) f report.val.2.2 fits cc.symm)
    (_ownerAfter : ∀ c : Fin cells, (scan).owner (readings emission.output) c.val=((who) c).val)
    (_wiring : Fragments.CableRows net (B).cell (B).edgeID port (f).host mem)
    (_counts : ∀ c : Fin cells, mem ((f).supplied+c.val)=suppliedSize net (B).cell c)
    (_bases : ∀ c : Fin cells, mem ((f).host.cells+2*c.val+1)=(arena).cellBank+c.val*(arena).cellStride)
    (memories : Fin (R+1) → Memory rw) (_atTeam : memories u=report.val.2.2)
    (_source : Fragments.SourceWords net (B).cell (B).edgeID port hg freeRoom lp (arena).cellBank (arena).cellStride
      input ends (fun c => readings (memories ((who) c))))
    {rawBase : ℕ} {placed : Memory rw} {written : ℕ → ℕ} {I : Type*} [Fintype I]
    {host : I → Fin cells} {index : I ↪ ℕ} {width : I → ℕ} {pinRegion : RoutingISA.Pins.Layout}
    (_slotted : Evaluator.SlottedWriter arena deliveries pp lp pinRegion pub placed rawBase host index width)
    (_retained : ReportWords (task) head (readings (Directory.ISA.publish placed head rawBase ((deliveries).directory pp lp))) written mem true)
    (_arenaFit : (arena).stop<2^rw)
    (_scratch : (task).p.scratchStride=SignedTaskArena.scratchWindow (k+1))
    (_out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (_addresses : ∀ j,args (ptr j)=(sourceSlot) j)
    (_hm : 0 < m) (_hr : 0 < r) (_short : seedBlock≤link) (_gpos : 0 < parameters.report.gadgets)
    (_ids : ∀ z, num (pos z)≤parameters.report.gadgets-1) (_occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (_scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (_scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (_digits : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (_hw : 0<rw) (_hW : rw≤k+1)
    (_returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) rl.gadgets
          rl.countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)),
    CellPacketGeometry.History.Native.ReportArgumentEmission (a:=task) (p:=depth₀) (d:=depth₁) (H:=hdr)
      (length:=k+1) (description:=(deliveries).description) (ctl:=ctl) (offsets:=offsets) (team:=u.val)
      («live»:=liveBase) (ports:=portCount) directory ptr base sourceSlot body reports cursor report emission := by
  intro initial banks head mem f scan rr rl reports who ends ready openedPlacement firstFrame fieldWidth intervals fromHost originals seed allocation headers fits cc emission
    ownerAfter wiring counts bases memories atTeam source rawBase placed written I inst host index width pinRegion
    slotted retained arenaFit scratch out addresses hm hr short gpos ids occupied cost breadth exponent steps scale
    scheduled digits hw hW returned
  unfold CellPacketGeometry.History.Native.ReportArgumentEmission
  intro emitted
  let bank := opened.val.2.1
  let freeBank := fillFree hg freeRoom input (fun _ => false)
  let data := Fragments.endData net (B).cell (B).edgeID port freeBank ends
  let elected := (assignedReportReturnEquiv seed mac bank).symm report
  let src (t : Fin (R+1)) : ReportAssignments (rr.cells t) :=
    if h : t=u then h.symm ▸ elected else ⟨rr.cells t,rfl⟩
  have choice : (assignedReportReturnEquiv seed mac bank).symm report=src u := by simp [src,elected]
  let hf := Classical.choose out
  let hs := Classical.choose (Classical.choose_spec out)
  let built :=
    plan.issuedCalibratedSparseFields p fit W position code sites edges ports table words good seeds free count pos num
      hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u src report hg freeRoom input
      owners published agree directory ptr base seed allocation headers choice fits cc emission ownerAfter rfl rfl wiring counts
      bases memories atTeam source slotted retained arenaFit scratch out addresses hf hs hm hr short gpos ids occupied scale
      scheduled digits hw hW returned
  let size := built.choose
  let rows := built.choose_spec.choose
  have fieldRead := built.choose_spec.choose_spec
  have orderRows := fieldRead.1
  have issued := fieldRead.2.1
  have sourceWidth := fieldRead.2.2.1
  have ordinal := emittedReportOrdinals (rs:=reports) (totalCells:=cells) (rows:=fun j => (rows j).number)
    (pick:=fun i => rr.order ⟨u,i⟩) (numberAt:=globalCell scan.toLayout emitted) size
    (fun i => rr.number u i) (fun i => orderRows i) (fun j => (issued j).1)
  have delivered := plan.issuedBareReportBodiesAt p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u H opened report ready
    openedPlacement firstFrame fieldWidth allocation seed intervals fromHost directory originals emission size ordinal
  exact And.intro size <| And.intro ordinal <| And.intro delivered <| by
    refine ⟨data,rows,orderRows,?_⟩
    exact plan.issuedReachedBudget p fit W position code sites edges ports table words good seeds free count pos num
      hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u owners published agree src
      directory ptr base report out addresses allocation fits cc emission size rows orderRows issued sourceWidth hm hr short
      gpos ids occupied scale scheduled digits hw hW returned

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedIssuedReportData
section
/-! # The complete issued report data on one selected frozen source -/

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
set_option maxHeartbeats 4500000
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
local notation3 (prettyPrint := false) "mass" => initialMass («D»:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass («D»:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount («D»:=D) d))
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
local notation3 (prettyPrint := false) "bottom" =>
  plan.signedCellBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "coreBundle" =>
  plan.signedReportCoreBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

open BurstRAM CellDispatch CompactMachine SparseExterior CellMacro.Generator
open Site.Programs
local notation3 (prettyPrint := false) "keyN" => fun v => ((B).cell v).val
local notation3 (prettyPrint := false) "progs" => fun v => ((B).programs v).program




open Packing.Inherited.FrozenTape
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native


open FragmentRows TypedTaskBuilder Evaluator.ScheduleClock SignedTaskArena
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket CellPacket.Supplement

open FiniteEvaluator
open Packing.InheritedBank Packing.BottomReports
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*mass
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)


open Packing.RoutingOutputs Packing.CellAddressPhysical Packing.CellAddressCircuit
open TeamContraction.ProcessorSlots BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Packing.BundleDirectory Packing.Directory BorderVNP.Cube
open BorderVNP.Cube.Scatter Scatter.Assignment Evaluator.ScheduleClock


set_option quotPrecheck false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 10500000 in
/-- Acquire the original pre-call native packet, its owner table and the complete report witness on the same selected emitter. -/
noncomputable def issuedReportDataOnPrefix (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    (U : Fin (R+1) → PinStart SparseExterior.driver (k+1) rw)
    (active : PinStart.JointPrefix (cube.cubeID e) U)
    {hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    {nr cap oldWidth tieWidth : ℕ} {OldAT OldBT TieAT TieBT Scope : Type}
    (oldSchema : FrozenTape.Schema OldAT OldBT) (tieSchema : FrozenTape.Schema TieAT TieBT)
    (inputEntry : Fin (deliveries).entries ↪ Fin nr) (known : Fin nr → List (List CellSparse.Factor))
    (oldCap : ∀ j,(oldSchema.tags j).length ≤ cap) (tieCap : ∀ j,(tieSchema.tags j).length ≤ cap)
    (privateArgs : Fin (cells+1) → Scope) (reportArgs : Fin (cells+1) → List (List Scope)) (geometryArg : Scope → ℕ)
    (oldPins : Pins OldAT OldBT oldWidth → Bool) (tiePins : Pins TieAT TieBT tieWidth → Bool)
    (originCell : Fin nr → Fin cells) (oldOff oldBox : Fin nr → ℕ)
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {cursor : ReportCursor} :=
  let directory := History.directory oldSchema tieSchema
    (History.originalBoxes inputEntry known) oldCap tieCap privateArgs reportArgs geometryArg oldPins tiePins originCell oldOff oldBox
  let pub := (U u).pub
  let mac := CompactMachine.install SparseExterior.driver (k+1) (U u).routines
  let visit := PinStart.visits (cube.cubeID e) U (active u)
  let initial := visit.controls.val.2.2
  let report := visit.reports
  let parts := (Evaluator.ScheduleClock.argumentVisitsEquiv pub mac report.val.2.1 report.val.2.2).symm visit.arguments
  let head := readings pub 0
  let mem := readings report.val.2.2
  let f := FragmentRows.Layout.fromFrame head mem
  let scan := (task).controlRows u.val head offsets ctl liveBase portCount
  let top := descriptorBank (ctl+37) depth₀
  let span := (deliveries).description
  let inputSize := k+1
  let rl := charts u
  let reports := (received v).cells u
  let pubRoom := cells+1+directory.words.length+(cells+1) ≤ 2^depth₀
  let descRoom := cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1) ≤ 2^depth₁
  let issuingTeam := fun c : Fin cells => (B).owners v.1
    ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))
  fun {fieldSites actualPorts stencilAxes keys inputDigits : ℕ} {σ : Type} [Fintype σ]
    (siteID₀ : (net).Site ↪ Fin fieldSites) (edgeID₀ : (net).Edge ↪ Fin (task).cube.cables)
    (portID₀ : FreeBlock R tiles ↪ Fin actualPorts)
    (networkFields : Fields fieldSites (task).cube.cables actualPorts cells stencilAxes keys inputDigits σ)
    (inputBits : σ → Bool) (auxiliary : (net).Site → ℕ)
    (destination : (deliveries).DestinationBounds) (loadBase : ℕ) (profileRAM placedRAM : Memory rw)
    (physicalLabel : Fin cells → BorderVNP.Cube.Label ((task).cube.n+1) (task).cube.header.d)
    (decl : LengthDeclaration (task).cube.n (task).cube.header.d)
    (bank₀ : Fin (deliveries).entries → ℕ → Bool) (eb₀ supplied₀ private₀ : ℕ → ℕ)
    (originalDigits : ℕ → Fin (charts u).gadgets → Fin (charts u).countWidth → Bool) =>
  let list₀ := NativeDemands.rows net (B).cell edgeID₀ portID₀ deliveries original live gap
  let recv₀ := NativeDemands.receiver net (B).cell edgeID₀ portID₀ deliveries original live gap destination
  let incoming₀ := fun i : Fin (list₀).length => (list₀)[i.val].width
  let pp₀ := Packing.Directory.ISA.placement (readings placedRAM)
    (bases (origin u) (task).cube.cables cells (deliveries).entries).privatePairs
  let lp₀ := Packing.Directory.ISA.placement (readings placedRAM)
    (bases (origin u) (task).cube.cables cells (deliveries).entries).livePairs
  let publishedRAM := readings (Packing.Directory.ISA.publish placedRAM head loadBase
    ((deliveries).directory pp₀ lp₀))
  let origin₀ := (bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
  let payload₀ := W.retainedBundle (copies:=copies) position origin₀ code sites edges ports
    ch gp sourceSlot boxStart bank₀
  let nativeOwner := greedyOwner R (task).cube.b (task).cube.s physicalLabel recv₀ incoming₀

  fun {bound : ℕ}
    {args : Key → ℕ} (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ i, args (ptr i)=(sourceSlot) i)
    (fragmentFit : (f).Fits rw mem) (pointer : mem (head+92)=ctl)
    (place : (task).SparsePlacement head ctl) (sparseGeometry : SparseGeometry (task) f offsets ctl)
    (cc : mem (head+11)=(task).cube.cells) {readerIn readerGuess readerGates : ℕ} (limit : (task).endAddress rw readerIn readerGuess readerGates<2^rw)
    (geometry : TaskSourceGeometry (task) head offsets ctl mem (some u.val))
    (fromControls : ∀ z, ctl+37 ≤ z → z<(task).cube.header.header → readings initial z=base z)
    (frameEq : (rl).frame=head)
    (sorted : (scan).sorted=top) (padded : (scan).padded=2^depth₁)
    (stops : (scan).stops=(task).cube.cells+1+(Schema.coords (directory.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^depth₁) ≤ (task).cube.header.header)
    (ranks : ∀ j : Fin (2^depth₁), base (top+(2^depth₁+j.val))<2^depth₁)
    (ordered : DescriptorRanks ((task).cube.cells+1) (scan).stops depth₁ (scan).sorted base)
    {source : ℕ → ℕ} (controls : (scan).Room rw) (image : readings initial=(scan).published source)
    (numeric : ∀ i, (task).cube.cellBank ≤ (sourceSlot) i ∧ (sourceSlot) i+span ≤ (task).cube.stop)
    (boxRoom : ∀ i, hdr+(boxBody (body i)).length ≤ span) (widths : ∀ i, (boxBody (body i)).length<2^hdr)
    (hw : 0<rw) (hW : rw ≤ inputSize)
    (scratch : scratchWindow (inputSize) ≤ (task).p.scratchStride) (burst : burstWindow (inputSize) ≤ (task).p.burstStride)

    (emission : SparseEmission (task) f (report).val.2.2 fragmentFit cc.symm)
    (size : (scan).before (readings emission.output) (scan).cells=(reports).length)
    (ordinal : ∀ j : Fin (reports).length, (reports)[j].number=globalCell (scan).toLayout (readings emission.output) j.val)
    (beforeHeader : head+112 ≤ (task).cube.header.header) (headerWidth : (charts u).fieldWidth=hdr)
    (originals : ∀ c : Fin cells, ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc → home j=c)
    (intervals : SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride)
    (fromHost : ∀ j : Fin (deliveries).entries,
      (∃ c∈(received v).cells u, c.number=(home j).val) →
      (bundle j).delivered (charts u) (deliveries).description (OpenSuffix.hostImage (pub 0).val (readings (visit).owned.val.2.2)) ∧
      (bundle j).SiteRoom (charts u) rw (deliveries).description)
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((scan).before (readings emission.output) (scan).cells)) →
      SparseCell (task) f (report).val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (scan).toLayout (readings emission.output) i.val)
    (rowScheduled : ∀ j, (rows j).number=(received v).order ⟨u,Fin.cast size j⟩ ∧
      (rows j).tail=((src u).val.get (Fin.cast (src u).length.symm (Fin.cast size j))).bits)
    (incomingWidth : ∀ i, (readings (report).val.2.2) (((FragmentRows.Layout.fromFrame (readings pub 0) (readings (report).val.2.2))).supplied+(rows i).number.val)=suppliedSize net keyN (rows i).number.val)
    (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link) (gpos : 0 < parameters.report.gadgets)
    (ids : ∀ z, num (pos z) ≤ parameters.report.gadgets-1) (occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (digits : (parameters.report.gadgets-1).size+1 ≤ breadth*(logWidth r (k+1)+1)^steps)
    (atBank : emission.bank=(parts).1.val.2.1) (atMemory : emission.output=(parts).1.val.2.2)
    (outer : (scan).Fields mem) (word : mem (head+30)=rw)
    (callLimit : mem (head+14)=(task).before.limit) (taskAt : mem (head+89)=((task).tasks u.val head offsets ctl).tasks)
    (controlWords : ∀ i : Fin 37, mem (ctl+i.val)=(task).controls i.val)
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc))
    (fieldHeader : Fin (deliveries).entries → Packing.BottomReports.BundleHeader)
    (openRoom : (task).OpenRoom head offsets ctl liveBase portCount (deliveries).entries (2^bound) rw)
    (openPlace : FiniteEvaluator.OpenSuffix.Placement ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) (task).cube (task).before head (readings (visit).owned.val.2.2))
    (openReady : FiniteEvaluator.OpenSuffix.Ready ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) head (readings (visit).owned.val.2.2) rw)
    (ownedWord : ∀ c : Fin cells,readings (visit).owned.val.2.2 ((task).cube.hostDirectory+2*c.val)=(issuingTeam c).val)
    (restored : ∀ i : Fin reports.length, let c := (received v).order ⟨u,i⟩
      ((emission.globalCells (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl) («live»:=liveBase)
        (ports:=portCount) rows c.val).field).values=List.ofFn
          (pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v c)++
          ((src u).val.get (Fin.cast (src u).length.symm i)).bits)
    (grammarOrder : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    {group₀ : Fin (task).cube.header.d → Fin (R+1)}
    {family₀ : TeamRows.Returns (Fin (R+1)) (task).cube rw} {rowBits₀ : Symbols (task).cube.header.d → List Bool}
    {assignment₀ : NativeAssignments.Routed (b:=(task).cube.b) (s:=(task).cube.s) nativeOwner}
    (observed₀ : ObservedOwned (task).cube decl group₀ family₀ nativeOwner rowBits₀ assignment₀)
    (ownerWord₀ : ∀ c : Fin cells,readings (visit).owned.val.2.2 ((task).cube.hostDirectory+2*c.val)=
      ((nativeOwner) assignment₀.1 (physicalLabel c (chosen (task).cube.b (task).cube.s assignment₀.1))).val)
    {I : Type*} [Fintype I] {atSite : I → Fin cells} {sourceKey₀ : I ↪ ℕ} {widths₀ : I → ℕ} {sourcePins}
    (writer : SlottedWriter (task).cube deliveries pp₀ lp₀ sourcePins pub placedRAM loadBase atSite sourceKey₀ widths₀)
    (wordTeams : (deliveries).teams ≤ 2^rw) (wordProcs : (deliveries).processors ≤ 2^rw) (wordFields : (deliveries).fields ≤ 2^rw)
    (wordLiteral : (deliveries).literal<2^rw) (wordCells : cells ≤ 2^rw) (wordStride : (task).cube.cellStride ≤ 2^rw)
    (portWidth : ∀ i, (fun _ : FreeBlock R tiles => seedBlock) ((live) i)=(deliveries).block)
    (repNet : Packing.CellAddressPhysical.Represents net (B).cell auxiliary siteID₀ edgeID₀ portID₀ networkFields inputBits)
    (idsNet : ∀ c,(networkFields.cells c).val=c.val)
    (fieldFitNet : ∀ c, guessedSize net (B).cell c+siteSize net (B).cell c auxiliary+suppliedSize net (B).cell c<2^inputDigits)
    (routingImage : Image networkFields (siteID₀ ∘ original) (portID₀ ∘ live ∘ finProdFinEquiv.symm) inputBits
      (origin u) (readings profileRAM))
    (placement : (privateLayout head (origin u) (task).cube.cables cells (deliveries).entries span gap).Image
      (readings profileRAM) (deliveries).entries (readings placedRAM))
    (privateFits : (privateLayout head (origin u) (task).cube.cables cells (deliveries).entries span gap).Fits rw (readings profileRAM))
    (headerAt : Header head (origin u) (task).cube.cables cells (deliveries).entries (readings profileRAM))
    (reserved : loadBase+7*(deliveries).candidates ≤ origin u) (low : origin u+5*(task).cube.cables ≤ (task).cube.header.header)
    (originFit : origin u<2^rw) {before : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention (task).cube head publishedRAM before (readings (visit).owned.val.2.2))
    (originalHost : ∀ j, originCell (inputEntry j)=(B).cell (original j))
    (literalPos : 0<(deliveries).literal/2) (shortDescription : span ≤ (deliveries).literal/2)
    (pairBound : ∀ pair, load (cablePair (NativeDemands.cableOrder net (B).cell edgeID₀) (crossSrc net (B).cell)
      (crossDst net (B).cell) physicalLabel) (crossWidth net (B).cell ∘ (NativeDemands.cableOrder net (B).cell edgeID₀).symm) pair ≤
        (task).cube.header.blocks*((task).cube.h*(task).cube.b)) =>
  let raw := readings emission.output
  let selected := sourceCells (rl) home payload₀ u.val ((scan).owner raw) eb₀ supplied₀ private₀ originalDigits
  let submitted := visitedReportRows (scan) raw (sourceCell (rl) home payload₀ eb₀ supplied₀ private₀ originalDigits)
  fun (originalSeed : PreparedReportInput pub initial selected cursor span)
      (originalAlloc : ReportAllocation (task).before (task).after ((task).cube.cellWriter head ctl decl.1) rl selected cursor)
      (nativeSeed : PreparedReportInput pub initial reports cursor span)
      (nativeAlloc : ReportAllocation (task).before (task).after ((task).cube.cellWriter head ctl decl.1) rl reports cursor)
      (tailTable : (task).before.tailWidths=rl.tailWidths)
      (extrasEq : seedExtras reports cursor=seedExtras submitted cursor) =>
  show (patch : SparsePatch (w:=rw) (Fin (deliveries).entries) (scan) raw) ×
        (launch : SparseEmission.NativeInputAt («a»:=task) (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl)
          («live»:=liveBase) («ports»:=portCount) (cube.cubeID e) U (agent:=u) (active u) emission patch rows span) ×
        {issued : SparseEmission.IssuedReportData (E:=Scope) (I:=History.Field cap) (P:=FreeBlock R tiles) (wp:=depth₀)
            (wd:=depth₁) (copies:=R+1) («H»:=Branch.pairedTableParameters (k+1) s) («B»:=Nat.clog 2 (r*(2*k+1)+1))
            (task) (cube.cubeID e) U (active u) emission deliveries patch rows decl physicalLabel recv₀ incoming₀
            (rl) home payload₀ eb₀ supplied₀ private₀ originalDigits originalSeed //
          issued.native=launch.native ∧ emission.output=parts.1.val.2.2 ∧
          (∃ (hf : pubRoom) (hs : descRoom),
            let pl := signedPlaces («a»:=task) («p»:=depth₀) (d:=depth₁) (ctl:=ctl) («H»:=hdr)
              directory ptr base sourceSlot body scan raw hf hs
            patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras reports cursor ∧ TypedBatch.SourceShape pl directory) ∧
          OwnerTable pub (active u).2.val.2.2 ⟨u.val,(task).before.limit,cells⟩ (PositiveTeam.ownerWord issuingTeam) ∧
          (∀ i : Fin reports.length, let c := (received v).order ⟨u,i⟩
            launch.native.logicalAt c.val=(received v).sourceCall net (B).cell (B).siteID (B).edgeID (B).portID
              (B).programs (B).owners (B).slot pin owners bottom v (fun _ _ => false)
              ((received v).physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
                (B).owners (B).slot pin owners bottom v (fun _ _ => false) (received v).cells (fun _ => rfl) src) u i)} from Classical.choice (by
    have funded := plan.fundedOwnedPrefixPacket p fit W position code sites edges ports table words good seeds free count pos
      num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u pin owners published agree
      src (directory) ptr base U active decl.1 out addresses nativeAlloc nativeSeed fragmentFit pointer place sparseGeometry cc
      limit geometry fromControls frameEq sorted padded stops tableRoom ranks ordered controls image numeric boxRoom widths
      hw hW scratch burst emission size ordinal beforeHeader headerWidth originals intervals fromHost rows rowOrder rowScheduled incomingWidth
      hm hr short gpos ids occupied scale scheduled digits atBank atMemory outer word callLimit taskAt controlWords returned
      fieldHeader openRoom openPlace openReady ownedWord restored
    obtain ⟨native,ownersAt,exactAt,⟨⟨⟨patch,launch⟩,same,saved⟩⟩⟩ := funded
    obtain ⟨hf,hs,moved,extras,shape⟩ := saved
    have reportCount (c : Fin cells) : ∃ b, (directory).reports c.castSucc=countFields b (rl).gadgets (rl).countWidth :=
      ⟨_,(returned c).1.2⟩
    let issued := SparseEmission.IssuedReportData.fromPinnedSeed («a»:=task) (U:=U) («p»:=active u) («e»:=emission) (dir:=deliveries)
      (patch:=patch) (row:=rows) («net»:=net) (host:=(B).cell) (aux:=auxiliary) (siteID:=siteID₀) (edgeID:=edgeID₀) (portID:=portID₀)
      (fieldData:=networkFields) (x:=inputBits) («original»:=original) (livePorts:=live) («bounds»:=destination)
      («origin»:=origin u) (loadBase:=loadBase) («gap»:=gap) («profile»:=profileRAM) (placed:=placedRAM)
      («W»:=W) («pos»:=position) (sourceOrder:=origin₀) («code»:=code) (sites₀:=sites) (edges₀:=edges) (ports₀:=ports)
      (channels:=ch) (groups:=gp) («slot»:=sourceSlot) (boxBase:=boxStart) («bank»:=bank₀) («L»:=rl)
      (eb:=eb₀) («supply»:=supplied₀) («privateWidth»:=private₀) («digits»:=originalDigits) («D»:=decl) (label:=physicalLabel)
      (oldSchema:=oldSchema) (tieSchema:=tieSchema) («input»:=inputEntry) (known:=known) (oldCap:=oldCap) (tieCap:=tieCap)
      (privateArgs:=privateArgs) (reportArgs:=reportArgs) («arg»:=geometryArg) (oldPins:=oldPins) (tiePins:=tiePins)
      (originCell:=originCell) («off»:=oldOff) («box»:=oldBox) (pointer:=ptr) («base»:=base) (factors:=body)
      originalSeed count grammarOrder launch hf hs moved reportCount boxRoom observed₀ fieldHeader openRoom openPlace openReady
      pointer ownerWord₀ writer wordTeams wordProcs wordFields wordLiteral wordCells wordStride portWidth repNet idsNet fieldFitNet
      routingImage placement privateFits headerAt reserved low originFit keep originalHost literalPos shortDescription pairBound
      tailTable originalAlloc (extras.trans extrasEq)
    refine ⟨⟨patch,launch,issued,rfl,atMemory,⟨hf,hs,moved,extras,shape⟩,ownersAt,?_⟩⟩
    rw [same]
    exact exactAt)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
