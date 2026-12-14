-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0202
import OAI.Fused.W0196
import OAI.Fused.W0203
import OAI.Fused.W0205
import OAI.Fused.W0191
import OAI.Fused.W0193
import OAI.Fused.W0173
import OAI.Fused.W0181
import OAI.Fused.W0187
import OAI.Fused.W0177
import OAI.Fused.W0116

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
section
/-! # Original report intervals on every funded routed history -/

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
/-- Each original roster obeys its report interval at the true frozen slot and word width. -/
theorem SignedCalendarAt.frozenFundedReportIntervals
    (funding : FrozenPrivateFundingAt cube b header (l+1)) (values : matrices) (hist : histAt(values))
    (rt : (coreAt(values,hist)).Route cube.width) (u : Fin (R₁+1)) :
    let received := rowsAt(values,hist,rt,frame₁)
    DiagonalTallyCellReports.SiteIntervals (received.cells u) description (selectedTask).cube.cellStride ∧
      ∀ cell∈received.cells u, cell.privateWires+cell.supplied+cell.tailWidth < 2^w₁ := by
  intro received
  have paidWindow := cal.frozenPrivateFunding grid qpos position chart reader chargeFit funding
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by
    rw [←grid.link_eq]
    exact grid.cellLoads _ _
  exact (plan₁).signedReceived_funded_intervals prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁
    values words (leafAt(values)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 hist cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p
    arenaBase cap₁ frame₁ (fun _ => origin₁) rt.val u hm loads paidWindow.1 paidWindow.2.1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedHistory
section
/-! # Decoding a returned public history at the signed calendar's actual boot -/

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


local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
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
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix
open TeamContraction.JointHeader
local notation3 (prettyPrint := false) "early" => cal.locatedEmitter grid position initial₁ tape₁
local notation3 (prettyPrint := false) "fixed₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "chosen₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit fixed₁
local notation3 (prettyPrint := false) "outside₁" => TeamScales.exterior ξ₁ r₁ (l+1)
local notation3 (prettyPrint := false) "nativeDir" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(nativeDir).candidates

/-- The initialized table is exactly the original native lowering padded to
the geometry ceiling. -/
theorem SignedCalendarAt.frozenDecoderTable :
    (located₁).raw.reserve ceiling₁ =
      reservedGeometryTable hist₁ readOrder fit₁ (early).emitter x₁ ceiling₁ := rfl

include qpos in
/-- The public gate test on the initial named template is precisely the
test lowered into the table of the signed calendar. -/
theorem SignedCalendarAt.frozenDecoderGateFit :
    (geometryTable hist₁ readOrder fit₁ (early).emitter x₁).size ≤ ceiling₁ :=
  (located₁).raw_bound

/-- Every structured header in the chosen physical wire layout has exactly
the declared length of this calendar's installed task. -/
theorem SignedCalendarAt.frozenDecoderHeaderWidth :
    (layout₁).header = PositiveFields.width cap₁ (task₁).cube.n (task₁).cube.header.d
      (task₁).cube.header.cap (R₁+1) (task₁).dim w₁ :=
  (cal.frozenLayout_fields chart reader chargeFit).1

include qpos in
/-- At the calendar's reserved gate ceiling the last header and packet
fields fit below the native address-space limit. -/
theorem SignedCalendarAt.frozenDecoderEnd :
    Allocation.stop fresh₁ cap₁ ceiling₁ (early).outputs w₁ w₁ < 2^w₁ := by
  let room := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  calc
    _ = Allocation.stop fresh₁ cap₁ ((located₁).raw.reserve ceiling₁).size (early).outputs w₁ w₁ :=
      congrArg (fun z => Allocation.stop fresh₁ cap₁ z (early).outputs w₁ w₁) (located₁).reserved_size.symm
    _ < _ := room.2.2.2.2.1

set_option maxHeartbeats 4200000 in
/-- For the actual booted pin of the signed evaluator, all and only genuinely
returned public words decode into original frozen histories. The boot family
here is the very family used by the issued positive cell execution. -/
noncomputable def SignedCalendarAt.frozenIssuedHistoryDecoder
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (pin : Fin ((pairedTableParameters (l+1) (stretch b.σ (l+1))+2)*(adv (adviceScale b.σ b.ρ (l+1))+6)) → Bool) :=
  let blank := TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
  let room := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  let chosen := chosen₁
  reader.installedSupportedPreparations (R:=R₁) (r:=r₁) (rw:=w₁) (pinWidth:=budget₁+6)
    (a:=a₁) (link:=ℓ₁) (ec:=ec₁) (d:=d₁) (gridOrder:=order₁) (copies:=copies₁) (headerFactor:=header)
    (T:=T₁) (Q:=Q) (reserve:=cap₁) (o:=(located₁).outputs) (field:=w₁)
    (prog₁) (program₁) blank (geo₁).fits cal.frozenWitness position sites₁ edges₁ ports₁
    (plan₁) (layout₁) x₁ values wr₁ hm widths₁ slots₁ fit₁ (early).emitter
    (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((located₁).raw.reserve ceiling₁) (task₁) outside₁
    (cal.frozenDecoderTable grid qpos position chart reader chargeFit)
    (cal.frozenDecoderGateFit grid qpos position chart reader chargeFit)
    (cal.frozenDecoderHeaderWidth grid qpos position chart reader chargeFit)
    pin room.2.2.2.1 room.2.1 le_rfl (cal.frozenDecoderEnd grid qpos position chart reader chargeFit) fixed₁
    (grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos) (fun u => (chosen.1 u).1) (chosen.2.choose pin)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedRoster
section
/-! # The funded sparse roster on the original calendar decoder

For every installed calendar column, its original supported preparation runs
with the same routed inputs, rows and report choices as the funded bare launch.
The proof specializes the general supported roster observer to the calendar
decoder, its actual two public budgets and its registered route family.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open TeamContraction TeamContraction.ProcessorSlots

/-- Pair the arguments of a fully applied declaration with their binder names.
Looking up the live pin and the decoder indices this way retains the exact
instances and the dependent memory layouts from the two source declarations. -/
private def namedArguments (e : Expr) : MetaM (Array (Name × Expr)) := do
  let some name := e.getAppFn.constName? | throwError "expected a declaration"
  let mut type := (← getConstInfo name).type
  let mut args := #[]
  for x in e.getAppArgs do
    unless type.isForall do throwError "unexpected extra argument to {name}"
    args := args.push (type.bindingName!, x)
    type := type.bindingBody!.instantiate1 x
  return args

private def asApplication (e : Expr) (name : Name) : MetaM Expr := do
  let some applied ← whnfUntil e name | throwError "expected an application of {name}"
  return applied

/-- Use precisely the argument types of the compiled routed input, including
the matrices' network and the receiving history. The right-hand sigma of the
route determines the two dependent indexing families of the public decoder.
The term produced here is a single application of `fundedRouteObserver`. -/
private def frozenRosterProof : MetaM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType route) fun xs rawEquiv => do
    let values ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
    let some values := values | throwError "the routed input has no matrix family"
    let external := xs.extract (xs.size-3) xs.size
    let original := xs.extract 0 (xs.size-3)
    let sides := (← asApplication rawEquiv ``Equiv).getAppArgs
    let source := (← asApplication sides[0]! ``Sigma).getAppArgs
    let target := (← asApplication sides[1]! ``Sigma).getAppArgs
    let routes ← mkLambdaFVars #[external[1]!] target[0]!
    let reports ← mkLambdaFVars #[external[0]!,external[1]!] target[1]!
    lambdaTelescope source[1]! fun _ parsed => do
      let fields ← namedArguments (← asApplication parsed ``ParsedPreCall)
      let some pin := fields.toList.lookup `live | throwError "missing live wire pin"
      let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
        ((xs.extract 0 (values+1)).push pin)
      let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) (xs.extract 0 values)
      let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
      let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
      let room := mkApp (mkConst ``Nat.le_refl) burst
      let decoderType ← asApplication (← inferType decoder) ``BootedPinStart.PreparedHistoryDecoder
      let indices ← namedArguments decoderType
      -- The funded observer specializes the generator to the sparse driver.
      let inputs := (indices.filter (fun entry => entry.1 != `gen)).map Prod.snd
      let observer := mkAppN (← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.fundedRouteObserver)
        (inputs ++ #[decoder,limit,burst,room])
      forallBoundedTelescope (← inferType observer) (some 1) fun continuation _ => do
        let routed ← mkLambdaFVars external (mkAppN route xs)
        let observed := mkAppN observer (continuation ++ #[routes,reports,routed])
        mkLambdaFVars (original ++ continuation) observed

local elab "frozenRosterStatement%" : term => do
  inferType (← frozenRosterProof)

/-- The full roster assertion on the frozen supported route, quantified over
the installed calendar, its original source family and its physical returns. -/
abbrev SignedCalendarAt.FundedRoutedRoster : Prop := frozenRosterStatement%

/-- Every funded sparse launch on the original column supplies its own placed
roster and row data on the supported team's physical argument visits. -/
theorem SignedCalendarAt.frozenRosterOnRoute : SignedCalendarAt.FundedRoutedRoster := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← frozenRosterProof)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedGeometry
section
/-! # Issued sparse private cells on the single chosen frozen calendar -/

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
local notation3 (prettyPrint := false) "pinBank" =>
  canonicalBank (G:=wiring₁) (bounds).2.1.block (GridHosts.gridRoom wiring₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "bundlesAt(" vs "," h ")" =>
  (plan₁).signedCellBundles prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p arenaBase cap₁


local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card scalarIDs
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁)
  reader.rankFits reader.boxFits).encode h

/-- The frozen history fixes the exact global core before any report is issued. -/
noncomputable def SignedCalendarAt.frozenIssuingCore (values : matrices) (hist : histAt(values)) :=
  coreAt(values,hist)

/-- The compact source roster uses the same chart for all proposed raw pin words. -/
noncomputable def SignedCalendarAt.frozenIssuingRows (values : matrices) (hist : histAt(values))
    (v : (cal.frozenIssuingCore grid qpos position chart reader chargeFit values hist).Route cube.width) :=
  rowsAt(values,hist,v,frame₁)

/-- The routed cell's authentic owner in the original frozen packet. -/
noncomputable def SignedCalendarAt.frozenIssuingOwner (values : matrices) :=
  (plan₁).signedIssuedOwner (R:=R₁) (r:=r₁) (pins:=pins₁) (link:=ℓ₁) (k:=l) (d:=d₁)
    (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1) (s:=size₁) (copies:=copies₁) (T:=T₁)
    prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ values words (leafAt(values)).property
    seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids (bounds).2.1 cube scales.α ξ₁
    (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p

/-- Every returned compact row lies in the team which actually owned its global cell. -/
theorem SignedCalendarAt.frozenIssuingOwner_order (values : matrices) (hist : histAt(values))
    (v : (cal.frozenIssuingCore grid qpos position chart reader chargeFit values hist).Route cube.width)
    (u : Fin (R₁+1)) (i : Fin ((cal.frozenIssuingRows grid qpos position chart reader chargeFit values hist v).cells u).length) :
    let roster := cal.frozenIssuingRows grid qpos position chart reader chargeFit values hist v
    cal.frozenIssuingOwner grid qpos position chart reader chargeFit values hist v (roster.order ⟨u,i⟩)=u :=
  (plan₁).signedIssuedOwner_order (R:=R₁) (r:=r₁) (pins:=pins₁) (link:=ℓ₁) (k:=l) (d:=d₁)
      (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1) (s:=size₁) (copies:=copies₁) (T:=T₁)
      prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ values words (leafAt(values)).property
      seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids (bounds).2.1 cube scales.α ξ₁
      (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p arenaBase cap₁ frame₁ (fun _ => origin₁) hist v u i

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedOriginalInputs
section
/-! # The original free pins and cell bundles on the selected calendar -/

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
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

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
local notation3 (prettyPrint := false) "wiring₁" => SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1)
  prog₁ (geo₁).fits free₁ pins₁
local notation3 (prettyPrint := false) "pinBank" =>
  canonicalBank (G:=wiring₁) (bounds).2.1.block (GridHosts.gridRoom wiring₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "bundlesAt(" vs "," h ")" =>
  (plan₁).signedCellBundles prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p arenaBase cap₁

local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁)
  reader.rankFits reader.boxFits).encode h

/-- The physical free-pin bank is filled at the original grid ports. -/
noncomputable def SignedCalendarAt.frozenIssuingPortSource :
    (Fin pins₁ → Bool) → Ports (fun _ : FreeBlock (R₁) tiles => GridHosts.inputBlockWidth (r₁) (l+1) axes d₁) :=
  pinBank

/-- On every cell of the actual core, retain the selected original list of
bottom bundles before reading the cell's private return. -/
noncomputable def SignedCalendarAt.frozenIssuingBundles (values : matrices)
    (hist : (packHistory (leafAt(values)) (plan₁).compiled.machine.epoch T₁).Index) :
    Fin (cal.frozenIssuingCore grid qpos position chart reader chargeFit values hist).cells →
      List Packing.BottomReports.Bundle :=
  bundlesAt(values,hist)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSourceRoster
section
/-! # The complete original report roster of the selected calendar -/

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

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local notation3 (prettyPrint := false) "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F

private abbrev reportFormat {t c : ℕ} {format : Fin t → ReportLayout} (_ : ReceivedRows format c) := format

set_option cleanup.letToHave false in
set_option maxHeartbeats 4200000 in
/-- All original report operands and the agreement of every received owner
are realized together on the selected frozen calendar. -/
noncomputable def SignedCalendarAt.frozenIssuingRoster (values : matrices) :
    BootedPinStart.SourceRoster (cal.frozenIssuingCore grid qpos position chart reader chargeFit values) pins₁ cube.width :=
  let core := cal.frozenIssuingCore grid qpos position chart reader chargeFit values
  let rows := fun (_ : Fin pins₁ → Bool) => cal.frozenIssuingRows grid qpos position chart reader chargeFit values
  { ports := cal.frozenIssuingPortSource grid qpos position chart reader chargeFit
    site := fun hist => (core hist).owner
    bundles := cal.frozenIssuingBundles grid qpos position chart reader chargeFit values
    charts := fun i hist v => reportFormat (rows i hist v)
    rows := rows
    team := cal.frozenIssuingOwner grid qpos position chart reader chargeFit values
    order := fun _ => cal.frozenIssuingOwner_order grid qpos position chart reader chargeFit values }

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuingRoutes
section
/-! # The original routed inputs at the calendar's issuing roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open TeamContraction TeamContraction.ProcessorSlots

private def appliedAt (type : Expr) (name : Name) : MetaM Expr := do
  let some app ← whnfUntil type name | throwError "expected an application of {name}"
  return app

private def parametersOf (app : Expr) : MetaM (Array (Name × Expr)) := do
  let some name := app.getAppFn.constName? | throwError "expected a declaration"
  let mut type := (← getConstInfo name).type
  let mut fields := #[]
  for arg in app.getAppArgs do
    fields := fields.push (type.bindingName!,arg)
    type := type.bindingBody!.instantiate1 arg
  return fields

/-- Use the original input declaration's telescope to keep its matrix family,
physical address types and live pin. Its last three binders are precisely the
raw input, history and claim of the native roster's route. -/
local elab "calendarRosterDomain%" : term => do
  let raw ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType raw) fun xs equiv => do
    let some mv ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values) |
      throwError "missing source matrices"
    let static := xs.extract 0 mv
    let withMatrices := xs.extract 0 (mv+1)
    let original := xs.extract 0 (xs.size-3)
    let pair := (← appliedAt equiv ``Equiv).getAppArgs
    let source := (← appliedAt pair[0]! ``Sigma).getAppArgs
    lambdaTelescope source[1]! fun _ parsed => do
      let fields ← parametersOf (← appliedAt parsed ``ParsedPreCall)
      let some pin := fields.toList.lookup `live | throwError "missing live native pin"
      let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
        (withMatrices.push pin)
      let core := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingCore) withMatrices
      let roster := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoster) withMatrices
      let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) static
      let task := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenTask) static
      let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
      let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
      let room := mkApp (mkConst ``Nat.le_refl) burst
      let base ← mkAppM ``DiagonalTallyAllocation.BeforeTasks.limit
        #[← mkAppM ``RoutingISA.SignedTaskArena.Layout.before #[task]]
      let decoderFields ← parametersOf (← appliedAt (← inferType decoder) ``BootedPinStart.PreparedHistoryDecoder)
      let decoderArgs := (decoderFields.filter (fun field => field.1 != `gen)).map Prod.snd
      let rosterFields ← parametersOf (← appliedAt (← inferType roster) ``BootedPinStart.SourceRoster)
      -- These are the network dimension, parameters, graph family and its cell count.
      let network := (rosterFields.extract (rosterFields.findIdx (·.1 == `D))
        (rosterFields.findIdx (·.1 == `core))).map Prod.snd
      let args := decoderArgs ++ #[decoder,limit,burst,room] ++ network ++ #[core,roster,base]
      let input := mkAppN (← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes) args
      mkForallFVars original input

/-- The family of physical input types for the calendar issuer, with its installed
site budgets, original core rows, roster and task limit. -/
abbrev SignedCalendarAt.FrozenIssuingRoutes : Type _ := calendarRosterDomain%

/-- The recorded routing equivalence, viewed at the typed first argument of
the issued decoder built from this calendar's original core and source roster. -/
noncomputable abbrev SignedCalendarAt.frozenIssuingRoutes : SignedCalendarAt.FrozenIssuingRoutes := by
  run_tac
    let input ← Lean.mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
    (← Lean.Elab.Tactic.getMainGoal).assign input
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalOwnership
section
/-! # The observed native owner on the original signed tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator

private abbrev NamedArguments := Array (Name × Expr)

private def argument (args : NamedArguments) (name : Name) : MetaM Expr := do
  let some (_, value) := args.find? (fun p => p.1 == name)
    | throwError "missing source argument {name}"
  return value

private def atHead (type : Expr) (name : Name) : MetaM Expr := do
  let some result ← whnfUntil type name | throwError "expected the native source type {name}"
  return result

private def argumentsOf (application : Expr) : MetaM NamedArguments := do
  let some name := application.getAppFn.constName? | throwError "expected a native source declaration"
  let mut type := (← getConstInfo name).type
  let mut args := #[]
  for value in application.getAppArgs do
    let .forallE binder _ body _ := type | throwError "too many source arguments for {name}"
    args := args.push (binder, value)
    type := body
  return args

private def applyNamed (name : Name) (args : NamedArguments) : MetaM Expr := do
  let mut term ← mkConstWithLevelParams name
  let mut type := (← getConstInfo name).type
  while let .forallE binder _ body _ := type do
    term := mkApp term (← argument args binder)
    type := body
  return term

/-- The three routed inputs index a pin, a history, and a subtotal. The result
provides the types of a true route and the reports written on that route. -/
private def preparedFamilies (routes : Expr) : MetaM (Expr × Expr × Expr) := do
  forallBoundedTelescope routes (some 3) fun xs result => do
    unless xs.size == 3 do throwError "expected the pin, history, and subtotal of the source"
    let issued ← atHead result ``Equiv
    let fields ← atHead issued.getAppArgs[1]! ``Sigma
    let routes ← mkLambdaFVars #[xs[1]!] fields.getAppArgs[0]!
    let reports ← mkLambdaFVars #[xs[0]!, xs[1]!] fields.getAppArgs[1]!
    let whole := mkAppN (← mkConstWithLevelParams ``PreparedFields)
      #[← inferType xs[0]!, ← inferType xs[1]!, ← inferType xs[2]!, routes, reports]
    return (whole, routes, reports)

/-- Apply the original-return reindexing lemma to the same candidate receipt
and the two proved equalities for its original exterior and its actual scans. -/
private def originalOwnerTerm : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the calibrated route family"
  forallTelescope shape.value fun parameters selected => do
    let roster ← atHead selected ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
    let native := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let (whole, routes, reports) ← preparedFamilies roster
    let physical ← argumentsOf roster
    withLocalDeclD `f whole fun f => do
      let pin := mkProj ``Sigma 0 f
      let historyAndEntries := mkProj ``Sigma 1 f
      let history := mkProj ``Sigma 0 historyAndEntries
      let entries := mkProj ``Sigma 1 historyAndEntries
      let route := mkProj ``Sigma 0 entries
      let proposed := mkProj ``Sigma 1 entries
      let subtotal := mkProj ``Prod 0 proposed
      let rows := mkProj ``Prod 1 proposed
      let receipt := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedOwnershipAtOfCandidates)
        (parameters ++ #[pin, history, subtotal, route, rows])
      let observed ← argumentsOf (← atHead (← inferType receipt) ``PreparationFrame.ReturnedOwnershipAt)
      let arena := mkApp (mkConst ``SignedTaskArena.Layout.cube) (← argument observed `sa)
      let same ← applyNamed ``BootedPinStart.routedBareTuple_owner_observation
        (#[ (`gen, mkConst ``SparseExterior.driver), (`ar, arena), (`Route, routes), (`Report, reports),
            (`routed, native), (`f, f) ] ++ physical)
      let equations ← atHead (← inferType same) ``And
      let exterior ← atHead equations.getAppArgs[0]! ``Eq
      let scans ← atHead equations.getAppArgs[1]! ``Eq
      let proof ← applyNamed ``PreparationFrame.ReturnedOwnershipAt.onOriginal
        (#[ (`x, ← argument observed `exterior), (`y, exterior.getAppArgs[1]!),
            (`template, ← argument observed `template₀), (`before, ← argument observed `run),
            (`after, scans.getAppArgs[1]!), (`real, receipt), (`same, same) ] ++ observed)
      mkLambdaFVars (parameters.push f) proof

local elab "calendarOriginalOwnerType%" : term => do inferType (← originalOwnerTerm)

/-- The original full prepared tuple at each admitted route of the calibrated calendar. -/
abbrev SignedCalendarAt.FrozenOriginalOwnerStatement : Prop := calendarOriginalOwnerType%

/-- The returned writer has the original exterior and chronological owner scans
of the genuine all-team native prefix on this prepared field. -/
theorem SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates :
    SignedCalendarAt.FrozenOriginalOwnerStatement := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalOwnerTerm)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedBareAt
section
/-! # The original bare tuple of every issued calendar field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

private abbrev selectedFunctionType {X : Type*} (_ : X) := X

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- The complete bare exterior and joint native prefix returned by this particular
roster, as a function of an issued field. -/
noncomputable def PreparedHistoryDecoder.OriginalBareAtRoutes : Type _ :=
  selectedFunctionType (routedBareTuple routed)

/-- Read the original bare tuple using the exact routed inverse. -/
noncomputable abbrev PreparedHistoryDecoder.bareAtRoutes :
    decoder.OriginalBareAtRoutes limit burst privateSize core roster taskBase routed :=
  routedBareTuple routed

end TeamContraction.ProcessorSlots.BootedPinStart

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

private def bareOnSelectedRoutes : MetaM Expr := do
  let .defnInfo declaration ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the calibrated family of issuing routes"
  forallTelescope declaration.value fun parameters result => do
    let some roster ← whnfUntil result ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the selected source roster"
    let routed := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let native ← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.bareAtRoutes
    mkLambdaFVars parameters (mkAppN native (roster.getAppArgs.push routed))

local elab "selectedBareTupleType%" : term => do inferType (← bareOnSelectedRoutes)

/-- The selected roster's physical bare-tuple family on the original calendar. -/
noncomputable abbrev SignedCalendarAt.FrozenOriginalBareTuples : Type _ := selectedBareTupleType%

/-- Return the selected positive exterior and every team's original native preparation
at the issued field. -/
noncomputable abbrev SignedCalendarAt.issuedBareTupleAtOfCandidates : SignedCalendarAt.FrozenOriginalBareTuples := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← bareOnSelectedRoutes)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedNativeGuess
section
/-! # The original native guess at each issued tuple and team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 800000 in
/-- The exposed local guess is the decoding of the original full pin on this team. -/
def PreparedHistoryDecoder.OriginalNativeGuesses : Prop :=
  ∀ (f : _) (u : Fin (R+1)),
    (((decoder.bareAtRoutes limit burst privateSize core roster taskBase routed f).2 u).1) =
      (G.jointGuess (fun i => (args i).ibase) (fun i => (args i).hbase) (fun i => (args i).starbase)).symm f.1 u

/-- Every team initially reads its own part of the source pin. This holds before applying a private report or accepted predicate. -/
theorem PreparedHistoryDecoder.guessAtRoster :
    decoder.OriginalNativeGuesses limit burst privateSize core roster taskBase routed := by
  intro f u
  rfl

end TeamContraction.ProcessorSlots.BootedPinStart

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

private def originalGuessSelection : MetaM Expr := do
  let .defnInfo issuing ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the calibrated issuing routes"
  forallTelescope issuing.value fun inputs family => do
    let some source ← whnfUntil family ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the actual field and report roster"
    let route := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) inputs
    let read ← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.guessAtRoster
    mkLambdaFVars inputs (mkAppN read (source.getAppArgs.push route))

local elab "selectedGuessStatement%" : term => do inferType (← originalGuessSelection)

/-- The original field's restored native digits, at all actual calibration parameters. -/
abbrev SignedCalendarAt.FrozenOriginalGuesses : Prop := selectedGuessStatement%

/-- Each team's guess in the original issued preparation is the corresponding
part of the full pin in that same issued field. -/
theorem SignedCalendarAt.issuedOriginalGuessOfCandidates : SignedCalendarAt.FrozenOriginalGuesses := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalGuessSelection)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end
