-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0191
import OAI.Fused.W0210
import OAI.Fused.W0216
import OAI.Fused.W0203
import OAI.Fused.W0206
import OAI.Fused.W0213
import OAI.Fused.W0177
import OAI.Fused.W0212
import OAI.Fused.W0198
import OAI.Fused.W0035
import OAI.Fused.W0165
import OAI.Fused.W0144
import OAI.Fused.W0154
import OAI.Fused.W0214
import OAI.Fused.B0374x0
import OAI.Fused.W0190
import OAI.Fused.W0195
import OAI.Fused.W0178

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedPublicationOpenRoom
section
/-! # Opening a report at the destination of the issued geometry table -/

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

open Packing.RoutingOutputs

local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local notation "nativeCells" => Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation "liveCount" => (R₁+1)*tiles
local notation3 (prettyPrint := false) "issuedDir" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "sourceOrigin" => Allocation.dest ((initial₁).next+7*(dir₁).candidates)
  cap₁ ceiling₁ (located₁).outputs w₁
local notation3 (prettyPrint := false) "issuedOrigin" => Allocation.dest ((initial₁).next+7*(issuedDir).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁

private abbrev reportRoom (ar : SignedTaskArena.Layout) (base origin entries live cells w : ℕ) : Prop :=
  let table := bases origin ar.cube.cables ar.cube.cells entries
  ar.OpenRoom base table.ends (controlsBase origin ar.cube.cables ar.cube.cells entries live)
    table.livePairs live entries (2^BottomReports.BundleSort.markedDepth cells entries) w

private theorem reportRoom_of_coordinates {ar : SignedTaskArena.Layout}
    {base reserved issued entries live cells w : ℕ} (location : issued=reserved)
    (count : cells=ar.cube.cells) (room : reportRoom ar base reserved entries live cells w) :
    reportRoom ar base issued entries live ar.cube.cells w := by
  rw [location,←count]
  exact room

/-- Use the measured space of an arbitrary returned processor at the address of
the issued directory and table, with the sort depth of the planner's own cell array. -/
theorem SignedCalendarAt.openRoomAtIssuedOrigin {base : ℕ}
    (room : (planner₁).OpenRoom base
      (bases sourceOrigin (planner₁).cube.cables (planner₁).cube.cells J₁).ends
      (controlsBase sourceOrigin (planner₁).cube.cables (planner₁).cube.cells J₁ liveCount)
      (bases sourceOrigin (planner₁).cube.cables (planner₁).cube.cells J₁).livePairs
      liveCount J₁ (2^BottomReports.BundleSort.markedDepth nativeCells J₁) w₁) :
    (planner₁).OpenRoom base
      (bases issuedOrigin (planner₁).cube.cables (planner₁).cube.cells (dir₁).entries).ends
      (controlsBase issuedOrigin (planner₁).cube.cables (planner₁).cube.cells (dir₁).entries
        ((dir₁).teams*(dir₁).sites))
      (bases issuedOrigin (planner₁).cube.cables (planner₁).cube.cells (dir₁).entries).livePairs
      ((dir₁).teams*(dir₁).sites) (dir₁).entries
      (2^BottomReports.BundleSort.markedDepth (planner₁).cube.cells (dir₁).entries) w₁ := by
  have destination := (cal.frozenIssuedPlacement grid qpos position chart reader chargeFit).2.2.1
  have cells := congrArg (fun t : SignedTaskArena.Layout => t.cube.cells)
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  exact reportRoom_of_coordinates (ar:=planner₁) (base:=base) (entries:=J₁) (live:=liveCount)
    (cells:=nativeCells) (w:=w₁) destination cells room

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSourceViewOnInputs
section
/-! # The actual checked site and its reached source on the issued calendar -/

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
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs


local notation3 (prettyPrint := false) "registeredFrames" =>
  fun u : Fin (R₁+1) => ((cal.frozenSites oper.grid qpos position chart reader chargeFit).publicWords u 0).val
local notation3 (prettyPrint := false) "sources(" values "," hist ")" =>
  cal.issuedReportSourceAt oper.grid qpos position chart reader chargeFit values hist
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
open RoutingISA.Evaluator.SignedPrep

set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

/-- Every checked calendar route, on those same installed frames, gives
a source-state equality for each padded selector, report proposal and team. -/
noncomputable def SignedCalendarAt.frozenSourceViewOnInputs
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool)
    (checked : CheckedRouteInputs (cal.frozenRoutedAt oper.grid qpos position chart reader chargeFit values h i hist claim
      ((selectedTask).lookupFrame 0) (frameEntries(values) hist)))
    (q : {v // ((sources(values,hist)) registeredFrames).pins v})
    (proposal : ((sources(values,hist)) registeredFrames).actual q.val) (u : Fin (R₁+1)) :
    TeamContraction.UniformOwnedReadback w₁ :=
  checked.sites.uniformOwnedReadback (physical:=registeredFrames) planner₁ (sources(values,hist))
    (cal.frozenSites_frames oper.grid qpos position chart reader chargeFit)
    (cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values hist) q proposal u

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReadbackAt
section
/-! # Apply a retained publication at one native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- Read the protected source banks on the actual prefix with the observed header. -/
theorem PublishedReadbackFamily.readAt {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    {A : StartupArena} {L : WireLayout (R+1) r link} {fixed : Block (R+1)} {dest entries indices : ℕ}
    (read : PublishedReadbackFamily task boot A L fixed dest entries indices)
    (x : {ext // PositiveExterior G args pin w ext})
    (active : PinStart.JointPrefix task.id (fun u => (boot x u).start)) (u : Fin (R+1))
    (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (same : p.bits=observed L x.val fixed) :
    BootedPinStart.PublishedSourceReadback task (boot x) active u A p dest entries indices := by
  intro wire₀ hdr₀ len₀ pub₀ op₀ regs₀ mem₀ who sourceFrame site proto amount route owned
  exact read x active u p same sourceFrame site owned

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalPostWriterFamily
section
/-! # Physical post requests on the original positive starts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- Build a post request at every actual positive exterior and native prefix
for the header observed on its physical wires. -/
def OriginalWriterFamily {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (L : WireLayout (R+1) r link) (fixed : Block (R+1)) : Type :=
  (x : {ext // PositiveExterior G args pin w ext}) →
    (active : PinStart.JointPrefix task.id (fun i => (boot x i).start)) → (u : Fin (R+1)) →
    (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap task.cube.teams task.dim w) →
    p.bits=observed L x.val fixed → FragmentRows.WriterPostRequest task (boot x) active u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPostOperandsFromFeasibility
section
/-! # The deployed physical post operands on an original positive processor prefix -/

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


local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "ctl₁" => RoutingOutputs.controlsBase origin₁
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)
local notation3 (prettyPrint := false) "offsets₁" =>
  (RoutingOutputs.bases origin₁ (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries).ends
local notation3 (prettyPrint := false) "guesses₁" => Fintype.card (Guess (Fin params₁) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

local notation3 (prettyPrint := false) "publicRoute" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u publicRoute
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
local notation3 (prettyPrint := false) "rawTally" => SignedTaskArena.rawAddress initial₁
  (selectedTask).cube.header.profile (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap

open TeamContraction.JointHeader
local notation3 (prettyPrint := false) "boot(" live ")" => (boots₁).2.choose live

/-- Static feasibility on the actual deployed packet, control pointer and team count. -/
def SignedCalendarAt.NativeWriterFeasibility : Prop :=
  let task := selectedTask
  let sorts := cal.frozenPacketSortShape grid position
  task.DeployedFeasiblePost initial₁ directory₁ ctl₁ cap₁ cube.pred (BorderVNP.Cube.alphabet scales.α (l+1))
        task.cube.header.cap w₁ readerInputs guesses₁ reader.gates pins₁ r₁ sorts.1 sorts.2.1
        (Nat.clog 2 (r₁*(2*l+1)+1)) outside₁
        ⌈publicWork (task.cube.n+1) scales.α r₁ (l+1) (R₁+1)⌉₊
        ⌈localWork (task.cube.n+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊ reader.charge (R₁+1) params₁ scalars₁

/-- All physical requests on the positive starts of the selected calendar. -/
noncomputable def SignedCalendarAt.NativeWriterFamily (live : Fin pins₁ → Bool) : Type :=
  BootedPinStart.OriginalWriterFamily selectedTask (boot(live)) layout₁ hold₁

set_option cleanup.letToHave false in
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 16000 in
/-- At the installed grid, any actual positive startup, original prefix and
observed public fields determine the complete physical post operands. -/
noncomputable def SignedCalendarAt.postOperandsWithFeasible
    (feasible : cal.NativeWriterFeasibility grid qpos position chart reader chargeFit)
    (live : Fin pins₁ → Bool)
    : cal.NativeWriterFamily grid qpos position chart reader chargeFit live :=
  fun x active u fields seen =>
    let b₀ := boot(live)
    let node := b₀ x u
    have keptSource : BootedPinStart.PublishedSourceReadback selectedTask (b₀ x) active u initial₁ fields origin₁
        (6+3*reader.gates+readerInputs) pins₁ :=
      BootedPinStart.PublishedReadbackFamily.readAt selectedTask b₀
        (cal.frozenPublishedReadback grid qpos position chart reader chargeFit hold₁ live)
        x active u fields seen
    have baseAt : (node.start.pub 0).val=(initial₁).frame :=
      congrFun (cal.frozenSites_frames grid qpos position chart reader chargeFit) u
    let request : FragmentRows.WriterPostRequest selectedTask (b₀ x) active u := {
      directory := directory₁
      offsets := offsets₁
      control := ctl₁
      liveStart := (RoutingOutputs.bases origin₁ (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries).livePairs
      portCount := (directory₁).teams*(directory₁).sites
      limit := outside₁
      budget := (selectedCost).argumentsCalls
      startup := initial₁
      reserve := cap₁
      «axes» := cube.pred
      groups := BorderVNP.Cube.alphabet scales.α (l+1)
      cap := (selectedTask).cube.header.cap
      query := readerInputs
      guesses := guesses₁
      gates := reader.gates
      indexWidth := pins₁
      parameters := params₁
      scalars := scalars₁
      batch := r₁
      length := l+1
      logPower := E+2
      readerTicks := reader.charge
      alpha := scales.α
      exponent := ξ₁
      wp := (cal.frozenPacketSortShape grid position).1
      wd := (cal.frozenPacketSortShape grid position).2.1
      privateSize := Nat.clog 2 (r₁*(2*l+1)+1)
      fields := fields
      head := baseAt
      feasible := feasible
      destination := origin₁
      readback := keptSource
      team := u
      slot := ad₁
      packet := packet₁ u
      copy := (wiringWith prog₁ P₁ selectedSites pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits).transferFrame u (layout₁).header (initial₁).broadcastBase
      advice := ((initial₁).unitAddresses ad₁ (packet₁ u)).advice
      layout := cal.frozenPublicationPinLayout grid qpos position chart reader chargeFit u
      gap := (selectedTask).p.privateGap
      base := signedBudgetWords w₁ outside₁
      packetOrigin := origin₁
      cables := (selectedTask).cube.cables
      cells := (selectedTask).cube.cells
      rawBase := rawTally
      who := u.val
      subtotal := w₁
      fresh := fresh₁
      areaSlots := cap₁
      gateCount := (table₁).size
      outputs := (located₁).outputs
      width := w₁
      off := (initial₁).literal/4
      stripe := stripe₁
      literal := cal.frozenPublicationLiteral grid qpos position chart reader chargeFit u }
    request

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportKTerm
section
/-! # Forming the frozen report certificate from its selected frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction RoutingISA.Evaluator.SignedPrep

private def instanceSlot (parameter : LocalDecl) : MetaM Name := do
  if !parameter.binderInfo.isInstImplicit then return parameter.userName
  unless parameter.type.isAppOf ``Fintype do
    throwError "unexpected instance parameter in the selected report"
  let type := parameter.type.appArg!
  return Name.str `fintypeFor (← type.fvarId!.getUserName).toString

private def reportParams (type : Expr) (head : Name) : MetaM (Expr × NameMap Expr) := do
  let some app ← whnfUntil type head | throwError "expected {head} in the selected report"
  let info ← getConstInfo head
  forallTelescope info.type fun ps _ => do
    let mut args : NameMap Expr := {}
    for p in ps, v in app.getAppArgs do
      args := args.insert (← instanceSlot (← p.fvarId!.getDecl)) v
    return (app,args)

private def reportArg (args : NameMap Expr) (key : Name) : MetaM Expr := do
  let some arg := args.find? key | throwError "missing {key} in the selected report"
  return arg

private partial def staticKWithInventory (provider index : TSyntax `term) : TermElabM Expr := do
  match provider with
  | `(($t)) => staticKWithInventory t index
  | `($fn $args*) => elabTerm (← `($fn $args* (I := $index))) none
  | _ => throwError "expected the frozen calibration and history application"

private def frozenKSpine (provider : TSyntax `term) (fixed word site frame : Expr) : TermElabM Expr := do
  let (_,fr) ← reportParams (← inferType frame) ``PreparationFrame
  forallBoundedTelescope (← inferType site) (some 2) fun inputs result => do
    unless inputs.size == 2 do throwError "expected an exterior and team for the selected site"
    let (_,atSite) ← reportParams result ``CandidateSite
    let mut args : NameMap Expr := {}
    for n in [`L,`pin,`pub,`mac,`reg,`mem] do
      args := args.insert n (← reportArg fr n)
    args := args.insert `broadcastHeader (← reportArg fr `header)
    for n in [`X,`pp,`lp,`group,`I,`sizes,Name.str `fintypeFor "I"] do
      args := args.insert n (← reportArg atSite n)
    for (target,source) in [(`representative,`owner),(`initialBase,`frame),(`receiving,`receivingBase),
        (`resides,`host),(`keyID,`key)] do
      args := args.insert target (← reportArg atSite source)
    let team := inputs[1]!
    for (target,source) in [(`pinSites,`pins),(`broadcastFrame,`f),(`guess,`guess)] do
      args := args.insert target (← mkLambdaFVars #[team] (← reportArg atSite source))
    args := args.insert `inputFields (← mkLambdaFVars inputs (← reportArg atSite `fields))
      |>.insert `fixed fixed |>.insert `raw word |>.insert `site site |>.insert `frame frame
    let index ← exprToSyntax (← reportArg atSite `I)
    let providerExpr ← staticKWithInventory provider index
    let op := ``SignedCalendarAt.frozenReportK
    let info ← getConstInfo op
    forallTelescope info.type fun binders _ => do
      let keys ← binders.mapM fun b => b.fvarId!.getUserName
      let some hist := keys.idxOf? `hist | throwError "expected a frozen-history parameter"
      let actual := providerExpr.getAppArgs
      unless actual.size > hist do throwError "supply the calibration, values and history"
      let static := actual.extract 0 (hist+1)
      let later ← (binders.extract (hist+1) keys.size).mapM fun b => do
        instanceSlot (← b.fvarId!.getDecl)
      unless later[0]? == some `X && later.back? == some `frame do
        throwError "expected the original site and frame of the frozen report: {later}"
      let fn := Lean.mkConst op [← getDecLevel (← reportArg atSite `I)]
      let applied ← later.mapM fun key => do
        let arg ← reportArg args key
        return arg
      return mkAppN (mkAppN fn static) applied

private def keepLookupParameters (s : Expr) (op : Name) : MetaM Expr := do
  let (head, args) ← reportParams (← inferType s) ``PreparationFrame.SelectedLookupSites
  let info ← getConstInfo op
  forallTelescope info.type fun binders _ => do
    let mut applied := #[]
    for p in binders do
      let key ← instanceSlot (← p.fvarId!.getDecl)
      if key == `chosen then return mkApp (mkAppN (Lean.mkConst op head.getAppFn.constLevels!) applied) s
      applied := applied.push (← reportArg args key)
    throwError "expected the chosen lookup argument"

/-- Use the return family and its preparation frame to specialize the frozen
certificate with the exact inventory and physical input functions. -/
elab "frozenReportKAtSite%" provider:term:max fixed:term:max word:term:max site:term:max frame:term:max : term => do
  frozenKSpine provider (← elabTerm fixed none) (← elabTerm word none)
    (← elabTerm site none) (← elabTerm frame none)

/-- Form the same certificate directly on the issued lookup, retaining the
enumerations with which its sites and preparation frame were selected. -/
elab "frozenReportKAtLookup%" provider:term:max fixed:term:max word:term:max lookup:term:max : term => do
  let s ← elabTerm lookup none
  let site ← keepLookupParameters s ``PreparationFrame.SelectedLookupSites.returnedSite
  let frame ← keepLookupParameters s ``PreparationFrame.SelectedLookupSites.installedFrame
  frozenKSpine provider (← elabTerm fixed none) (← elabTerm word none) site frame

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReportStage
section
/-! # Report stages on the frame that supplied the candidate sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Read a report stage at the original sites, frame, and inventory of a
supplied frozen report predicate. -/
elab "originalReportStage% " certificate:term:max stage:term:max : term => do
  let report ← elabTerm certificate (some (mkSort .zero))
  let stage ← elabTerm stage (some (Lean.mkConst ``TeamContraction.CandidateReportStage))
  let some original ← whnfUntil report ``SignedCalendarAt.frozenReportK |
    throwError "expected a frozen report predicate on the returned sites"
  let family := Lean.mkConst ``SignedCalendarAt.frozenReportTest original.getAppFn.constLevels!
  return mkApp (mkAppN family original.getAppArgs) stage

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalHostLedgerTerm
section
/-! # Installing the original host reader at its observed registered route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction
open private replayParameters replayParameter from OAI.Fused.W0144

private def sourceReader (issued : Expr) : TermElabM Expr := do
  let name := ``SignedCalendarAt.frozenIssuedHostSource
  unless issued.isAppOf name do throwError "expected the calibrated host reader"
  forallTelescope (← getConstInfo name).type fun parameters _ => do
    let mut afterValues := false
    for i in [:parameters.size] do
      let binder ← parameters[i]!.fvarId!.getUserName
      if afterValues && binder == `hist then
        return mkAppN issued.getAppFn (issued.getAppArgs.extract 0 (i+1))
      afterValues := binder == `values
    throwError "missing the model history on the host reader"

/-- Install the reader on the original returned rows and symbols at team zero. The handoff
supplies the actual delivery, table-entry identifiers and row count. The two final arguments
are the matching assignment and its observation on the same registered route. -/
elab "originalHostLedger% " issued:term:max sites:term:max rows:term:max writer:term:max
    symbols:term:max handoff:term:max matched:term:max observed:term:max : term => do
  let reader ← sourceReader (← elabTerm issued none)
  let selected ← replayParameters (← elabTerm sites none) ``PreparationFrame.SelectedLookupSites
  let hand ← elabTerm handoff none
  let inputs ← replayParameters hand ``OwnedHandoff
  let delivery ← replayParameter inputs `f
  let sent ← replayParameters delivery ``ReturnedDelivery
  let mut fields := inputs
  for (input, source) in [(`x, `ext), (`route, `L), (`in₀, `pin), (`hist, `H), (`owner, `owner)] do
    fields := fields.insert input (← replayParameter sent source)
  for index in [`ib, `hb, `sb] do
    fields := fields.insert index (← replayParameter selected index)
  fields := fields.insert `delivery delivery |>.insert `recordCount (← replayParameter inputs `count)
    |>.insert `owned (← elabTerm rows none) |>.insert `writer (← elabTerm writer none)
    |>.insert `symbols (← elabTerm symbols none) |>.insert `handoff hand
  let route ← elabTerm matched none
  let receipt ← elabTerm observed none
  forallBoundedTelescope (← whnf (← inferType reader)) (some 21) fun parameters _ => do
    let mut args := #[]
    for parameter in parameters do
      let binder ← parameter.fvarId!.getDecl
      let value ← if binder.userName == `anchor then
        elabTerm (← `(0)) (some (binder.type.replaceFVars (parameters.extract 0 args.size) args))
        else replayParameter fields binder.userName
      args := args.push value
      if binder.userName == `handoff then return mkAppN reader (args ++ #[route, receipt])
    throwError "missing the observed handoff on the original host reader"

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPlannerArgumentCharge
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

open RoutingISA.Evaluator.ScheduleClock _root_.OAI.Computability.BorderVNP.Cube

/-- The same chamber and local-sort charge holds on the planner's original
network cardinalities. The bounds use the actual two depths in its gate table. -/
theorem SignedCalendarAt.frozenPlannerArgumentRate (bound : LocatedTableArgumentAt cube b (l+1))
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := cal.frozenPlannerTask grid qpos position chart reader chargeFit
    let ar := task.cube
    let sort := cal.frozenPacketSortShape grid position
    let X := exterior ξ₁ r₁ (l+1)
    ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ), let g := LabelIndex.layout frame after
      g.cells=ar.cells → g.cableCount=ar.cables → g.deliveryCount=((dir₁).directory pp lp).length → g.labels=ar.alphabet →
      (CubeConstants.install task.id).slots+argumentDirectory ar.cells (dir₁).entries+
        32*descriptorTicks g after (ar.alphabet-1) (ar.n+1) (LocalRow.weightLayout ar frame axis) (LocalRow.teamLayout ar R₁)+
        (82*g.cableCount+cubeCoefficient ar.n ar.b ar.h ar.K ar.s (Tally.argumentWidth ar.n ar.b ar.h ar.K ar.s)*(ar.alphabet^2+X+1))+
        cellWork w₁ (2^sort.1+2^sort.2.1) (ar.teams*(task.p.parameters*Nat.clog 2 (r₁*(2*l+1)+1))) X ≤
        (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls := by
  have same := (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit)
  rw [same]
  exact cal.frozenSites_argument_window grid qpos position chart reader chargeFit bound rate

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredFundedRead
section
/-! # Selecting the funded reader on the bank that received the report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term DiagonalTallyCellReports

/-- Apply the registered funded reader to one field and team using the physical
bank named in the allocation and the memory named in the marker observation. -/
elab (name := registeredFundedRead)
    "registeredFundedRead% " reader:term:max field:term:max team:term:max
    allocation:term:max marker:term:max : term => do
  let read ← elabTerm reader none
  let f ← elabTerm field none
  let u ← elabTerm team none
  let allocated ← elabTerm allocation none
  let marked ← elabTerm marker none
  let some layout ← whnfUntil (← inferType allocated) ``ReportAllocation |
    throwErrorAt allocation "expected a returned report allocation"
  let #[_, _, banks, _, _, _] := layout.getAppArgs |
    throwErrorAt allocation "expected the bank of the allocated report"
  let some observation ← whnfUntil (← inferType marked) ``SignedCalendarAt.frozenIssuedMarkers |
    throwErrorAt marker "expected the marker observation on the returned memory"
  return mkAppN read #[f, u, banks, observation.getAppArgs.back!, marked]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportPhysicalRead
section
/-! # Funding a cell report with its returned allocation and owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports

private theorem reportedOwnerRows {a : CubeArena.Layout} {R : ℕ}
    {packetOwner residentOwner : (Packet a.n a.header.d a.header.blocks → Cube.Selector a.n a.K a.h) →
      Fin a.header.d → Fin (R+1)}
    {packetLabel residentLabel : Fin a.cells → Label (a.n+1) a.header.d}
    {packet : Routed (b:=a.b) (s:=a.s) packetOwner}
    {resident : Routed (b:=a.b) (s:=a.s) residentOwner} {read : Fin a.cells → ℕ}
    (words : routedOwnerWord a packetOwner packetLabel packet = routedOwnerWord a residentOwner residentLabel resident)
    (returned : ∀ c, read c = (residentOwner resident.1 (residentLabel c (chosen a.b a.s resident.1))).val) :
    ∀ c, read c = (packetOwner packet.1 (packetLabel c (chosen a.b a.s packet.1))).val := by
  intro c
  apply (returned c).trans
  simpa only [routedOwnerWord, dite_eq_left c.isLt] using (congrFun words c.val).symm

/-- The physical seed and allocation of precisely the cells reported by this return. -/
def attainedOriginalReportOperands (prepared : Expr) : TermElabM (Expr × Expr) := withoutErrToSorry do
  let checked := mkProj ``And 0 prepared
  let agreement ← exprToSyntax (mkProj ``And 1 prepared)
  let source ← exprToSyntax (mkProj ``And 0 checked)
  let bank ← exprToSyntax (mkProj ``And 1 checked)
  let seed ← elabTerm (← `(SameReportCells.source_seed $agreement $source)) none
  let allocation ← elabTerm (← `(SameReportCells.source_allocation $agreement $bank)) none
  synthesizeSyntheticMVarsNoPostponing
  return (← instantiateMVars seed, ← instantiateMVars allocation)

private def recordedArgument (app : Expr) (key : Name) : MetaM Expr := do
  let ci ← getConstInfo app.getAppFn.constName!
  forallBoundedTelescope ci.type (some app.getAppNumArgs) fun formals _ => do
    let some i ← formals.findIdxM? (fun x => return (← x.fvarId!.getUserName) == key)
      | throwError "missing original return field {key}"
    return app.getAppArgs[i]!

private def bankEquality (op : Expr) (key : Name) : MetaM Expr := do
  let next ← whnf (← inferType op)
  unless next.isForall && next.bindingName! == key do throwError "missing original bank field {key}"
  let some eq ← whnfUntil next.bindingDomain! ``Eq | throwError "expected original bank address equality"
  return mkApp op (← mkEqRefl eq.getAppArgs[1]!)

/-- Apply the previously funded reader through its original seed, cell allocation,
signed owner word, first address and stride. The remaining arguments start at
the physical cable rows for this particular sparse emission. -/
def physicalReadOnOriginalReport (funded field team actual attended selected ownerWord seed allocation
    marker fit cells emission : Expr) : TermElabM Expr := withoutErrToSorry do
  let f ← exprToSyntax field
  let u ← exprToSyntax team
  let src ← exprToSyntax seed
  let alloc ← exprToSyntax allocation
  let marked ← exprToSyntax marker
  let paid ← exprToSyntax funded
  let earned ← elabTerm (← `(registeredFundedRead% $paid $f $u $alloc $marked)) none
  let some stamp ← whnfUntil (← inferType attended) ``Eq | throwError "expected the actual original routed owner visit"
  let some visits ← whnfUntil stamp.getAppArgs[1]! ``PinStart.ownedVisits | throwError "missing original owned visit"
  let id ← exprToSyntax (← recordedArgument visits `id)
  let starts ← exprToSyntax (← recordedArgument visits `S)
  let active ← exprToSyntax (← recordedArgument visits `p)
  let run ← elabTerm (← `(PinStart.visits $id $starts (u:=$u) ($active $u))) none
  synthesizeSyntheticMVarsNoPostponing
  let run ← instantiateMVars run
  let controls ← exprToSyntax (← mkProjection run `controls)
  let reports ← exprToSyntax (← mkProjection run `reports)
  let some same ← whnfUntil (← inferType ownerWord) ``Eq | throwError "expected the two original owner words"
  let some written ← whnfUntil same.getAppArgs.back! ``routedOwnerWord | throwError "missing the returned owner"
  let native ← exprToSyntax written.getAppArgs.back!
  let C ← exprToSyntax actual
  let chosen ← exprToSyntax selected
  let declared ← exprToSyntax (← mkProjection actual `declared)
  let numbers ← elabTerm (← `(registeredOwnerWords% $chosen on $native matching $declared)) none
  synthesizeSyntheticMVarsNoPostponing
  let numbers ← exprToSyntax (← instantiateMVars numbers)
  let e ← exprToSyntax emission
  let returned ← elabTerm (← `(originalOwnersAtEmission% $C $numbers $u $controls $reports $src $alloc $e)) none
  synthesizeSyntheticMVarsNoPostponing
  let read ← mkAppM ``reportedOwnerRows #[ownerWord, ← instantiateMVars returned]
  let original := mkAppN (← instantiateMVars earned) #[seed, allocation, fit, ← mkEqSymm cells, emission, read]
  bankEquality (← bankEquality original `bankStart) `stride

end Diagonal

end BorderVNP
end Computability
end OAI
end
