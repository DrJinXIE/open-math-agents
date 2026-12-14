-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0374x1
import OAI.Fused.W0132
import OAI.Fused.W0125
import OAI.Fused.W0188
import OAI.Fused.W0170
import OAI.Fused.W0167
import OAI.Fused.W0191

-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPrivateWordReadback
section
/-! # The geometry and private words read from the original frozen packet -/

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
set_option maxHeartbeats 3200000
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

variable {SeedInput : Type} [Fintype SeedInput] (x : SeedInput → Bool)
local notation3 (prettyPrint := false) "words" => ((plan.execute G₀ order position SeedInput).choose).eval x
local notation3 (prettyPrint := false) "good" => (plan.frozenLeaf G₀ order position W code sites edges ports table x).property
variable (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code sites edges ports table x)
      plan.compiled.machine.epoch T).Index)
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
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
open BorderVNP.Cube VPVNP.BurstRAM VPVNP.VerifierNetwork
open Packing.RoutingOutputs Packing.CellAddressCircuit GeometryFrameEncoding DiagonalResidueRAM

variable {mw reserve cellBits : ℕ}
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (origin : ℕ) (mem : Memory mw)

local notation3 (prettyPrint := false) "data" => plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x
  wr hm widths ord bf G₁ number vf cf extend q
local notation3 (prettyPrint := false) "rawPins" => @TerminalCells.originalPins ((fan S)^T) tiles _ sitePos
  (RowTrace.flatOffset (RowTrace.compiledOffset S (d+1)) T)
local notation3 (prettyPrint := false) "reportEdgeEq" =>
  (plan.signedReportArena_cables p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local notation "rest" => Frame.initial (fun _ : Outputs 0 mw => Sum.inr false)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
/-- The geometry image and private words of the attained terminal packet are precisely
those of the numbered sites, ports and cable rectangle read by the report program.
Its empty output tail contributes no extra words. -/
theorem frozenCandidateReportFieldWords
    (issued : Image (data).1 rawPins (id : Fin ((R+1)*tiles) → Fin ((R+1)*tiles)) (data).2 origin (readings mem) ∧
      ∀ i : Fin (cells+((deliveries).entries+cells)),
        readings mem (origin+(B).edgeRows*3+RoutingOutputs.count (B).edgeRows cells (deliveries).entries ((deliveries).teams*(deliveries).sites)+i.val) =
          ParseBatchSort.value (fun j => (privateViews (data).1 rawPins).eval (data).2 (i,j))) :
    Image ((data).1.castRect rfl reportEdgeEq) ((B).siteID ∘ original) ((B).portID ∘ live ∘ finProdFinEquiv.symm)
        (data).2 origin (readings mem) ∧
      ∀ i : Fin (((arena).cells+((deliveries).entries+(arena).cells))+0),
        mem (origin+(arena).cables*3+RoutingOutputs.count (arena).cables (arena).cells (deliveries).entries ((deliveries).teams*(deliveries).sites)+i.val) =
          word mw (ParseBatchSort.value fun j => (withPrivateViews ((data).1.castRect rfl reportEdgeEq)
            ((B).siteID ∘ original) rest).eval (data).2 (.inl (i,j))) := by
  have named : rawPins=(B).siteID ∘ original :=
    plan.frozen_original_pins G₀ order position W code sites edges ports table x q deliveries sitePos
  constructor
  · apply Image.castCables
    exact plan.frozen_routing_image G₀ order position W code sites edges ports table x q deliveries sitePos
      (data).1 (data).2 origin (readings mem) issued.1
  · apply castCables_privateWords reportEdgeEq
    apply privateWords_without_tail
    intro i
    exact (issued.2 i).trans (congrArg
      (fun pins => ParseBatchSort.value (fun j => (privateViews (data).1 pins).eval (data).2 (i,j))) named)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPrivateFunding
section
/-! # Private source bounds on the selected signed calendar -/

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
local notation3 (prettyPrint := false) "arena" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "directory" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description

/-- The retained packet, scalar codes and sparse interpreter all use the actual
calendar's widths and original frozen arena. -/
theorem SignedCalendarAt.frozenPrivateFunding (funding : FrozenPrivateFundingAt cube b header (l+1)) :
    FrozenIntervalBudget S (l+1) r₁ d₁ T₁ copies₁ header ℓ₁ w₁ (E+2) (arena).p ∧
    (∀ z : paid.Entry, cube.scalarNumber paid (.inl z) ≤ (arena).p.report.gadgets-1) ∧
    (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
      cube.cubeID paid z ≤ (arena).p.report.gadgets-1) ∧
    SparseExterior.PrivateCallsAt 3076 (tableLimit paid) (breadth+10) (sourcePower+1)
      (16*(paid.count+1)) 1 (E+2) (l+1) r₁ ∧
    ((arena).p.report.gadgets-1).size+1 ≤ breadth*(logWidth r₁ (l+1)+1)^sourcePower ∧
    0 < w₁ ∧ w₁ ≤ l+1 ∧
    SignedTaskArena.scratchWindow (l+1) ≤ (arena).p.scratchStride ∧
    SignedTaskArena.burstWindow (l+1) ≤ (arena).p.burstStride := by
  obtain ⟨budget,scalar,table⟩ := funding.2 l size₁ initial₁ directory cap₁ ceiling₁
    (located₁).outputs w₁ (located₁).directories
  rw [grid.link_eq] at budget
  have fifth : TeamScales.width (l+1) (1/5) ≤ l+1 := by
    apply Nat.floor_le_of_le
    have size : 1 ≤ ((l+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos l
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le size (by norm_num : (1:ℝ)/5 ≤ 1)
  exact ⟨budget,scalar,table,cal.sparse,cal.sourceDigits,budget.scale.publicWord,
    budget.scale.wordFit.trans fifth,le_rfl,le_rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
