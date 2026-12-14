-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0153
import OAI.Fused.W0135
import OAI.Fused.W0131
import OAI.Fused.W0182
import OAI.Fused.W0155
import OAI.Fused.W0169
import OAI.Fused.W0179
import OAI.Fused.W0180
import OAI.Fused.W0181
import OAI.Fused.W0176
import OAI.Fused.W0185
import OAI.Fused.W0183
import OAI.Fused.W0076

-- SOURCE OAI.Computability.BorderVNP.DiagonalLocatedTableFront
section
/-! # A located frozen packet pays its own pre-call route windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The before-and-route estimate on the chosen gate table at one admitted
length, before selecting its rows, declaration, chart or physical memory. -/
def LocatedTableFrontAt (degree fixed emitted H n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start (epochs s.τ n))
  let reserve := SeedPlan.profileReserve r n
  let windows := s.signedWindows degree (512*((cube.pred+1)+Tally.selectorWidth cube.pred cube.copies cube.h+1)) fixed emitted H n r
  ∀ (initial : StartupArena) (desc ceiling l size headerFactor tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling t.outputs w t.directories
    cells≤t.outputs → dir.entries≤t.outputs →
    ∀ pp lp, ∀ axis : ℕ, ∀ after : ℕ → ℕ, let rows := dir.directory pp lp
      let ar := task.cube
      let table := ar.table initial.frame (rows.length+ar.header.d.choose 2)
      let labels := LabelIndex.layout initial.frame after
      ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables → labels.deliveryCount=rows.length → labels.labels=ar.alphabet →
      2048*(exterior ((s.τ:ℝ)/5) r n+(teams+1+1)^3+table.count+r+1)≤windows.core ∧
        GeometryAdviceRate.ticks ceiling reserve t.outputs w w+beforeDirectory (teams+1) dir.sites dir.entries+
          rawScheduleTicks ar initial.frame initial.broadcastBase axis teams rows.length after ≤ windows.before

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
/-- The actual serialized and interpreted full gate packet bounds both its
arity and interpreter on this schedule, including appended projection banks. -/
theorem JointSchedule.eventually_located_table_front (degree fixed emitted H : ℕ) (phase : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop, LocatedTableFrontAt cube b degree fixed emitted H n := by
  filter_upwards [b.eventually_published_front_windows cube degree fixed emitted H phase,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n cost bits pos
  unfold LocatedTableFrontAt
  intro r teams w start cells reserve windows initial desc ceiling l size headerFactor tiles origins installer t dir task
    cellsOut entriesOut pp lp axis after rows ar table labels room hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) pos).1.trans bits.1
  have out : t.outputs ≤ packetWords ceiling reserve t.outputs w*w := by
    have h : t.outputs≤t.outputs*w := Nat.le_mul_of_pos_right _ wordPos
    have h' : t.outputs*w ≤ packetWords ceiling reserve t.outputs w := by unfold packetWords; omega
    exact (h.trans h').trans (Nat.le_mul_of_pos_right _ wordPos)
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ) ≤ P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  have outCap : t.outputs≤⌈P⌉₊ := by
    have h := (Nat.cast_le.mpr (out.trans ((Nat.le_add_left _ _).trans t.packet_bound))).trans cap
    exact_mod_cast h.trans (Nat.le_ceil P)
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact cost desc base reserve ceiling t.outputs w pp lp initial.frame initial.broadcastBase axis after room
    hc he hr hl outCap geo cellsOut entriesOut

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocatedTableArgument
section
/-! # The argument charge for the two saved banks of the actual frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit.TerminalCells

/-- The selected table pays the real installer's instruction count and all
argument and private-directory work of a native row image. These estimates
precede the choice of declaration, placement, local row data and pin. -/
def LocatedTableArgumentAt (n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  let ext := exterior ((s.τ:ℝ)/5) r n
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let coeff := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let budget := (s.chosenSignedWindows cube E n r).argumentsCalls
  ∀ (initial : StartupArena) (desc ceiling l size head tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size head initial dir reserve ceiling t.outputs w t.directories
    let ar := task.cube
    ∀ (p d live controls powers : ℕ),
      t.outputs=signedGridOutputCount ar.cables ar.cells dir.entries live controls (CellPacketGeometry.Total p d) →
      powers≤r →
      ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ),
        let labels := LabelIndex.layout frame after
        let groups := LocalRow.weightLayout ar frame axis
        let allocation := LocalRow.teamLayout ar teams
        ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables →
        labels.deliveryCount=(dir.directory pp lp).length → labels.labels=ar.alphabet →
        fixed+argumentDirectory ar.cells dir.entries+
          32*descriptorTicks labels after (ar.alphabet-1) (ar.n+1) groups allocation+
          (82*labels.cableCount+coeff*(ar.alphabet^2+ext+1))+
          cellWork w (2^p+2^d) powers ext ≤ budget

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
/-- Increasing the common length threshold suffices for every published
memory at once. The native cell program and the phase meter use the same
fixed cube installer. -/
theorem JointSchedule.eventually_located_table_argument :
    ∀ᶠ n : ℕ in atTop, LocatedTableArgumentAt cube b n := by
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let F₀ := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let visits := TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_published_argument_window cube (E+2) fixed F₀ visits (le_refl _),
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n paid bits positive
  unfold LocatedTableArgumentAt
  intro r teams w reserve ext scale coeff budget initial desc ceiling l size head tiles origins install t dir task ar
    p d live controls powers shape slots pp lp frame axis after labels groups allocation stop hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) positive).1.trans bits.1
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ)≤P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact paid desc base reserve ceiling w p d live controls pp lp frame axis powers after
    stop hc he hr hl wordPos (shape ▸ geo) slots

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedSupportedHistories
section
/-! # Physical profile recognition on the deployed frozen sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open Shortening Shortening.Adaptive Packing.Inherited
open BorderVNP.Epoch BorderVNP.Epoch.Round
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator RoutingISA.CompactMachine
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} [NeZero D] {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

local notation "axes" => Fintype.card (Epoch.Cube D)
variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Epoch.Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    {T copies headerFactor Q : ℕ} {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid}
    (plan : PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan schedule (k+1) r d T copies headerFactor Q)
    (L : Routing.WireLayout (R+1) r link)
    {σ : Type} [Fintype σ] (x : σ → Bool)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
variable (bottomTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec)
      (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
      fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Epoch.Cube D)) d gridOrder pos copies).Tables K)
    (wr : WidthRanges schedule (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ) (slots : ∀ j, Machine.Guess schedule (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    {reserve o field : ℕ} (fits : broadcastWidth (fan schedule) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ Packing.Inherited.FrozenTape.ProgramSchemas.outerPins schedule (d+1)
      (60*logWidth r (k+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
        (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
        fit ((pairedTableParameters (k+1) s+2)*pinWidth)) gridOrder pos copies) T) (Fin o × Fin field))
    (U deg : ℕ)
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=s) ord
local notation "tiles" => GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
local notation "bundles" => (fan schedule)^T
local notation "blockSize" => GridHosts.inputBlockWidth r (k+1) axes d
local notation "dB" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles blockSize (bundles*tiles) dB
local notation3 (prettyPrint := false) "ringHeader" => WorkWords.grouped (CoverScale.sites (Epoch.Cube D) (d+1)) (copies*blockSize)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ gridOrder pos copies
local notation3 (prettyPrint := false) "input" => plan.frozenStart G₀ gridOrder pos σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G₀ gridOrder pos σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports bottomTable x
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt ringHeader key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan schedule) input T)
local notation3 (prettyPrint := false) "nativeOrder" => broadcastOrder (fan schedule) widths slots T
local notation3 (prettyPrint := false) "ceiling" => geometryGateCeiling U deg r (k+1)
local notation3 (prettyPrint := false) "table" => reservedGeometryTable hist nativeOrder fits emit x ceiling
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
variable (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)
local notation3 (prettyPrint := false) "gap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "origin" => Allocation.dest fresh reserve (Table.size table) o field
local notation3 (prettyPrint := false) "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation3 (prettyPrint := false) "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) arena
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task arena u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size table) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

local notation3 (prettyPrint := false) "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L table task exteriorBudget
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size table) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "exts" u => Allocation.fields (pinned u) fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "pack" u => reader.packetAt (ReaderPlacement.inArena arena
  (places u).valuation (places u).entry (places u).totals (exts u))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
/-- A real bare pre-call return on the deployed signed site determines a unique
original public-history word before any of the shared transfer data are trusted. -/
theorem ChosenReader.deployed_bare_history
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (p : JointHeader.PositiveFields reserve task.cube.n task.cube.header.d task.cube.header.cap (R+1) task.dim rw)
    (wire : HeaderExterior L p.bits) (u : Fin (R+1)) :
    let T := held
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
    ∀ B : BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin wire.val u,
      B.start.Prefix task.id → ∃! v, (code v).val=p.profile := by
  intro T G args B prep
  let mac := TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
  have check := reader.frozen_profile_positive_sites physical P ordinary fit (fun u => (places u).valuation)
    (fun u => (places u).entry) (fun u => (places u).totals) (fun u => pinned u) L plan G₀ gridOrder pos W tag
    sites edges ports bottomTable x wr hm widths slots fits emit dir ceiling (signedBootStripe first)
    (fun _ => []) strings p gateFit (p.bits_length.trans headerWidth.symm) wire u pin mac (T.registers u)
    regions copiesFit wordFit endFits
  exact check.1.mp (B.profileOfPrefix prep)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
/-- Decode the chosen public history on the deployed signed site table. Its original verifier,
budget word, reserved gates and reader locations are those of this installation. The return
belongs to the supplied booted pin states for this particular live pin. -/
noncomputable def ChosenReader.deployedSupportedPreparations
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (fixed : Routing.Block (R+1)) (hw : 0 < rw) :
    let T := held
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let codec := (code).toEmbedding.trans (Function.Embedding.subtype _)
    let args := fun u : Fin (R+1) => (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
    ∀ (ready : ∀ u, (args u).Fitted G u (pack u) (T.publicWords u) (adviceOffsetWith physical r 32 64 rw (k+1)))
      (B : (v : {ext // PositiveExterior G args pin rw ext}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin v.val u),
      BootedPinStart.PreparedHistoryDecoder SparseExterior.driver task.id G T.publicWords T.registers pin L
        headerWidth codec args fixed hw (fun _ => rfl) (fun u => (T.publicWords u 0).val) (fun u => (ready u).physical) B := by
  intro T G codec args ready B
  exact reader.frozenSupportedPreparations physical P ordinary fit (fun u => (places u).valuation)
    (fun u => (places u).entry) (fun u => (places u).totals) (fun u => pinned u) L plan G₀ gridOrder pos W
    tag sites edges ports bottomTable x wr hm widths slots fits emit dir ceiling (signedBootStripe first)
    (fun _ => []) strings SparseExterior.driver task.id gateFit headerWidth pin regions copiesFit wordFit endFits
    args fixed hw (fun _ => rfl) (fun u => (T.publicWords u 0).val) (fun u => (ready u).physical) B

local notation3 (prettyPrint := false) "args₀" => fun u : Fin (R+1) =>
  (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((held).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "frame₀" u => (sewn).transferFrame u ((args₀) u).header ((args₀) u).dst

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
/-- For each live pin, construct the actual decoder on the very family of
booted executions obtained by running the deployed signed site table. The
same witnesses still carry their original word bounds and packet readback. -/
noncomputable def ChosenReader.deployedBootDecoder
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (fixed : Routing.Block (R+1)) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (memFit : (arena).next < 2^rw) (hw : 0 < rw) (three : 2 < R+1) (hdr : 0 < L.header) (cap : L.header ≤ r*link)
    (clock : ∀ u, packetUnitBudget ((args₀) u).advice.count rw (frame₀ u)
      ((sewn).pinLayout u ((args₀) u).ibase ((args₀) u).hbase ((args₀) u).starbase) ≤ S.limit.val) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      table task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let codec := (code).toEmbedding.trans (Function.Embedding.subtype _)
    ∀ pin : Fin indexWidth → Bool,
      BootedPinStart.PreparedHistoryDecoder SparseExterior.driver task.id sewn (held).publicWords (held).registers pin L
        headerWidth codec args₀ fixed hw (fun _ => rfl) (fun u => ((held).publicWords u 0).val)
        (fun u => ((chosen.1 u).1).physical) (chosen.2.choose pin) := by
  intro chosen codec pin
  exact reader.deployedSupportedPreparations physical P S fit W pos sites edges ports plan L x bottomTable wr hm widths
    slots fits emit U deg task exteriorBudget gateFit headerWidth pin regions copiesFit wordFit endFits fixed hw
    (fun u => (chosen.1 u).1) (chosen.2.choose pin)

set_option maxHeartbeats 3000000 in
/-- The actual deployed signed memory uses this one reserved public table. Its
valid words are exactly the codes of original packed histories, and its
private verifier still computes the indexed polynomial on every column. -/
theorem ChosenReader.deployedFrozenInstallation (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling) :
    (table).size = ceiling ∧
    (∀ raw : Fin reserve → Bool, GeometryOutput.validBit table (Sum.elim raw Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=raw) ∧
    (∀ q : (packHistory seed (M).epoch T).Index, nativeTableWords table (code q).val = fun i =>
      ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan schedule) input T) x ((M).packBits seed T le_rfl q))) (i,j))) ∧
    ∀ (F Gadget : Type) [CommRing F] (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
      (wire : Exterior R r link → Bool),
      let installed := wiringWith physical P held indexWidth link (k+1) ec fit
      (∑ z : W.Hidden pos, (W.seedGrid pos).value
        (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
      MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
        ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  refine ⟨(geometryTable hist nativeOrder fits emit x).reserve_size ceiling gateFit,?_,?_,?_⟩
  · exact plan.frozenProfile_valid G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · exact plan.frozenProfile_words G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · intro F Gadget _ values u pin wire
    exact reader.frozenSignedData_query physical P ordinary fit W pos sites edges ports copies bundles headerFactor
      (fun i => (places i).valuation) (fun i => (places i).entry) (fun i => (places i).totals) (fun i => pinned i)
      L table (signedBootStripe first) (fun _ => []) gap values u pin wire

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInstalledTableHistories
section
/-! # Decoding with the original installed gate table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open Shortening Shortening.Adaptive Packing.Inherited
open BorderVNP.Epoch BorderVNP.Epoch.Round
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator RoutingISA.CompactMachine
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} [NeZero D] {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

local notation "axes" => Fintype.card (Epoch.Cube D)
variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Epoch.Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    {T copies headerFactor Q : ℕ} {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid}
    (plan : PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan schedule (k+1) r d T copies headerFactor Q)
    (L : Routing.WireLayout (R+1) r link)
    {σ : Type} [Fintype σ] (x : σ → Bool)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
variable (bottomTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec)
      (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
      fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Epoch.Cube D)) d gridOrder pos copies).Tables K)
    (wr : WidthRanges schedule (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ) (slots : ∀ j, Machine.Guess schedule (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    {reserve o field : ℕ} (fits : broadcastWidth (fan schedule) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ Packing.Inherited.FrozenTape.ProgramSchemas.outerPins schedule (d+1)
      (60*logWidth r (k+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
        (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
        fit ((pairedTableParameters (k+1) s+2)*pinWidth)) gridOrder pos copies) T) (Fin o × Fin field))
    (U deg : ℕ)
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=s) ord
local notation "tiles" => GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
local notation "bundles" => (fan schedule)^T
local notation "blockSize" => GridHosts.inputBlockWidth r (k+1) axes d
local notation "dB" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles blockSize (bundles*tiles) dB
local notation3 (prettyPrint := false) "ringHeader" => WorkWords.grouped (CoverScale.sites (Epoch.Cube D) (d+1)) (copies*blockSize)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ gridOrder pos copies
local notation3 (prettyPrint := false) "input" => plan.frozenStart G₀ gridOrder pos σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G₀ gridOrder pos σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports bottomTable x
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt ringHeader key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan schedule) input T)
local notation3 (prettyPrint := false) "nativeOrder" => broadcastOrder (fan schedule) widths slots T
local notation3 (prettyPrint := false) "ceiling" => geometryGateCeiling U deg r (k+1)
local notation3 (prettyPrint := false) "nativeTable" => reservedGeometryTable hist nativeOrder fits emit x ceiling
variable (installed : Table (Fin reserve ⊕ Fin 0) o field)
local notation3 (prettyPrint := false) "table" => installed
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
variable (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)
local notation3 (prettyPrint := false) "gap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "origin" => Allocation.dest fresh reserve (Table.size table) o field
local notation3 (prettyPrint := false) "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation3 (prettyPrint := false) "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) arena
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task arena u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size table) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

local notation3 (prettyPrint := false) "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L table task exteriorBudget
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size table) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "exts" u => Allocation.fields (pinned u) fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "pack" u => reader.packetAt (ReaderPlacement.inArena arena
  (places u).valuation (places u).entry (places u).totals (exts u))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

set_option maxHeartbeats 3200000 in
/-- Transport the native decoder once through the equality of gate tables. The
returned histories, the site and every fitted packet then use the table as it
was originally installed in the boot sequence. -/
noncomputable def ChosenReader.installedSupportedPreparations
    (source : installed = nativeTable)
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (fixed : Routing.Block (R+1)) (hw : 0 < rw) :
    let T := held
    let G := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (T.enrichedFree physical P (k+1) ec link) indexWidth
    let codec := (code).toEmbedding.trans (Function.Embedding.subtype _)
    let args := fun u : Fin (R+1) => (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
    ∀ (ready : ∀ u, (args u).Fitted G u (pack u) (T.publicWords u) (adviceOffsetWith physical r 32 64 rw (k+1)))
      (B : (v : {ext // PositiveExterior G args pin rw ext}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin v.val u),
      BootedPinStart.PreparedHistoryDecoder SparseExterior.driver task.id G T.publicWords T.registers pin L
        headerWidth codec args fixed hw (fun _ => rfl) (fun u => (T.publicWords u 0).val) (fun u => (ready u).physical) B := by
  subst installed
  exact reader.deployedSupportedPreparations physical P S fit W pos sites edges ports plan L x bottomTable
    wr hm widths slots fits emit U deg task exteriorBudget gateFit headerWidth pin regions copiesFit wordFit
    endFits fixed hw

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReturnedOwner
section
/-! # The returned writer on a selected signed physical history -/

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

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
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

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local notation3 (prettyPrint := false) "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin v
local notation3 (prettyPrint := false) "routes" => fun h : Hist => (core(h)).Route cube.width
local notation3 (prettyPrint := false) "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)

variable {clockWidth headerCap tallyWidth columns : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "headers" => JointHeader.PositiveFields.width profileBits cube.pred
  (BorderVNP.Cube.alphabet α (k+1)) headerCap (R+1) columns tallyWidth
local notation3 (prettyPrint := false) "claims" => Fin ((R+1)*columns*tallyWidth) → Bool
local notation3 (prettyPrint := false) "domains" => PreparedFields (Fin pins → Bool) Hist claims routes proposals

local notation3 (prettyPrint := false) "nativeCap" =>
  declarationCap (arena).n (arena).header.d (arena).header.blocks (arena).b (arena).h (arena).s

local notation3 (prettyPrint := false) "eligible(" q ")" =>
  plan.signedBroadcastAllowed p fit W position code sites edges ports table words good free count hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits

/-- The chosen admissible physical writer on the original frozen exterior, with the entire
true owner scan at the signed route's exact header and reconstructed pin tuple. -/
theorem signedEligibleReturnedOwner
    {room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u)}
    (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      nativeCap (R+1) columns tallyWidth)
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (i : Fin pins → Bool) (q : Hist) (claim : claims) (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    ∀ (candidates : AdmittedPinnedFrames G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
        (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries)
      (checked : ∀ c, ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb
        (fun _ _ => rfl) (cube.cubeID e) i ⟨enc q,c,claim⟩ → LocalRow.declarationInRange c ∧ (eligible(q)) c)
      (v : routes q) (r₀ : proposals i q v),
      let honest := plan.signedBroadcastAllowed_honest p fit W position code sites edges ports table words good seeds free
        count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits admitted
      let E := candidates.preparations G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
        (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries checked honest
      let full := E.symm ⟨v,r₀⟩
      let c := routeBroadcast arena (core(q)).owners v.val
      let F := candidates.frame c (honest v.val)
      let raw := declaredWords arena (core(q)).owners (decodedBroadcast arena c.val)
        ⟨v.val,(decoded_routeBroadcast arena (core(q)).owners v.val).symm⟩
      let origin := (F.replay fixed raw).1
      F.ReturnedOwnershipAt (task) origin full.2.1.val template entries v.val
        (pinnedOwnedHistory G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
          (fun _ _ => rfl) (cube.cubeID e) i (enc q) claim full) := by
  intro U ib hb sb candidates checked v r₀ honest
  have data := AdmittedPinnedFrames.returnedOwner (sa:=(task)) candidates checked honest v r₀
  with_reducible exact data

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedProtectedCompletion
section
/-! # Protected native completion on the canonical guarded routed bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local notation3 (prettyPrint := false) "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (layout : Fin (R+1) → SignedTaskArena.Layout) (startup : Fin (R+1) → StartupArena)

local notation3 (prettyPrint := false) "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ) (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedPath" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- A surviving routed bank on the canonical frozen chart has a checked native
finish on its precise original numbered term. The actual prepared report rows
supply the sole directory transport, and all retained cells meet the measured
schedule. The selected words and the certificate for their preservation come
from the same physical return. -/
theorem signedReceived_protectedCompletion (hm : 0 < m) (hr : 0 < r)
    (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z : e.Entry, (num (Sum.inl z))≤parameters.report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : parameters.report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (owner : Fin (Bq q).siteRows → ℕ) (owners : ∀ x, owner ((Bq q).siteID x)=((Bq q).cell x).val)
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val owner))
    (returned : X.ReturnedFinish hdr (counts raw (selectedPath raw q v)) layout startup) :
    let path := selectedPath raw q v
    ∃ H : X.Completion hdr, H.rows=counts raw path ∧ (∀ proposal t,H.Protected X proposal t (layout t) (startup t)) ∧
      ∀ c,(∑ t,H.rows t c) = totals raw path c := by
  intro path
  have rounded : fifth ≤ k+1 := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k : (1:ℝ) ≤ ((k+1:ℕ):ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1))
  have actual := plan.signedReceivedRows_guarded p fit W position code sites edges ports table words good seeds
    free count Sum.inl num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    hm hr short gpos fits (banks raw) v.val owner owners scale scheduled (scale.wordFit.trans rounded) idBound v.property
  rw [wordEq] at actual
  have passing := passing_of_same_rows same.1 same.2 actual
  exact plan.exists_signedTermCompletion cube φ ord chart p fit W position sites edges ports table words good free count
    hp α ξ calibrated lit hd number gap scales b room batchEq stateEq teamsEq alpha fraction fields cover small bound time
    X hdr layout startup raw path passing returned

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPrefixProtected
section
/-! # Protected completion from the native cuts of the selected frozen run -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)



open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (startup : Fin (R+1) → StartupArena)

local notation3 (prettyPrint := false) "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedPath" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

local notation3 (prettyPrint := false) "labels" => ParseTable.numberedLabelEquiv ord k s
local notation3 (prettyPrint := false) "scalars" => Fintype.equivFin (scalarIDs)
local notation3 (prettyPrint := false) "gid" => (scalars) ∘ put
open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- The original signed route and bank produce their original exponent vector
on the genuine selected machine. Each raw prefix is supplied by the issued
call setup and returns on its own finite tape. All report semantics and both
the individual and full-sum word bounds come from the original frozen term. -/
theorem signedReceived_protectedCompletion_ofPrefixFinishRuns
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner))
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (run : plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words
      good seeds free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin
      (banks raw) v.val.1 v.val.2 X hdr same.1 same.2 startup gid pubFrame) :
    let path := selectedPath raw q v
    ∃ H : X.Completion hdr,H.rows=counts raw path ∧ (∀ proposal t,H.Protected X proposal t theTask (startup t)) ∧
      ∀ c,(∑ t,H.rows t c)=totals raw path c := by
  let path := selectedPath raw q v
  have eq := plan.signedDecodedTerm_sameCounts cube φ ord chart p fit W position sites edges ports table
    words good seeds free count hp α ξ calibrated lit hd number gap q raw v
  have word := (plan.signedTermCounts_word cube φ ord chart p fit W position sites edges ports table words
    good free count hp α ξ calibrated lit hd number gap scales b room batchEq stateEq teamsEq alpha fraction
    fields cover small bound time raw path).1
  have hw : b.physical.tally (k+1)=b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  rw [hw] at word
  have returned := plan.signedReceived_returnedFinish p fit W position params labels scalars sites edges ports
    table words good seeds free count Y chart.preserves_paid Sum.inl hp q cube α ξ calibrated lit hd number
    arenaBase profileBits frame origin (banks raw) (fun _ => (theTask).after.reportCursor) v.val.1 v.val.2
    X hdr same.1 same.2 startup gid pubFrame run (counts raw path) eq word
  exact plan.signedReceived_protectedCompletion cube φ ord chart p fit W position sites edges ports table words
    good seeds free count hp α ξ calibrated lit hd number params scales b room batchEq stateEq teamsEq alpha
    fraction fields cover small bound time X hdr (fun _ => theTask) startup arenaBase profileBits
    (fun _ => frame) (fun _ => origin) hm hr short gpos fits scale scheduled idBound wordEq raw q v
    (Bq q).owner (Bq q).owner_site same returned

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSubstantiatedWidth
section
/-! # Original guarded completions at the deployed public word width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)



open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    {digits : ℕ}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (startup : Fin (R+1) → StartupArena)

local notation3 (prettyPrint := false) "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedPath" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

local notation3 (prettyPrint := false) "labels" => ParseTable.numberedLabelEquiv ord k s
local notation3 (prettyPrint := false) "scalars" => Fintype.equivFin (scalarIDs)
local notation3 (prettyPrint := false) "gid" => (scalars) ∘ put
open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

local notation3 (prettyPrint := false) "emitted" => signedRecoveredCounts plan cube φ ord chart p fit W position
  sites edges ports table words good seeds free count hp α ξ calibrated lit hd number gap

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- Changing from the calibrated tally width to its equal deployed width
retains the original candidate, source report, input run and output monomial. -/
theorem signedSubstantiatedAtWidth (digitsEq : digits=b.physical.tally (k+1))
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner))
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (installed : SignedTaskArena.Layout) (layoutEq : installed=theTask)
    (run : plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words
      good seeds free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin
      (banks raw) v.val.1 v.val.2 X hdr same.1 same.2 startup gid pubFrame) :
    let path := selectedPath raw q v
    ∃ H : X.Completion hdr,H.rows=emitted q raw v.val ∧ (∀ proposal t,H.Protected X proposal t installed (startup t)) ∧
      ∀ c,(∑ t,H.rows t c)=totals raw path c := by
  subst digits
  have original := plan.signedReceived_protectedCompletion_ofPrefixFinishRuns cube φ ord chart p fit W position
    sites edges ports table words good seeds free count hp α ξ calibrated lit hd number reportArena dirs
    bundles marked expBits reportWord headerSize body scales b room batchEq stateEq teamsEq alpha fraction fields
    cover small bound time X hdr startup arenaBase profileBits frame origin
    hm hr short gpos fits scale scheduled idBound wordEq raw q v same pubFrame run
  obtain ⟨H,rows,kept,columns⟩ := original
  have recovered := plan.signedDecodedTerm_sameCounts cube φ ord chart p fit W position sites edges ports table
    words good seeds free count hp α ξ calibrated lit hd number gap q raw v
  exact ⟨H,rows.trans recovered.symm,fun c t =>
    Eq.mpr (congrArg (fun l => H.Protected X c t l (startup t)) layoutEq) (kept c t),columns⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
